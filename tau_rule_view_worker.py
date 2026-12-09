"""Warm dedicated check worker for active-rule semantic queries (`holds`, `equiv`).

Follows the exact framing and process-isolation invariants of
`tau_speculation_worker.py` and `tau_policy_worker.py`:
- Dedicated result fd (stdout/stderr chatter never parsed as a verdict).
- Tracks `ProcessTypeCommitments` so any stream-width conflict triggers an
  immediate fresh-process recycle BEFORE calling `tau.valid(...)`, preventing
  cross-query sticky-width poisoning.
- Explicit `recycle(reason)` hook called on chain reorganizations.
- Bounded check count and RSS cap; per-call poll deadline kills a wedged worker.
"""
from __future__ import annotations

import json
import os
import re
import resource
import select
import struct
import subprocess
import sys
import threading
import time
from typing import Dict, Optional, Tuple

from tau_evaluator_state import INPUT, OUTPUT, ProcessTypeCommitments, qualified
from tau_speculation import WorkerLost, WorkerTimeout
from tau_speculation_worker import (
    RESULT_FD,
    _Capture,
    _diag,
    _read_frame,
    _report_summary,
    _write_frame,
)

_HDR = struct.Struct("!I")
_STREAM_WIDTH_RE = re.compile(r"\b([io])(\d+)\[[^\]]*\]\s*:\s*bv\[(\d+)\]")
DEFAULT_MAX_CHECKS = 500
DEFAULT_MAX_RSS_BYTES = 1024 * 1024 * 1024  # 1 GiB
_ERROR_LIMIT = 2000


def _rss_bytes() -> int:
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return int(peak if sys.platform == "darwin" else peak * 1024)


def _extract_stream_widths(text: str) -> Dict[Tuple[str, int], int]:
    """Return `{(INPUT|OUTPUT, idx): width}` for typed bitvector streams in `text`."""
    widths: Dict[Tuple[str, int], int] = {}
    for io, idx_s, w_s in _STREAM_WIDTH_RE.findall(text or ""):
        side = INPUT if io == "i" else OUTPUT
        key = qualified(side, int(idx_s))
        widths[key] = int(w_s)
    return widths


def _is_width_conflict_diag(diag: str, codes: list | None = None) -> bool:
    low = (diag or "").lower()
    return (
        "incompatible type" in low
        or "type mismatch" in low
        or "expected :bv[" in low
        or "conflicting type" in low
    )


class _CheckWorkerSession:
    def __init__(self, tau_module):
        self.tau = tau_module
        self.commitments = ProcessTypeCommitments()
        self.checks = 0
        self.state_revision = 0
        self.healthy = True

    def _record_widths(self, formula: str) -> None:
        for key, width in _extract_stream_widths(formula).items():
            try:
                self.commitments.commit(key, width)
            except ValueError:
                pass

    def valid(self, formula: str) -> dict:
        self.state_revision += 1
        started = time.monotonic()
        with _Capture() as cap:
            res = self.tau.valid(formula)
        elapsed_ms = (time.monotonic() - started) * 1000.0
        self.checks += 1
        value = res.value if res else None
        report = res.report
        diag = _diag(cap.text, report)
        summary = _report_summary(report)
        code_names = list(getattr(report, "code_names", ()) or ())
        if value is not None:
            self._record_widths(formula)
            return {
                "ok": True,
                "valid": bool(value),
                "unknown": False,
                "status": "decided",
                "elapsed_ms": round(elapsed_ms, 3),
                "diagnostics": diag[:_ERROR_LIMIT],
                "report": summary,
                "code_names": code_names,
                "capture_complete": cap.complete,
                "pid": os.getpid(),
                "checks": self.checks,
                "rss_bytes": _rss_bytes(),
            }
        # Valueless result: parse error, width conflict, or UNKNOWN (solver_error)
        if _is_width_conflict_diag(diag):
            status = "width_conflict"
        elif any("parse" in c.lower() for c in code_names):
            status = "parse_error"
        elif any("solver" in c.lower() or "timeout" in c.lower() for c in code_names):
            status = "unknown"
        else:
            status = "unknown"
        return {
            "ok": False,
            "valid": None,
            "unknown": status == "unknown",
            "status": status,
            "elapsed_ms": round(elapsed_ms, 3),
            "diagnostics": diag[:_ERROR_LIMIT],
            "report": summary,
            "code_names": code_names,
            "capture_complete": cap.complete,
            "pid": os.getpid(),
            "checks": self.checks,
            "rss_bytes": _rss_bytes(),
        }

    def stats(self) -> dict:
        self.state_revision += 1
        return {
            "ok": True,
            "pid": os.getpid(),
            "checks": self.checks,
            "rss_bytes": _rss_bytes(),
            "widths": {
                f"{side}{idx}": w
                for (side, idx), w in self.commitments.committed().items()
            },
        }


class RuleCheckWorker:
    """Thread-safe warm client owning ONE check-worker process with sticky-width
    conflict detection and reorg/budget recycling."""

    def __init__(
        self,
        *,
        python: Optional[str] = None,
        cwd: Optional[str] = None,
        env: Optional[dict] = None,
        default_timeout: float = 15.0,
        max_checks: int = DEFAULT_MAX_CHECKS,
        max_rss_bytes: int = DEFAULT_MAX_RSS_BYTES,
    ):
        self._python = python or sys.executable
        self._cwd = cwd or os.getcwd()
        self._env = dict(env) if env is not None else None
        self._default_timeout = default_timeout
        self._max_checks = max_checks
        self._max_rss_bytes = max_rss_bytes
        self._lock = threading.Lock()
        self._proc: Optional[subprocess.Popen] = None
        self._result = None
        self._next_id = 0
        self._commitments = ProcessTypeCommitments()
        self._checks_on_proc = 0
        self._last_rss = 0
        self.recycles = 0
        self.last_recycle_reason: Optional[str] = None

    @property
    def pid(self) -> Optional[int]:
        with self._lock:
            return self._proc.pid if (self._proc is not None and self._proc.poll() is None) else None

    def _spawn_locked(self) -> None:
        self._kill_locked()
        read_fd, write_fd = os.pipe()
        child_env = dict(self._env if self._env is not None else os.environ)
        child_env["TAU_WORKER_RESULT_FD"] = str(write_fd)
        # Propagate native tau dir if parent already discovered it.
        try:
            import tau_native
            ntd = tau_native.native_tau_dir()
            if ntd:
                prev = child_env.get("PYTHONPATH", "")
                if ntd not in prev.split(os.pathsep):
                    child_env["PYTHONPATH"] = ntd + (os.pathsep + prev if prev else "")
        except Exception:
            pass
        prev_pp = child_env.get("PYTHONPATH", "")
        if self._cwd and self._cwd not in prev_pp.split(os.pathsep):
            child_env["PYTHONPATH"] = self._cwd + (os.pathsep + prev_pp if prev_pp else "")
        worker_path = os.path.abspath(__file__)
        self._proc = subprocess.Popen(
            [self._python, worker_path],
            stdin=subprocess.PIPE,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            pass_fds=(write_fd,),
            cwd=self._cwd,
            env=child_env,
        )
        os.close(write_fd)
        self._result = os.fdopen(read_fd, "rb")
        self._next_id = 0
        self._commitments = ProcessTypeCommitments()
        self._checks_on_proc = 0
        self._last_rss = 0

    def _kill_locked(self) -> None:
        proc, self._proc = self._proc, None
        res, self._result = self._result, None
        if proc is not None:
            try:
                if proc.stdin is not None:
                    proc.stdin.close()
            except Exception:
                pass
            try:
                proc.kill()
            except Exception:
                pass
            try:
                proc.wait(timeout=5.0)
            except Exception:
                pass
        if res is not None:
            try:
                res.close()
            except Exception:
                pass
        self._commitments = ProcessTypeCommitments()
        self._checks_on_proc = 0

    def _send_and_recv_locked(self, payload: dict, timeout: float) -> dict:
        if self._proc is None or self._proc.poll() is not None:
            self._spawn_locked()
        self._next_id += 1
        rid = self._next_id
        payload = dict(payload, request_id=rid)
        blob = json.dumps(payload).encode("utf-8")
        try:
            assert self._proc is not None and self._proc.stdin is not None
            self._proc.stdin.write(_HDR.pack(len(blob)) + blob)
            self._proc.stdin.flush()
            poller = select.poll()
            poller.register(self._result.fileno(), select.POLLIN)
            ready = poller.poll(max(timeout, 0.0) * 1000.0)
            if not ready:
                self._kill_locked()
                raise WorkerTimeout(f"check worker exceeded {timeout:g}s deadline")
            head = self._result.read(_HDR.size)
            if not head or len(head) < _HDR.size:
                self._kill_locked()
                raise WorkerLost("check worker closed result channel")
            (size,) = _HDR.unpack(head)
            body = self._result.read(size)
            if body is None or len(body) < size:
                self._kill_locked()
                raise WorkerLost("truncated check worker frame")
            resp = json.loads(body.decode("utf-8"))
        except WorkerLost:
            raise
        except Exception as exc:
            self._kill_locked()
            raise WorkerLost(f"check worker failed: {exc}") from exc

        if resp.get("unavailable") or not resp.get("session_healthy", True):
            self._kill_locked()
            raise WorkerLost(f"check worker unavailable: {resp.get('error', '')}")
        if resp.get("request_id") != rid:
            self._kill_locked()
            raise WorkerLost("check worker response request_id mismatch")
        return resp

    def _has_width_conflict_locked(self, formula: str) -> bool:
        committed = self._commitments.committed()
        for key, width in _extract_stream_widths(formula).items():
            existing = committed.get(key)
            if existing is not None and existing != width:
                return True
        return False

    def _record_widths_locked(self, formula: str) -> None:
        for key, width in _extract_stream_widths(formula).items():
            try:
                self._commitments.commit(key, width)
            except ValueError:
                pass

    def valid(self, formula: str, *, timeout: Optional[float] = None) -> dict:
        limit = self._default_timeout if timeout is None else float(timeout)
        with self._lock:
            was_warm = self._proc is not None and self._proc.poll() is None
            recycled_before = False
            if was_warm and (
                self._checks_on_proc >= self._max_checks
                or self._last_rss >= self._max_rss_bytes
                or self._has_width_conflict_locked(formula)
            ):
                reason = (
                    "width_conflict"
                    if self._has_width_conflict_locked(formula)
                    else ("rss_cap" if self._last_rss >= self._max_rss_bytes else "check_cap")
                )
                self.recycles += 1
                self.last_recycle_reason = reason
                self._spawn_locked()
                recycled_before = True
                was_warm = False

            try:
                resp = self._send_and_recv_locked({"op": "valid", "formula": formula}, limit)
            except WorkerTimeout as exc:
                return {
                    "ok": False,
                    "valid": None,
                    "status": "timeout",
                    "diagnostics": str(exc),
                    "recycled": recycled_before,
                }
            except WorkerLost as exc:
                # One fresh-process retry if the worker crashed unexpectedly
                if was_warm:
                    self.recycles += 1
                    self.last_recycle_reason = "worker_lost_retry"
                    self._spawn_locked()
                    try:
                        resp = self._send_and_recv_locked(
                            {"op": "valid", "formula": formula}, limit
                        )
                        recycled_before = True
                    except (WorkerTimeout, WorkerLost) as exc2:
                        return {
                            "ok": False,
                            "valid": None,
                            "status": "timeout" if isinstance(exc2, WorkerTimeout) else "worker_error",
                            "diagnostics": str(exc2),
                            "recycled": True,
                        }
                else:
                    return {
                        "ok": False,
                        "valid": None,
                        "status": "worker_error",
                        "diagnostics": str(exc),
                        "recycled": recycled_before,
                    }

            # If a warm process returned an error/width_conflict, retry ONCE in
            # a clean process so sticky process-global width state never causes
            # a false width_conflict.
            if not resp.get("ok") and was_warm:
                self.recycles += 1
                self.last_recycle_reason = f"fresh_retry:{resp.get('status')}"
                self._spawn_locked()
                recycled_before = True
                try:
                    resp = self._send_and_recv_locked(
                        {"op": "valid", "formula": formula}, limit
                    )
                except (WorkerTimeout, WorkerLost) as exc:
                    return {
                        "ok": False,
                        "valid": None,
                        "status": "timeout" if isinstance(exc, WorkerTimeout) else "worker_error",
                        "diagnostics": str(exc),
                        "recycled": True,
                    }

            self._checks_on_proc = int(resp.get("checks") or (self._checks_on_proc + 1))
            self._last_rss = int(resp.get("rss_bytes") or 0)
            if resp.get("ok"):
                self._record_widths_locked(formula)
            resp["recycled"] = recycled_before
            return resp

    def recycle(self, reason: str = "explicit") -> None:
        with self._lock:
            if self._proc is not None:
                self.recycles += 1
                self.last_recycle_reason = reason
            self._kill_locked()

    def close(self) -> None:
        with self._lock:
            self._kill_locked()

    def stats(self) -> dict:
        with self._lock:
            alive = self._proc is not None and self._proc.poll() is None
            return {
                "alive": alive,
                "pid": self._proc.pid if alive else None,
                "checks_on_proc": self._checks_on_proc,
                "recycles": self.recycles,
                "last_recycle_reason": self.last_recycle_reason,
                "last_rss_bytes": self._last_rss,
                "committed_widths": {
                    f"{side}{idx}": w
                    for (side, idx), w in self._commitments.committed().items()
                },
            }


def main(argv=None) -> int:
    fd = int(os.environ.get("TAU_WORKER_RESULT_FD", RESULT_FD))
    try:
        import tau_native
        tau_module = tau_native.load_tau_module()
    except Exception as exc:
        _write_frame(
            fd,
            {
                "ok": False,
                "phase": "startup",
                "unavailable": True,
                "error": f"native tau unavailable: {exc}",
            },
        )
        return 0

    worker = _CheckWorkerSession(tau_module)
    stdin = sys.stdin.buffer
    while True:
        req = _read_frame(stdin)
        if req is None:
            return 0
        op = req.get("op")
        rid = req.get("request_id")
        try:
            if op == "valid":
                body = worker.valid(req.get("formula", ""))
            elif op == "stats":
                body = worker.stats()
            elif op == "close":
                _write_frame(fd, {"ok": True, "request_id": rid, "closing": True})
                return 0
            else:
                body = {"ok": False, "phase": "protocol", "error": f"unknown op {op!r}"}
        except Exception as exc:
            worker.healthy = False
            body = {"ok": False, "phase": "worker", "error": repr(exc)}
        body["request_id"] = rid
        body["state_revision"] = worker.state_revision
        body["session_healthy"] = worker.healthy
        _write_frame(fd, body)


if __name__ == "__main__":
    sys.exit(main())
