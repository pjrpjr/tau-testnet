"""Payment rule worker: stateless LRU-cached native Tau interpreters for
isolated per-account programmable payment rules (Bounty 01).

Each interpreter is built from one TFDS-verified `always ( ... ).` payment rule
operating exclusively on the frozen payment stream band (i300..i314 / o300..o322).
Because every stream in the band has ONE frozen width and TFDS guarantees a
unique functional output vector per input vector, one worker process safely
serves many payment rules without ever touching the shared op-0 spec.
"""
from __future__ import annotations

import os
import re
import resource
import sys
import time
from collections import OrderedDict

from tau_speculation_worker import (
    RESULT_FD,
    _Capture,
    _diag,
    _read_frame,
    _report_summary,
    _unwrap,
    _write_frame,
)

DEFAULT_CAPACITY = 256
DEFAULT_PIN_SECONDS = 0.200
_ERROR_LIMIT = 2000

_BV_VAL_RE = re.compile(
    r"^\{?\s*(?:#x([0-9a-fA-F]+)|#b([01]+)|(\d+))\s*\}?(?::bv\[\d+\])?$"
)


def parse_bv_int(value: str) -> int:
    match = _BV_VAL_RE.match(str(value).strip())
    if not match:
        raise ValueError(f"unparseable Tau bitvector output: {value!r}")
    hx, bn, dc = match.groups()
    if hx is not None:
        return int(hx, 16)
    if bn is not None:
        return int(bn, 2)
    return int(dc)


class _InterpreterCache:
    def __init__(self, capacity: int):
        self.capacity = max(int(capacity), 1)
        self.evictions = 0
        self._items: OrderedDict = OrderedDict()
        self._pinned: set = set()

    def __len__(self) -> int:
        return len(self._items)

    def pinned_count(self) -> int:
        return len(self._pinned)

    def is_pinned(self, key) -> bool:
        return key in self._pinned

    def discard(self, key) -> None:
        self._items.pop(key, None)
        self._pinned.discard(key)

    def get(self, key):
        if key not in self._items:
            return None
        self._items.move_to_end(key)
        return self._items[key]

    def put(self, key, value, *, pinned: bool = False) -> None:
        self._items[key] = value
        self._items.move_to_end(key)
        if pinned:
            self._pinned.add(key)
        for k in list(self._items):
            if len(self._items) <= self.capacity:
                return
            if k == key or k in self._pinned:
                continue
            del self._items[k]
            self.evictions += 1


def _rss_bytes() -> int:
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return int(peak if sys.platform == "darwin" else peak * 1024)


class _PaymentWorker:
    def __init__(self, tau_module, capacity: int, pin_seconds: float):
        self.tau = tau_module
        self.cache = _InterpreterCache(capacity)
        self.pin_seconds = pin_seconds
        self.state_revision = 0
        self.healthy = True
        self.builds = 0
        self.build_failures = 0
        self.steps = 0

    def _build(self, key: str, rule_text: str):
        hit = self.cache.get(key)
        if hit is not None:
            return hit, {
                "built": False,
                "build_seconds": 0.0,
                "pinned": self.cache.is_pinned(key),
                "diagnostics": "",
                "report": None,
                "capture_complete": True,
            }
        started = time.perf_counter()
        with _Capture() as cap:
            res = self.tau.get_interpreter(rule_text)
        elapsed = time.perf_counter() - started
        itp, report = _unwrap(res)
        info = {
            "built": itp is not None,
            "build_seconds": elapsed,
            "pinned": False,
            "diagnostics": _diag(cap.text, res.report),
            "report": _report_summary(report),
            "capture_complete": cap.complete,
        }
        if itp is None:
            self.build_failures += 1
            info["error"] = info["diagnostics"][:_ERROR_LIMIT]
            return None, info
        self.builds += 1
        pinned = elapsed > self.pin_seconds
        info["pinned"] = pinned
        self.cache.put(key, itp, pinned=pinned)
        return itp, info

    def _step_itp(self, itp, inputs: dict, reports: list):
        asked, prep = _unwrap(self.tau.get_inputs_for_step(itp))
        reports.append(prep)
        if asked is None:
            return None, [], 0.0
        vals = {slot: str(inputs.get(slot.name, "0")) for slot in asked}
        t0 = time.perf_counter()
        outs, srep = _unwrap(self.tau.step(itp, vals))
        step_sec = time.perf_counter() - t0
        reports.append(srep)
        return outs, list(asked), step_sec

    def build(self, key: str, rule_text: str, probe: bool = True, expected_outputs=None) -> dict:
        self.state_revision += 1
        itp, info = self._build(key, rule_text)
        if itp is None:
            return {"ok": False, "phase": "build", **info}
        if probe:
            reports = []
            with _Capture() as cap:
                outs, asked, step_sec = self._step_itp(itp, {}, reports)
            info["probe_step_seconds"] = step_sec
            if outs is None:
                self.cache.discard(key)
                detail = _diag(cap.text, *reports)[:_ERROR_LIMIT]
                reason = (
                    "payment rule cannot be evaluated: reads no input stream"
                    if not asked
                    else detail or "payment rule probe failed"
                )
                return {"ok": False, "phase": "build", **info, "error": reason}
            named = {}
            try:
                for k, v in outs.items():
                    named[k.name] = parse_bv_int(str(v))
            except ValueError as exc:
                self.cache.discard(key)
                return {"ok": False, "phase": "build", **info, "error": str(exc)}
            if expected_outputs is not None:
                exp = set(expected_outputs)
                got = set(named.keys())
                if got != exp:
                    self.cache.discard(key)
                    return {
                        "ok": False,
                        "phase": "build",
                        **info,
                        "error": f"output stream mismatch: expected {sorted(exp)}, got {sorted(got)}",
                    }
        return {"ok": True, "phase": "build", **info}

    def step(self, key: str, rule_text: str, inputs: dict) -> dict:
        self.state_revision += 1
        itp, info = self._build(key, rule_text)
        if itp is None:
            return {"ok": False, "phase": "build", "outputs": {}, "asked": [], **info}
        reports = []
        with _Capture() as cap:
            outs, asked, step_sec = self._step_itp(itp, inputs, reports)
        self.steps += 1
        names = [s.name for s in asked]
        info["step_seconds"] = step_sec
        info["diagnostics"] = _diag(cap.text, *reports)
        info["report"] = _report_summary(*reports)
        info["capture_complete"] = bool(info["capture_complete"] and cap.complete)
        if outs is None:
            return {
                "ok": False,
                "phase": "step",
                "outputs": {},
                "asked": names,
                "error": info["diagnostics"][:_ERROR_LIMIT],
                **info,
            }
        try:
            parsed = {k.name: parse_bv_int(str(v)) for k, v in outs.items()}
        except ValueError as exc:
            return {
                "ok": False,
                "phase": "step",
                "outputs": {},
                "asked": names,
                "error": str(exc),
                **info,
            }
        return {
            "ok": True,
            "phase": "step",
            "outputs": parsed,
            "asked": names,
            "rss_bytes": _rss_bytes(),
            **info,
        }

    def stats(self) -> dict:
        self.state_revision += 1
        return {
            "ok": True,
            "builds": self.builds,
            "build_failures": self.build_failures,
            "steps": self.steps,
            "live": len(self.cache),
            "pinned": self.cache.pinned_count(),
            "evictions": self.cache.evictions,
            "rss_bytes": _rss_bytes(),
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

    worker = _PaymentWorker(
        tau_module,
        int(os.environ.get("TAU_PAYMENT_CACHE_SIZE", DEFAULT_CAPACITY)),
        float(os.environ.get("TAU_PAYMENT_PIN_SECONDS", DEFAULT_PIN_SECONDS)),
    )
    stdin = sys.stdin.buffer
    while True:
        req = _read_frame(stdin)
        if req is None:
            return 0
        op = req.get("op")
        rid = req.get("request_id")
        try:
            if op == "build":
                body = worker.build(
                    req.get("key", ""),
                    req.get("text", ""),
                    bool(req.get("probe", True)),
                    req.get("expected_outputs"),
                )
            elif op == "step":
                body = worker.step(
                    req.get("key", ""),
                    req.get("text", ""),
                    req.get("inputs") or {},
                )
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
