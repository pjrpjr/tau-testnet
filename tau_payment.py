"""Payment rule evaluator: isolated worker pools ("apply" and "admission")
running TFDS-verified payment rules on the real pinned native Tau engine.

Mirrors `tau_policy.py` cleanly: LRU cache of compiled interpreters keyed by
content hash, RSS/build/step recycling, fresh-worker fallback on failure, and
separate pools so mempool admission never blocks block apply.
"""
from __future__ import annotations

import atexit
import os
import threading
from dataclasses import dataclass
from typing import Dict, Iterable, Optional

from blake3 import blake3

import tau_native
from tau_speculation import (
    _SESSION_DEFAULT,
    SpeculationError,
    SpeculationSession,
    WorkerLost,
)

DEFAULT_CACHE_SIZE = 256
PIN_BUILD_SECONDS = 0.200
RECYCLE_BUILDS = 500
RECYCLE_STEPS = 20_000
RECYCLE_RSS_BYTES = 1 << 30  # 1 GiB
POOL_NAMES = ("apply", "admission")
RSS_PROBE_EVERY = 64
DEFAULT_PAYMENT_TIMEOUT = 15.0


class PaymentBuildError(SpeculationError):
    def __init__(self, error: str):
        super().__init__(f"payment rule does not build: {error[:200]}")
        self.error = error


class PaymentStepError(SpeculationError):
    def __init__(self, error: str):
        super().__init__(f"payment rule step failed: {error[:200]}")
        self.error = error


@dataclass(frozen=True)
class PaymentBuildResult:
    ok: bool
    error: str = ""
    built: bool = False
    build_seconds: float = 0.0
    probe_step_seconds: float = 0.0
    pinned: bool = False


@dataclass(frozen=True)
class PaymentStepResult:
    outputs: Dict[str, int]
    built: bool
    build_seconds: float
    step_seconds: float
    rss_bytes: int = 0


def rule_cache_key(rule_text: str) -> str:
    return blake3(rule_text.encode("utf-8")).hexdigest()


class _Worker(SpeculationSession):
    def __init__(self, **kwargs):
        super().__init__(**kwargs)
        self.builds = 0
        self.steps = 0
        self.requests = 0

    @property
    def pid(self) -> int:
        return self._proc.pid

    def dispose(self) -> None:
        self.kill()

    def call(self, payload: dict, timeout) -> dict:
        self.requests += 1
        return self._request(payload, timeout=timeout)


class PaymentEvaluator:
    def __init__(
        self,
        *,
        pool: str = "apply",
        cache_size: int = DEFAULT_CACHE_SIZE,
        pin_build_seconds: float = PIN_BUILD_SECONDS,
        recycle_builds: int = RECYCLE_BUILDS,
        recycle_steps: int = RECYCLE_STEPS,
        recycle_rss_bytes: int = RECYCLE_RSS_BYTES,
        timeout: Optional[float] = DEFAULT_PAYMENT_TIMEOUT,
        worker: Optional[str] = None,
        python: Optional[str] = None,
        cwd: Optional[str] = None,
        env: Optional[dict] = None,
    ):
        self.pool = pool
        self._cache_size = cache_size
        self._pin_build_seconds = pin_build_seconds
        self._recycle_builds = recycle_builds
        self._recycle_steps = recycle_steps
        self._recycle_rss_bytes = recycle_rss_bytes
        self._timeout = timeout
        self._worker_path = worker or os.path.join(
            os.path.dirname(os.path.abspath(__file__)), "tau_payment_worker.py"
        )
        self._python = python
        self._cwd = cwd or os.path.dirname(os.path.abspath(__file__))
        self._env = env
        self._lock = threading.RLock()
        self._worker: Optional[_Worker] = None
        self._closed = False
        self.spawns = 0
        self.recycles = 0
        self.retries = 0
        self.fresh_fallbacks = 0

    def validate(
        self,
        rule_text: str,
        *,
        expected_outputs: Optional[Iterable[str]] = None,
        timeout=_SESSION_DEFAULT,
    ) -> PaymentBuildResult:
        payload = {
            "op": "build",
            "key": rule_cache_key(rule_text),
            "text": rule_text,
            "probe": True,
        }
        if expected_outputs is not None:
            payload["expected_outputs"] = sorted(expected_outputs)
        resp = self._run(payload, timeout)
        if resp.get("ok"):
            return PaymentBuildResult(
                ok=True,
                built=bool(resp.get("built")),
                build_seconds=float(resp.get("build_seconds") or 0.0),
                probe_step_seconds=float(resp.get("probe_step_seconds") or 0.0),
                pinned=bool(resp.get("pinned")),
            )
        if resp.get("phase") != "build":
            raise SpeculationError(str(resp.get("error") or resp.get("phase"))[:200])
        return PaymentBuildResult(ok=False, error=str(resp.get("error") or ""))

    def evaluate(
        self,
        rule_text: str,
        inputs: Dict[str, str],
        *,
        key: Optional[str] = None,
        timeout=_SESSION_DEFAULT,
    ) -> PaymentStepResult:
        resp = self._run(
            {
                "op": "step",
                "key": key or rule_cache_key(rule_text),
                "text": rule_text,
                "inputs": dict(inputs or {}),
            },
            timeout,
        )
        if not resp.get("ok"):
            if resp.get("phase") == "build":
                raise PaymentBuildError(str(resp.get("error") or ""))
            if resp.get("phase") == "step":
                raise PaymentStepError(str(resp.get("error") or ""))
            raise SpeculationError(f"payment step failed: {resp.get('error') or resp.get('phase')}")
        raw_outs = resp.get("outputs") or {}
        return PaymentStepResult(
            outputs={str(k): int(v) for k, v in raw_outs.items()},
            built=bool(resp.get("built")),
            build_seconds=float(resp.get("build_seconds") or 0.0),
            step_seconds=float(resp.get("step_seconds") or 0.0),
            rss_bytes=int(resp.get("rss_bytes") or 0),
        )

    def stats(self) -> dict:
        with self._lock:
            out = {}
            if self._worker is not None:
                out = dict(self._worker.call({"op": "stats"}, self._timeout))
                for f in ("request_id", "state_revision", "session_healthy", "ok"):
                    out.pop(f, None)
            out.update(
                pool=self.pool,
                spawns=self.spawns,
                recycles=self.recycles,
                retries=self.retries,
                fresh_fallbacks=self.fresh_fallbacks,
            )
            return out

    def close(self) -> None:
        with self._lock:
            self._closed = True
            w, self._worker = self._worker, None
        if w is not None:
            w.close()

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()
        return False

    def _spawn(self) -> _Worker:
        env = dict(self._env or os.environ)
        env["TAU_PAYMENT_CACHE_SIZE"] = str(self._cache_size)
        env["TAU_PAYMENT_PIN_SECONDS"] = str(self._pin_build_seconds)
        # Ensure child sees both this repo and the loaded native tau directory.
        paths = [os.path.dirname(os.path.abspath(__file__))]
        native_dir = tau_native.native_tau_dir()
        if native_dir:
            if os.path.basename(native_dir) == "tau" and os.path.isfile(os.path.join(native_dir, "__init__.py")):
                paths.append(os.path.dirname(native_dir))
            else:
                paths.append(native_dir)
        existing_pp = env.get("PYTHONPATH", "")
        if existing_pp:
            paths.append(existing_pp)
        env["PYTHONPATH"] = os.pathsep.join(paths)
        self.spawns += 1
        return _Worker(
            python=self._python,
            cwd=self._cwd,
            env=env,
            timeout=self._timeout,
            worker=self._worker_path,
        )

    def _replace(self) -> _Worker:
        old = self._worker
        self._worker = self._spawn()
        if old is not None:
            old.dispose()
        return self._worker

    def _current(self) -> _Worker:
        if self._closed:
            raise WorkerLost("payment evaluator is closed")
        if self._worker is None:
            self._worker = self._spawn()
        return self._worker

    def _needs_recycle(self, w: _Worker) -> bool:
        if w.builds >= self._recycle_builds or w.steps >= self._recycle_steps:
            return True
        if w.requests and w.requests % RSS_PROBE_EVERY == 0:
            try:
                rss = w.call({"op": "stats"}, self._timeout).get("rss_bytes")
            except WorkerLost:
                return True
            return isinstance(rss, int) and rss >= self._recycle_rss_bytes
        return False

    def _exchange(self, payload: dict, timeout):
        w = self._current()
        prior = w.builds
        try:
            return w.call(dict(payload), timeout), w, prior
        except WorkerLost as first:
            self.retries += 1
            w = self._replace()
            try:
                return w.call(dict(payload), timeout), w, 0
            except WorkerLost:
                w.dispose()
                self._worker = None
                raise first from None

    @staticmethod
    def _tally(w: _Worker, resp: dict) -> None:
        if resp.get("built"):
            w.builds += 1
        if resp.get("phase") == "step" and resp.get("ok"):
            w.steps += 1

    def _run(self, payload: dict, timeout) -> dict:
        eff_timeout = self._timeout if timeout is _SESSION_DEFAULT else timeout
        with self._lock:
            w = self._current()
            if self._needs_recycle(w):
                self.recycles += 1
                self._replace()
            resp, w, prior = self._exchange(payload, eff_timeout)
            if not resp.get("ok") and resp.get("phase") in ("build", "step") and prior >= 1:
                self.fresh_fallbacks += 1
                self._replace()
                resp, w, _ = self._exchange(payload, eff_timeout)
            self._tally(w, resp)
            return resp


_pools: Dict[str, PaymentEvaluator] = {}
_pools_lock = threading.Lock()
_atexit_registered = False


def get_payment_evaluator(pool: str = "apply") -> PaymentEvaluator:
    global _atexit_registered
    if pool not in POOL_NAMES:
        raise ValueError(f"unknown payment pool {pool!r}; expected one of {POOL_NAMES}")
    with _pools_lock:
        if pool not in _pools:
            _pools[pool] = PaymentEvaluator(pool=pool)
            if not _atexit_registered:
                atexit.register(close_payment_evaluators)
                _atexit_registered = True
        return _pools[pool]


def close_payment_evaluators() -> None:
    with _pools_lock:
        evs = list(_pools.values())
        _pools.clear()
    for ev in evs:
        ev.close()
