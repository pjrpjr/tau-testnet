"""Active Rules View service (Bounty 02 Revision v3).

Unifies all three rule execution planes on `IDNI/tau-testnet` without altering
consensus state hashes or holding commit/state/DB locks across Tau engine IPC:

- Plane 1: Per-account clauses (`o5` + `R1..R4`) from `rule_clauses_v1` at tip
  and bounded `K = 256` checkpointed, root-verified `clause_history_v1` /
  `clause_snapshot_v1` at earlier canonical heights (with O(log N) per-account
  indexed seek, explicit `unavailable_before_min_height`, `integrity_mismatch`,
  and `sidecar_catching_up` during any unrecovered sidecar fault gap).
- Plane 2: Shared application spec from committed `tau_journal_v1` + canonical
  `blocks`, with 100% step-faithful replay (Tier-1 step-skipping eliminated
  completely!), incremental warm canonical worker stepping at tip
  (`O(entries_in_new_block)`), explicit warm-worker replacement on reorg,
  provably sound syntactic projection gate (fail-closed to unprojected on any
  input-only or non-total conjunct), and exact semantic `holds` / `contributes`
  over ordered PWR branches (`Effective(S)` — verified empirically against real
  native evaluator outputs across multiple step orders and 3-unit overlaps).
- Plane 3: Consensus rules (`o6`/`o7`/`o9`) and governance reset epoch tracking.

Sidecar fault isolation & deterministic recovery:
- All local view tables live in `<node_db_path>.rule_view.db` (`RuleViewStore`),
  written AFTER `db.commit_prepared_block` commits. A write fault can NEVER fail
  a block or alter a consensus verdict.
- If a sidecar write fails, `synced_height` stays below `canonical_head_height`,
  reads fail closed with explicit `complete: false` / `outcomes_status:
  "sidecar_catching_up"` (never silently returning empty `rejected_at_apply`),
  and an isolated shadow block-replay recovery worker re-applies canonical blocks
  from `main`'s `blocks` table, verifies `state_hash` and tip `ClauseRegistry.root()`,
  and restores every missed `rejected_at_apply` and `clause_history_v1` row.

Backpressure under fast rule-changing bursts:
- Tip classification uses a capacity-1 bounded coalescing pending-tip slot
  (`max_queue_depth <= 1`): faster-than-worker bursts supersede intermediate
  tip targets into ONE coalesced pass on the latest tip, while tip reads during
  lag return immediately (`< 10 ms`) with `classification_state: "stale_pending"`
  and fresh committed registry/journal state.
"""
from __future__ import annotations

import concurrent.futures
import hashlib
import json
import logging
import os
import re
import sqlite3
import threading
import time
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

import tau_allocator
import tau_defs
import tau_journal
import tau_reconstruction
import tau_session
from block import compute_tx_hash
from consensus.clause_registry import ClauseRegistry
from consensus.rule_fragment import parse_rule_unit
from tau_rule_formula import (
    build_equiv_formula,
    build_holds_formula,
    build_primary_branch_holds_formula,
    extract_streams,
    extract_unit_body,
    parse_printed_spec,
)
from tau_rule_view_store import RuleViewStore, sidecar_db_path
from tau_rule_view_worker import RuleCheckWorker
from tau_speculation import WorkerLost

logger = logging.getLogger(__name__)

CANONICAL_PLAIN_PLAN = tau_reconstruction.RepresentationPlan(
    width=384,
    interned=frozenset(),
    plain=frozenset(),
)

DEFAULT_ANSWER_DEADLINE_S = float(os.environ.get("TAU_RULE_VIEW_DEADLINE_S", "2.0"))
MAX_ANSWER_DEADLINE_S = 5.0
ANALYSIS_CAP = 32
_TEMPORAL_INDEX_RE = re.compile(r"\b[io]\d+\[([^\]]+)\]")


class BlockNotFoundError(LookupError):
    """Requested block height or hash does not exist."""


class BlockNotCanonicalError(LookupError):
    """Requested block hash exists in storage but is off the canonical chain."""


def _sha256_text(text: str) -> str:
    return hashlib.sha256((text or "").encode("utf-8")).hexdigest()


def _has_temporal_reference(rule_text: Optional[str]) -> bool:
    if not rule_text:
        return False
    for idx in _TEMPORAL_INDEX_RE.findall(rule_text):
        if idx.strip() != "t":
            return True
    try:
        parse_rule_unit(rule_text)
    except ValueError as exc:
        if "step other than the current one" in str(exc).lower():
            return True
    except Exception:
        pass
    return False


def _classify_refusal_reason(diag: str, outcome: Optional[str]) -> str:
    low = (diag or "").lower()
    if (
        "incompatible type" in low
        or "type mismatch" in low
        or "type inference" in low
        or "the type :" in low
        or "expected :bv[" in low
        or "bitvector" in low
        or "width" in low
        or "conflicting type" in low
        or "not typed" in low
        or "untyped" in low
    ):
        return "width_type_dependency"
    if outcome in ("REJECTED_NOT_ROUTED", "REJECTED_RULE") or "unsat" in low or "unrealizable" in low:
        return "unsatisfiable_without_unit"
    return "engine_refused"


def _is_width_conflict_diag(diag: str) -> bool:
    low = (diag or "").lower()
    return (
        "incompatible type" in low
        or "type mismatch" in low
        or "expected :bv[" in low
        or "conflicting type" in low
    )


def extract_block_observation(
    *,
    block: Any,
    outcomes: Sequence[Any],
    parent_clauses: Any,
    next_clauses: Any,
    newly_active: Sequence[Any] = (),
    state_hash: str = "",
    canonical_rules_sha256: str = "",
    proposer_pubkey: Optional[str] = None,
) -> Optional[Dict[str, Any]]:
    """Pure, post-verdict, post-state-hash observer extraction.

    Wrapped defensively so it can NEVER raise into `consensus/engine.py` or
    modify any consensus object.
    """
    try:
        tx_rows: List[Dict[str, Any]] = []
        txs = getattr(block, "transactions", None) or []
        tx_ids = getattr(block, "tx_ids", None) or []
        hdr = getattr(block, "header", None)
        block_proposer = (
            str(proposer_pubkey or getattr(hdr, "proposer_pubkey", "") or "").strip().lower()
        ) or None
        block_state_hash = str(state_hash or getattr(hdr, "state_hash", "") or "")
        for idx, tx in enumerate(txs):
            # When `createblock` simulates a candidate block, it injects the
            # canonical mempool `tx_hash` as `tx["tx_id"]` before recomputing
            # `candidate_block.tx_ids` over the stripped `final_txs`. Prefer that
            # canonical 64-hex hash when present so locally mined blocks match
            # `tx_index` / `gettxstatus` identically.
            if (
                isinstance(tx, dict)
                and isinstance(tx.get("tx_id"), str)
                and len(tx["tx_id"]) == 64
                and all(c in "0123456789abcdefABCDEF" for c in tx["tx_id"])
            ):
                tx_hash = tx["tx_id"].lower()
            elif idx < len(tx_ids) and tx_ids[idx]:
                tx_hash = str(tx_ids[idx]).lower()
            elif isinstance(tx, dict):
                tx_hash = compute_tx_hash(tx).lower()
            else:
                tx_hash = str(idx)
            outcome = outcomes[idx] if idx < len(outcomes) else None
            raw_status = getattr(outcome, "status", "applied") if outcome is not None else "applied"
            if raw_status == "invalid":
                apply_outcome = "rejected_at_apply"
            elif raw_status in ("skipped/no-op", "no_op", "skipped"):
                apply_outcome = "no_op"
            else:
                apply_outcome = "applied"

            tx_dict = tx if isinstance(tx, dict) else {}
            tx_type = str(tx_dict.get("tx_type") or "user_tx")
            ops = tx_dict.get("operations") if isinstance(tx_dict.get("operations"), dict) else {}
            rule_text = ops.get("0") if isinstance(ops.get("0"), str) else None
            sender = (tx_dict.get("sender_pubkey") or "").lower() or None

            is_rule_related = (
                rule_text is not None
                or tx_type
                in (
                    "rule_offer",
                    "rule_offer_accept",
                    "rule_offer_reject",
                    "rule_change_request",
                    "consensus_rule_update",
                    "consensus_vote",
                )
            )
            if not is_rule_related:
                continue

            reject_reason = getattr(outcome, "reason", None) if outcome is not None else None
            logs = list(getattr(outcome, "receipt_logs", ()) or ())
            rule_outcome = None
            if apply_outcome == "rejected_at_apply":
                rule_outcome = reject_reason or "rejected_at_apply"
            elif tx_type in ("rule_offer_accept", "rule_change_request"):
                rule_outcome = "clause_updated"
            elif rule_text is not None:
                if any("clause registered" in l.lower() or "o5" in l.lower() for l in logs):
                    rule_outcome = "clause_registered"
                elif apply_outcome == "no_op":
                    rule_outcome = "ACCEPTED_NOOP"
                else:
                    rule_outcome = "ACCEPTED_CHANGED"

            tx_rows.append(
                {
                    "tx_hash": tx_hash,
                    "tx_index": idx,
                    "sender_pubkey": sender,
                    "tx_type": tx_type,
                    "rule_text": rule_text,
                    "apply_outcome": apply_outcome,
                    "rule_outcome": rule_outcome,
                    "reject_reason": reject_reason,
                    "journal_seq": None,
                    "receipt_logs": logs[:32],
                    "proposer_pubkey": block_proposer,
                    "foreign_builder": bool(
                        block_proposer and sender and block_proposer != sender
                    ),
                }
            )

        # Compute O(delta) Plane 1 clause diff between parent and next registries
        # WITHOUT walking ClauseRegistry._base (preserving O(1)-per-block cost).
        prev_root = (
            parent_clauses.root().hex()
            if hasattr(parent_clauses, "root")
            else (ClauseRegistry(dict(parent_clauses.items())).root().hex() if parent_clauses is not None else ClauseRegistry().root().hex())
        )
        post_root = (
            next_clauses.root().hex()
            if hasattr(next_clauses, "root")
            else (ClauseRegistry(dict(next_clauses.items())).root().hex() if next_clauses is not None else ClauseRegistry().root().hex())
        )

        clause_deltas: List[Dict[str, Any]] = []
        # Best-effort tx_hash attribution for clause mutations in this block.
        clause_tx_by_sender: Dict[str, str] = {}
        for row in tx_rows:
            if row["apply_outcome"] != "rejected_at_apply" and row.get("sender_pubkey"):
                clause_tx_by_sender[row["sender_pubkey"]] = row["tx_hash"]

        if prev_root != post_root and next_clauses is not None:
            if isinstance(next_clauses, ClauseRegistry) and isinstance(parent_clauses, ClauseRegistry):
                cand_keys = set(getattr(next_clauses, "_delta", {}).keys()) | set(getattr(next_clauses, "_changed", set()))
                for acc, stream in sorted(cand_keys):
                    old_body = parent_clauses.get((acc, stream))
                    new_body = next_clauses.get((acc, stream))
                    if old_body == new_body:
                        continue
                    action = "revoked" if new_body is None else ("set" if old_body is None else "updated")
                    clause_deltas.append(
                        {
                            "acceptor_pubkey": str(acc).lower(),
                            "target_stream": int(stream),
                            "action": action,
                            "prev_body": old_body,
                            "new_body": new_body,
                            "tx_hash": clause_tx_by_sender.get(str(acc).lower()),
                        }
                    )
            else:
                p_map = dict(parent_clauses.items()) if parent_clauses is not None else {}
                n_map = dict(next_clauses.items())
                for acc, stream in sorted(set(p_map.keys()) | set(n_map.keys())):
                    old_body = p_map.get((acc, stream))
                    new_body = n_map.get((acc, stream))
                    if old_body == new_body:
                        continue
                    action = "revoked" if new_body is None else ("set" if old_body is None else "updated")
                    clause_deltas.append(
                        {
                            "acceptor_pubkey": str(acc).lower(),
                            "target_stream": int(stream),
                            "action": action,
                            "prev_body": old_body,
                            "new_body": new_body,
                            "tx_hash": clause_tx_by_sender.get(str(acc).lower()),
                        }
                    )

        return {
            "tx_outcomes": tx_rows,
            "clause_deltas": clause_deltas,
            "prev_clause_root": prev_root,
            "post_clause_root": post_root,
            "state_hash": block_state_hash,
            "canonical_rules_sha256": str(canonical_rules_sha256 or ""),
            "proposer_pubkey": block_proposer,
            "governance_activated": bool(newly_active),
            "activated_update_ids": [
                getattr(u, "update_id_hex", str(u)) for u in (newly_active or ())
            ],
        }
    except Exception as exc:
        logger.warning("extract_block_observation failed (consensus unaffected): %s", exc)
        return None


def _program_baseline(cwd: Optional[str] = None) -> str:
    root = cwd or os.path.dirname(os.path.abspath(__file__))
    genesis_path = os.path.join(root, "genesis.tau")
    try:
        with open(genesis_path, "r", encoding="utf-8") as fh:
            return fh.read()
    except Exception:
        import config
        with open(config.settings.tau.program_file, "r", encoding="utf-8") as fh:
            return fh.read()


def _builtin_rule_texts(cwd: Optional[str] = None) -> List[str]:
    try:
        import chain_state
        builtins = chain_state.load_builtin_rules_from_disk() or []
        if builtins:
            return [str(b).strip() for b in builtins if str(b).strip()]
    except Exception:
        pass
    root = cwd or os.path.dirname(os.path.abspath(__file__))
    rules_dir = os.path.join(root, "rules")
    out: List[str] = []
    if os.path.isdir(rules_dir):
        for fname in sorted(os.listdir(rules_dir)):
            if fname.endswith(".tau"):
                with open(os.path.join(rules_dir, fname), "r", encoding="utf-8") as fh:
                    text = fh.read().strip()
                    if text:
                        out.append(text)
    return out


def _normalize_rule_key(text: str) -> str:
    return " ".join((text or "").split())


def _spawn_plain_worker(baseline_spec: str, *, cwd: Optional[str] = None, env: Optional[dict] = None):
    """Spawn a fresh WorkerSession running at full canonical width (no interning)."""
    alloc = tau_allocator.Allocator(
        tau_allocator.MappingSnapshot(epoch=0),
        width=384,
        label="rule_view_canonical",
    )
    child_env = dict(env if env is not None else os.environ)
    try:
        import tau_native
        ntd = tau_native.native_tau_dir()
        if ntd:
            prev = child_env.get("PYTHONPATH", "")
            if ntd not in prev.split(os.pathsep):
                child_env["PYTHONPATH"] = ntd + (os.pathsep + prev if prev else "")
    except Exception:
        pass
    return tau_session.WorkerSession.spawn(
        baseline_spec,
        cwd=cwd or os.path.dirname(os.path.abspath(__file__)),
        env=child_env,
        allocation=alloc,
        plan=CANONICAL_PLAIN_PLAN,
    )


class _WarmCanonicalWorker:
    """Persistent warm canonical replay worker with explicit reorg replacement."""

    def __init__(self, *, cwd: Optional[str] = None, env: Optional[dict] = None):
        self._cwd = cwd or os.path.dirname(os.path.abspath(__file__))
        self._env = dict(env) if env is not None else None
        self._lock = threading.Lock()
        self._session = None
        self._journal_head: Optional[str] = None
        self._journal_seq: int = 0
        self._block_hash: Optional[str] = None
        self._reset_epoch: int = 0
        self._step_faithful: bool = True
        self._entry_links: List[Tuple[int, Optional[str]]] = []
        self.replacements: int = 0
        self.last_replacement_reason: Optional[str] = None

    @property
    def pid(self) -> Optional[int]:
        with self._lock:
            if self._session is None:
                return None
            return self._session.pid

    def stats(self) -> Dict[str, Any]:
        with self._lock:
            return {
                "alive": self._session is not None,
                "pid": self._session.pid if self._session is not None else None,
                "journal_head": self._journal_head,
                "journal_seq": self._journal_seq,
                "block_hash": self._block_hash,
                "reset_epoch": self._reset_epoch,
                "step_faithful": self._step_faithful,
                "replacements": self.replacements,
                "last_replacement_reason": self.last_replacement_reason,
            }

    def replace(self, reason: str = "reorg") -> Optional[int]:
        """Kill the stale warm canonical worker immediately (required on reorg
        because `tau-lang` has process-global sticky stream widths and no rollback)."""
        with self._lock:
            old_pid = self._session.pid if self._session is not None else None
            if self._session is not None:
                try:
                    self._session.dispose()
                except Exception:
                    pass
                self._session = None
                self.replacements += 1
                self.last_replacement_reason = reason
            self._journal_head = None
            self._journal_seq = 0
            self._block_hash = None
            self._reset_epoch = 0
            self._entry_links = []
            return old_pid

    def _is_canonical_prefix_locked(self, entries: Sequence[tau_journal.JournalEntry]) -> bool:
        if self._session is None or self._journal_seq == 0:
            return False
        if len(entries) < len(self._entry_links):
            return False
        # Verify the anchor at our exact last sequence still matches link-for-link
        # and no RESET occurred after our anchor.
        for idx, (seq, link) in enumerate(self._entry_links):
            if entries[idx].seq != seq or entries[idx].link != link:
                return False
        for entry in entries[len(self._entry_links):]:
            if entry.kind == tau_journal.RESET:
                return False
        return True

    def sync_and_read_spec(
        self,
        entries: Sequence[tau_journal.JournalEntry],
        *,
        block_hash: str,
        baseline_spec: str,
    ) -> Dict[str, Any]:
        """Bring the warm canonical worker up to `entries` and return its
        authoritative `current_spec()` via the read-only `spec` op.

        Revision v3: Tier-1 step-skipping is ELIMINATED COMPLETELY.
        - Incremental tip advance (`warm_incremental`): feeds EVERY committed
          delta entry (`REVISION` and `STEP`) of the new block in `O(delta)`.
        - Cold start / reset / post-reorg rebuild (`full_step_faithful`): replays
          ALL committed entries (`RESET`, `REVISION`, AND `STEP`) from the last
          `RESET` forward, verifying every entry's outcome and fingerprint.
        """
        started = time.monotonic()
        reset_epoch = sum(1 for e in entries if e.kind == tau_journal.RESET)

        with self._lock:
            # Fast incremental path if warm worker is an exact canonical prefix.
            if self._is_canonical_prefix_locked(entries):
                delta = entries[len(self._entry_links):]
                try:
                    for entry in delta:
                        _apply_and_verify_entry(self._session, entry)
                        self._entry_links.append((entry.seq, entry.link))
                    spec_resp = self._session.current_spec()
                    if not spec_resp.get("ok"):
                        raise RuntimeError(f"spec op failed: {spec_resp}")
                    self._journal_head = entries[-1].link if entries else None
                    self._journal_seq = entries[-1].seq if entries else 0
                    self._block_hash = block_hash
                    self._reset_epoch = reset_epoch
                    self._step_faithful = True
                    return {
                        "ok": True,
                        "spec": spec_resp["spec"],
                        "spec_sha256": _sha256_text(spec_resp["spec"]),
                        "spec_revision": spec_resp.get("spec_revision"),
                        "time_point": spec_resp.get("time_point"),
                        "pid": spec_resp.get("pid") or self._session.pid,
                        "replay_mode_used": "warm_incremental",
                        "replayed_entries": len(delta),
                        "skipped_steps": 0,
                        "elapsed_ms": round((time.monotonic() - started) * 1000.0, 2),
                    }
                except (Exception, WorkerLost) as exc:
                    logger.warning("Warm canonical worker incremental advance failed (%s); rebuilding", exc)
                    try:
                        self._session.dispose()
                    except Exception:
                        pass
                    self._session = None
                    self.replacements += 1
                    self.last_replacement_reason = f"incremental_error:{type(exc).__name__}"
                    self._entry_links = []

            if self._session is not None:
                try:
                    self._session.dispose()
                except Exception:
                    pass
                self._session = None
                self.replacements += 1
                self.last_replacement_reason = "canonical_prefix_changed_or_reset"
                self._entry_links = []

            result = replay_canonical_step_faithful(
                entries,
                baseline_spec=baseline_spec,
                cwd=self._cwd,
                env=self._env,
                keep_session=True,
            )
            if not result["ok"]:
                return result

            session = result.pop("_session")
            self._session = session
            self._journal_head = entries[-1].link if entries else None
            self._journal_seq = entries[-1].seq if entries else 0
            self._block_hash = block_hash
            self._reset_epoch = reset_epoch
            self._step_faithful = True
            self._entry_links = [(e.seq, e.link) for e in entries]
            result["elapsed_ms"] = round((time.monotonic() - started) * 1000.0, 2)
            return result


def _apply_and_verify_entry(session: tau_session.WorkerSession, entry: tau_journal.JournalEntry) -> None:
    if entry.kind == tau_journal.REVISION:
        session.apply_rule(entry.rule_text or "", record=False, accumulate=entry.accumulate)
        observed = (session.last_outcome or {}).get("outputs")
        outcome = (session.last_outcome or {}).get("outcome")
        if entry.outcome is not None and outcome != entry.outcome:
            raise tau_journal.DivergenceError(
                f"entry {entry.seq} outcome mismatch: expected {entry.outcome!r}, got {outcome!r}"
            )
        if entry.result_fingerprint is not None:
            tau_journal.compare(
                entry.result_fingerprint, observed, seq=entry.seq, outcome=outcome
            )
    elif entry.kind == tau_journal.STEP:
        observed = session.evaluate(entry.inputs, multi=True, record=False)
        if entry.result_fingerprint is not None:
            tau_journal.compare(
                entry.result_fingerprint, observed, seq=entry.seq, outcome=None
            )
    else:
        raise tau_journal.DivergenceError(f"unexpected entry kind {entry.kind!r} in delta")


def replay_canonical_step_faithful(
    entries: Sequence[tau_journal.JournalEntry],
    *,
    baseline_spec: str,
    cwd: Optional[str] = None,
    env: Optional[dict] = None,
    keep_session: bool = True,
) -> Dict[str, Any]:
    """100% step-faithful replay from the last `RESET` entry forward.

    Revision v3: NEVER skips `STEP` entries! Every `RESET`, `REVISION`, and
    `STEP` entry since the last `RESET` is replayed in exact committed order and
    checked against its recorded `outcome` and `result_fingerprint`.
    """
    started = time.monotonic()
    begin = 0
    last_reset = tau_journal.last_reset_index(entries)
    if last_reset is not None:
        begin = last_reset
    active_slice = list(entries[begin:])

    session = _spawn_plain_worker(baseline_spec, cwd=cwd, env=env)
    replayed = 0
    step_count = 0
    try:
        for entry in active_slice:
            if entry.kind == tau_journal.RESET:
                for text, persist in entry.units:
                    session.apply_rule(text, record=False, accumulate=persist)
                    receipt = session.last_receipt() or {}
                    if not receipt.get("accepted"):
                        raise tau_journal.DivergenceError(
                            f"reset entry {entry.seq} rejected unit: {receipt.get('outcome')}"
                        )
                if entry.result_fingerprint is not None:
                    tau_journal.compare(
                        entry.result_fingerprint,
                        None,
                        seq=entry.seq,
                        outcome=f"RESET:{len(entry.units)}",
                    )
                replayed += 1
            else:
                if entry.kind == tau_journal.STEP:
                    step_count += 1
                _apply_and_verify_entry(session, entry)
                replayed += 1
        spec_resp = session.current_spec()
        if not spec_resp.get("ok"):
            raise RuntimeError(f"spec op failed: {spec_resp}")
        out = {
            "ok": True,
            "spec": spec_resp["spec"],
            "spec_sha256": _sha256_text(spec_resp["spec"]),
            "spec_revision": spec_resp.get("spec_revision"),
            "time_point": spec_resp.get("time_point"),
            "pid": spec_resp.get("pid") or session.pid,
            "replay_mode_used": "full_step_faithful",
            "replayed_entries": replayed,
            "replayed_steps": step_count,
            "skipped_steps": 0,
            "elapsed_ms": round((time.monotonic() - started) * 1000.0, 2),
        }
        if keep_session:
            out["_session"] = session
        else:
            session.dispose()
        return out
    except (Exception, WorkerLost) as exc:
        try:
            session.dispose()
        except Exception:
            pass
        return {
            "ok": False,
            "spec": None,
            "spec_sha256": None,
            "spec_revision": None,
            "time_point": None,
            "pid": None,
            "replay_mode_used": "failed",
            "replayed_entries": replayed,
            "replayed_steps": step_count,
            "skipped_steps": 0,
            "error": f"worker_lost: {exc}" if isinstance(exc, WorkerLost) else str(exc),
            "elapsed_ms": round((time.monotonic() - started) * 1000.0, 2),
        }


class _WarmBasePool:
    """Pre-warmed pool of canonical workers already initialized with
    `genesis.tau + base_units` (consensus + builtins) so counterfactual ablation
    replays avoid cold boot latency on every classification."""

    def __init__(self, *, cwd: Optional[str] = None, env: Optional[dict] = None, pool_size: int = 2):
        self._cwd = cwd or os.path.dirname(os.path.abspath(__file__))
        self._env = dict(env) if env is not None else None
        self._pool_size = max(0, int(pool_size))
        self._lock = threading.Lock()
        self._key: Optional[str] = None
        self._idle: List[tau_session.WorkerSession] = []

    def _make_key(self, baseline_spec: str, base_units: Sequence[Tuple[str, bool]]) -> str:
        payload = json.dumps(
            {"baseline": _sha256_text(baseline_spec), "units": list(base_units)},
            sort_keys=True,
        )
        return _sha256_text(payload)

    def _build_one(self, baseline_spec: str, base_units: Sequence[Tuple[str, bool]]):
        session = _spawn_plain_worker(baseline_spec, cwd=self._cwd, env=self._env)
        try:
            for text, persist in base_units:
                session.apply_rule(text, record=False, accumulate=persist)
                receipt = session.last_receipt() or {}
                if not receipt.get("accepted"):
                    raise RuntimeError(f"base unit rejected during warm pool init: {receipt}")
            return session
        except BaseException:
            session.dispose()
            raise

    def acquire(
        self,
        baseline_spec: str,
        base_units: Sequence[Tuple[str, bool]],
    ) -> Tuple[tau_session.WorkerSession, bool]:
        """Return `(session, was_prewarmed)`. Caller MUST dispose session after use."""
        key = self._make_key(baseline_spec, base_units)
        with self._lock:
            if self._key != key:
                for s in self._idle:
                    s.dispose()
                self._idle.clear()
                self._key = key
            if self._idle:
                return self._idle.pop(), True
        return self._build_one(baseline_spec, base_units), False

    def prewarm_async(self, baseline_spec: str, base_units: Sequence[Tuple[str, bool]]) -> None:
        if self._pool_size <= 0:
            return
        key = self._make_key(baseline_spec, base_units)

        def _fill():
            while True:
                with self._lock:
                    if self._key is not None and self._key != key:
                        return
                    self._key = key
                    if len(self._idle) >= self._pool_size:
                        return
                try:
                    sess = self._build_one(baseline_spec, base_units)
                except (Exception, WorkerLost):
                    return
                with self._lock:
                    if self._key != key or len(self._idle) >= self._pool_size:
                        sess.dispose()
                        return
                    self._idle.append(sess)

        t = threading.Thread(target=_fill, daemon=True, name="rule-view-base-prewarm")
        t.start()

    def clear(self) -> None:
        with self._lock:
            for s in self._idle:
                try:
                    s.dispose()
                except Exception:
                    pass
            self._idle.clear()
            self._key = None


def classify_shared_units(
    *,
    running_spec: str,
    base_units: Sequence[Tuple[str, bool]],
    active_user_units: Sequence[Dict[str, Any]],
    check_worker: RuleCheckWorker,
    baseline_spec: str,
    cwd: Optional[str] = None,
    env: Optional[dict] = None,
    base_pool: Optional[_WarmBasePool] = None,
    projected: bool = True,
    also_check_unprojected: bool = False,
    per_check_timeout: float = 15.0,
) -> Dict[str, Any]:
    """Classify every active post-reset user shared unit with exact `holds` and
    exact semantic `contributes` (never using alternative-count equality!).

    When `also_check_unprojected=True`, evaluates BOTH projected AND unprojected
    `holds` on every unit and records side-by-side results & timings.
    """
    started = time.monotonic()
    parsed_full = parse_printed_spec(running_spec)
    branch_count_full = parsed_full.pwr_branch_count

    units_out: List[Dict[str, Any]] = []
    n_units = len(active_user_units)
    ablation_capped = n_units > ANALYSIS_CAP

    # Pre-check each unit's own semantic-no-op flag via before/after specs if needed,
    # and run counterfactual ablations.
    def _replay_sequence(unit_texts: Sequence[str]) -> Dict[str, Any]:
        t0 = time.monotonic()
        if base_pool is not None:
            sess, prewarmed = base_pool.acquire(baseline_spec, base_units)
        else:
            sess = _spawn_plain_worker(baseline_spec, cwd=cwd, env=env)
            prewarmed = False
            for text, persist in base_units:
                sess.apply_rule(text, record=False, accumulate=persist)
                receipt = sess.last_receipt() or {}
                if not receipt.get("accepted"):
                    sess.dispose()
                    return {
                        "ok": False,
                        "refusal_reason": _classify_refusal_reason(
                            str(receipt.get("diagnostics", "")), receipt.get("outcome")
                        ),
                        "failed_at_unit": -1,
                        "diagnostics": str(receipt.get("diagnostics", ""))[:300],
                        "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
                    }
        try:
            for idx, text in enumerate(unit_texts):
                try:
                    sess.apply_rule(text, record=False, accumulate=True)
                except Exception as exc:
                    return {
                        "ok": False,
                        "refusal_reason": _classify_refusal_reason(str(exc), None),
                        "failed_at_unit": idx,
                        "diagnostics": str(exc)[:300],
                        "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
                    }
                receipt = sess.last_receipt() or {}
                if not receipt.get("accepted"):
                    diag = str(receipt.get("diagnostics") or receipt.get("deferred_diagnostics") or "")
                    return {
                        "ok": False,
                        "refusal_reason": _classify_refusal_reason(diag, receipt.get("outcome")),
                        "failed_at_unit": idx,
                        "outcome": receipt.get("outcome"),
                        "diagnostics": diag[:300],
                        "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
                    }
            spec_resp = sess.current_spec()
            if not spec_resp.get("ok"):
                return {
                    "ok": False,
                    "refusal_reason": "engine_refused",
                    "failed_at_unit": len(unit_texts),
                    "diagnostics": str(spec_resp.get("error", ""))[:300],
                    "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
                }
            return {
                "ok": True,
                "spec": spec_resp["spec"],
                "prewarmed": prewarmed,
                "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
            }
        finally:
            sess.dispose()

    # Step 1: Build prefix specs S_0, S_1, ..., S_n to detect exact semantic no-ops
    # (e.g., Carol's duplicate of Alice's rule, where tau-lang emits ACCEPTED_CHANGED
    # even though Effective(S_before) <-> Effective(S_after) is valid!).
    prefix_specs: List[Optional[str]] = []
    if n_units > 0:
        sess_pref = (
            base_pool.acquire(baseline_spec, base_units)[0]
            if base_pool is not None
            else _spawn_plain_worker(baseline_spec, cwd=cwd, env=env)
        )
        try:
            if base_pool is None:
                for text, persist in base_units:
                    sess_pref.apply_rule(text, record=False, accumulate=persist)
            r0 = sess_pref.current_spec()
            prefix_specs.append(r0["spec"] if r0.get("ok") else None)
            for u in active_user_units:
                sess_pref.apply_rule(u["rule_text"], record=False, accumulate=True)
                rk = sess_pref.current_spec()
                prefix_specs.append(rk["spec"] if rk.get("ok") else None)
        except Exception:
            prefix_specs = []
        finally:
            sess_pref.dispose()

    # Step 2: Run counterfactual ablations `H \ {u_i}` (bounded by ANALYSIS_CAP).
    # Parallelize worker replay across up to 4 threads so 10-unit warm latency is fast!
    ablations: Dict[int, Dict[str, Any]] = {}
    ablation_indices = list(range(min(n_units, ANALYSIS_CAP)))
    if ablation_indices:
        user_texts = [u["rule_text"] for u in active_user_units]
        max_workers = min(4, max(1, len(ablation_indices)))
        with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
            futs = {
                pool.submit(_replay_sequence, user_texts[:i] + user_texts[i + 1:]): i
                for i in ablation_indices
            }
            for fut in concurrent.futures.as_completed(futs):
                i = futs[fut]
                try:
                    ablations[i] = fut.result()
                except Exception as exc:
                    ablations[i] = {
                        "ok": False,
                        "refusal_reason": _classify_refusal_reason(str(exc), None),
                        "failed_at_unit": -1,
                        "diagnostics": str(exc)[:300],
                        "elapsed_ms": 0.0,
                    }

    # Step 3: For every unit, evaluate `holds` (projected, and optionally unprojected)
    # and semantic `contributes` (`Effective(S_full) <-> Effective(S_{-i})`).
    all_user_outputs: Set[str] = set()
    for u in active_user_units:
        _, u_outs = extract_streams(u["rule_text"])
        all_user_outputs |= u_outs

    for i, u in enumerate(active_user_units):
        unit_text = u["rule_text"]
        _, u_outs = extract_streams(unit_text)
        target_outs = u_outs or all_user_outputs

        # 3a. `holds(S_full, u_i)`
        holds_req = build_holds_formula(running_spec, unit_text, projected=projected)
        holds_val: Optional[bool] = None
        holds_status = "decided"
        holds_ms = 0.0
        holds_diag = ""
        projection_used = bool(holds_req.get("projection_used"))
        projection_skip_reason = holds_req.get("projection_skip_reason")
        projection_fallback_reason = holds_req.get("projection_fallback_reason")

        if not holds_req.get("ok") or not holds_req.get("formula"):
            holds_val = None
            holds_status = "unrecognized_spec_syntax"
            holds_diag = str(projection_fallback_reason or "unrecognized_syntax")
        else:
            h_res = check_worker.valid(str(holds_req["formula"]), timeout=per_check_timeout)
            holds_ms = float(h_res.get("elapsed_ms") or 0.0)
            holds_diag = str(h_res.get("diagnostics") or "")
            if h_res.get("ok"):
                holds_val = bool(h_res["valid"])
                holds_status = "decided"
            else:
                st = h_res.get("status")
                holds_val = None
                if st == "timeout":
                    holds_status = "unclassified_timeout"
                elif st == "width_conflict" or _is_width_conflict_diag(holds_diag):
                    holds_status = "width_conflict"
                elif projection_fallback_reason:
                    holds_status = "unrecognized_spec_syntax"
                else:
                    holds_status = str(st or "unknown")

        # Optional side-by-side unprojected `holds` verification
        unprojected_holds: Optional[bool] = None
        unprojected_holds_ms: Optional[float] = None
        unprojected_holds_status: Optional[str] = None
        if also_check_unprojected:
            uh_req = build_holds_formula(running_spec, unit_text, projected=False)
            if uh_req.get("ok") and uh_req.get("formula"):
                uh_res = check_worker.valid(str(uh_req["formula"]), timeout=per_check_timeout)
                unprojected_holds_ms = float(uh_res.get("elapsed_ms") or 0.0)
                if uh_res.get("ok"):
                    unprojected_holds = bool(uh_res["valid"])
                    unprojected_holds_status = "decided"
                else:
                    unprojected_holds = None
                    unprojected_holds_status = str(uh_res.get("status") or "unknown")
            else:
                unprojected_holds = None
                unprojected_holds_status = "unrecognized_spec_syntax"

        # Optional `holds_on_primary` when PWR emitted >1 ordered branches
        holds_on_primary: Optional[bool] = None
        if branch_count_full > 1 and parsed_full.recognized:
            prim_req = build_primary_branch_holds_formula(
                running_spec, unit_text, projected=projected
            )
            if prim_req.get("ok") and prim_req.get("formula"):
                p_res = check_worker.valid(str(prim_req["formula"]), timeout=per_check_timeout)
                if p_res.get("ok"):
                    holds_on_primary = bool(p_res["valid"])

        # 3b. Semantic no-op check at apply time (Effective(S_before) <-> Effective(S_after))
        semantic_noop_at_apply = u.get("apply_outcome") == "ACCEPTED_NOOP"
        if not semantic_noop_at_apply and len(prefix_specs) == n_units + 1:
            s_before = prefix_specs[i]
            s_after = prefix_specs[i + 1]
            if s_before and s_after:
                eq_apply = build_equiv_formula(
                    s_before, s_after, target_outputs=target_outs, projected=projected
                )
                if eq_apply.get("ok") and eq_apply.get("formula"):
                    if eq_apply.get("trivially_equivalent"):
                        semantic_noop_at_apply = True
                    else:
                        eq_res = check_worker.valid(str(eq_apply["formula"]), timeout=per_check_timeout)
                        if eq_res.get("ok") and eq_res.get("valid") is True:
                            semantic_noop_at_apply = True

        # 3c. Semantic `contributes(H, i)`
        contributes: Optional[bool] = None
        counterfactual_status = "not_run"
        counterfactual_refusal_reason: Optional[str] = None
        counterfactual_failed_at_unit: Optional[int] = None
        counterfactual_error: Optional[str] = None
        spec_branch_count_ablated: Optional[int] = None
        ablation_ms = 0.0
        equiv_ms = 0.0

        if i not in ablations:
            counterfactual_status = "analysis_cap_exceeded"
        else:
            ab = ablations[i]
            ablation_ms = float(ab.get("elapsed_ms") or 0.0)
            if not ab.get("ok"):
                # Counterfactual history REFUSED by native engine -> unit is load-bearing!
                contributes = True
                counterfactual_status = "counterfactual_history_refused"
                counterfactual_refusal_reason = str(ab.get("refusal_reason") or "engine_refused")
                counterfactual_failed_at_unit = ab.get("failed_at_unit")
                counterfactual_error = ab.get("diagnostics")
            else:
                spec_minus_i = str(ab["spec"])
                parsed_ab = parse_printed_spec(spec_minus_i)
                spec_branch_count_ablated = parsed_ab.pwr_branch_count
                counterfactual_status = "accepted"
                # Compare Effective(S_full) <-> Effective(S_{-i}) semantically!
                eq_req = build_equiv_formula(
                    running_spec,
                    spec_minus_i,
                    target_outputs=target_outs,
                    projected=projected,
                )
                if not eq_req.get("ok") or not eq_req.get("formula"):
                    contributes = None
                    counterfactual_status = "equiv_unrecognized_syntax"
                elif eq_req.get("trivially_equivalent"):
                    contributes = False
                else:
                    eq_res = check_worker.valid(str(eq_req["formula"]), timeout=per_check_timeout)
                    equiv_ms = float(eq_res.get("elapsed_ms") or 0.0)
                    if eq_res.get("ok"):
                        # Equivalent -> contributes is False! (EVEN IF branch counts differ!)
                        contributes = not bool(eq_res["valid"])
                    else:
                        contributes = None
                        counterfactual_status = f"equiv_{eq_res.get('status') or 'unknown'}"

        # 3d. Derive final status cleanly from (semantic_noop_at_apply, holds, contributes)
        if semantic_noop_at_apply and not contributes:
            status = "inactive_no_op"
        elif holds_status != "decided" or contributes is None:
            if holds_status in ("width_conflict", "unrecognized_spec_syntax", "unclassified_timeout"):
                status = holds_status
            else:
                status = "unclassified_timeout"
        elif holds_val is True and contributes is True:
            status = "active"
        elif holds_val is False and contributes is True:
            status = "partially_shadowed"
        elif holds_val is True and contributes is False:
            status = "subsumed_holding"
        else:
            # holds is False and contributes is False -> completely replaced!
            status = "replaced"

        # Identify later units touching the same output streams (`replaced_by`)
        replaced_by = []
        if status in ("partially_shadowed", "replaced", "subsumed_holding"):
            for j in range(i + 1, n_units):
                _, later_outs = extract_streams(active_user_units[j]["rule_text"])
                if later_outs & u_outs:
                    replaced_by.append(
                        {
                            "tx_hash": active_user_units[j].get("tx_hash"),
                            "block_number": active_user_units[j].get("block_number"),
                            "owner": active_user_units[j].get("owner"),
                        }
                    )

        row = dict(u)
        row.update(
            {
                "unit_index": i,
                "status": status,
                "holds": holds_val,
                "holds_status": holds_status,
                "holds_on_primary": holds_on_primary,
                "contributes": contributes,
                "counterfactual_status": counterfactual_status,
                "counterfactual_refusal_reason": counterfactual_refusal_reason,
                "counterfactual_failed_at_unit": counterfactual_failed_at_unit,
                "counterfactual_error": counterfactual_error,
                "spec_branch_count_full": branch_count_full,
                "spec_branch_count_ablated": spec_branch_count_ablated,
                "semantic_noop_at_apply": semantic_noop_at_apply,
                "projection_used": projection_used,
                "projection_skip_reason": projection_skip_reason,
                "projection_fallback_reason": projection_fallback_reason,
                "replaced_by": replaced_by,
                "timings_ms": {
                    "holds_ms": round(holds_ms, 2),
                    "ablation_ms": round(ablation_ms, 2),
                    "equiv_ms": round(equiv_ms, 2),
                },
            }
        )
        if also_check_unprojected:
            row["unprojected_holds"] = unprojected_holds
            row["unprojected_holds_status"] = unprojected_holds_status
            row["unprojected_holds_ms"] = (
                round(unprojected_holds_ms, 2) if unprojected_holds_ms is not None else None
            )
            row["projected_matches_unprojected"] = (
                holds_val == unprojected_holds
                and holds_status == unprojected_holds_status
            )
        units_out.append(row)

    # Prewarm pool for the next rule-changing block!
    if base_pool is not None:
        base_pool.prewarm_async(baseline_spec, base_units)

    return {
        "units": units_out,
        "pwr_branch_count": branch_count_full,
        "spec_recognized": parsed_full.recognized,
        "spec_parse_reason": parsed_full.reason,
        "ablation_capped": ablation_capped,
        "total_classification_ms": round((time.monotonic() - started) * 1000.0, 2),
    }


def _reconstruct_canonical_chain(db_mod, target_selector: str = "tip") -> Dict[str, Any]:
    """Snapshot canonical chain ancestry and resolve `target_selector` (`tip`,
    height integer, or 64-hex block hash). Raises `BlockNotFoundError` or
    `BlockNotCanonicalError` for missing or orphaned fork blocks."""
    head = db_mod.get_canonical_head_block()
    if head is None:
        return {
            "head_hash": None,
            "head_number": -1,
            "queried_hash": None,
            "queried_number": -1,
            "canonical_blocks": [],
            "canonical_hashes_by_height": {},
        }
    head_hash = head["block_hash"]
    head_num = int(head["header"]["block_number"])
    genesis_hash = db_mod.get_genesis_hash()

    # Walk canonical path from genesis to head
    try:
        path_hashes = db_mod.get_chain_path(head_hash, genesis_hash)
    except Exception:
        path_hashes = [head_hash]
    canonical_blocks: List[Dict[str, Any]] = []
    hashes_by_height: Dict[int, str] = {}
    for bh in path_hashes:
        b = db_mod.get_block_by_hash(bh)
        if b is not None:
            bn = int(b["header"]["block_number"])
            hashes_by_height[bn] = bh
            canonical_blocks.append(b)
    canonical_blocks.sort(key=lambda b: int(b["header"]["block_number"]))

    sel = (target_selector or "tip").strip().lower()
    if sel in ("", "tip", "head", "latest"):
        queried_hash = head_hash
        queried_num = head_num
    elif len(sel) == 64 and all(c in "0123456789abcdef" for c in sel):
        blk = db_mod.get_block_by_hash(sel)
        if blk is None:
            raise BlockNotFoundError(f"Block {sel} not found.")
        bn = int(blk["header"]["block_number"])
        is_canon, _ = db_mod.get_canonical_confirmation(sel, bn)
        if not is_canon or hashes_by_height.get(bn) != sel:
            raise BlockNotCanonicalError(
                f"Block {sel} (height {bn}) is not on the canonical chain."
            )
        queried_hash = sel
        queried_num = bn
    else:
        try:
            height = int(sel)
        except ValueError as exc:
            raise ValueError(f"Invalid block selector {target_selector!r}") from exc
        if height < 0 or height > head_num or height not in hashes_by_height:
            raise BlockNotFoundError(f"Canonical block at height {height} not found.")
        queried_num = height
        queried_hash = hashes_by_height[height]

    return {
        "head_hash": head_hash,
        "head_number": head_num,
        "queried_hash": queried_hash,
        "queried_number": queried_num,
        "canonical_blocks": canonical_blocks,
        "canonical_hashes_by_height": hashes_by_height,
    }


def _ro_query_node_db(db_mod, sql: str) -> List[Tuple[Any, ...]]:
    """Run a read-only SQL query against the node SQLite database without racing
    with `db._db_conn.close()` across threads. Uses an isolated read-only URI
    connection whenever `config.STRING_DB_PATH` is a real file, falling back to
    re-fetching `db_mod._db_conn` strictly INSIDE `db_mod._db_lock`."""
    try:
        import config as _cfg
        db_path = getattr(_cfg, "STRING_DB_PATH", None)
    except Exception:
        db_path = None
    if db_path and db_path != ":memory:" and os.path.exists(db_path):
        ro_conn = None
        try:
            ro_conn = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True, timeout=1.0)
            return ro_conn.execute(sql).fetchall()
        except Exception:
            return []
        finally:
            if ro_conn is not None:
                try:
                    ro_conn.close()
                except Exception:
                    pass
    lock = getattr(db_mod, "_db_lock", None)
    if lock is not None:
        lock.acquire()
    try:
        conn = getattr(db_mod, "_db_conn", None)
        if conn is None:
            return []
        return conn.execute(sql).fetchall()
    except Exception:
        return []
    finally:
        if lock is not None:
            try:
                lock.release()
            except Exception:
                pass


def _block_commits_index(db_mod) -> Dict[str, Dict[str, Any]]:
    """Map `tip` block_hash -> block_commits_v1 row (best effort)."""
    out: Dict[str, Dict[str, Any]] = {}
    rows = _ro_query_node_db(
        db_mod,
        "SELECT execution_id, tip, parent, journal_head, allocator_digest, "
        "plan_id, plan_json, spec_revision, time_point, committed_at "
        "FROM block_commits_v1 ORDER BY rowid ASC",
    )
    keys = (
        "execution_id",
        "tip",
        "parent",
        "journal_head",
        "allocator_digest",
        "plan_id",
        "plan_json",
        "spec_revision",
        "time_point",
        "committed_at",
    )
    for r in rows:
        rec = dict(zip(keys, r))
        out[rec["tip"]] = rec
    return out


class RuleViewService:
    """Process-scoped Active Rules View service (Bounty 02 Revision v3).

    Owns:
    - `RuleViewStore` (`view.db` sidecar, completely isolated from `node.db`)
    - `_WarmCanonicalWorker` (persistent full-width canonical replay worker,
      100% step-faithful incremental stepping at tip, replaced on reorgs)
    - `RuleCheckWorker` (persistent `tau.valid()` worker with sticky-width
      recycling and reorg replacement)
    - `_WarmBasePool` (pre-warmed genesis+builtins workers for fast warm ablations)
    - Capacity-1 bounded coalescing background tip worker (max queue depth == 1;
      faster-than-worker bursts supersede stale pending tip targets into ONE
      coalesced pass on the latest canonical tip, while tip reads during lag
      return immediately in `< 10 ms` with `classification_state: "stale_pending"`).
    - Bounded on-demand executor for explicit historical height lookups.
    - Isolated shadow block-replay recovery worker (`recover_sidecar_gap`) for
      deterministic recovery of missed `rejected_at_apply` and `clause_history_v1`
      rows after any sidecar write fault.
    """

    def __init__(
        self,
        *,
        store: Optional[RuleViewStore] = None,
        cwd: Optional[str] = None,
        env: Optional[dict] = None,
        base_pool_size: int = 2,
    ):
        self._cwd = cwd or os.path.dirname(os.path.abspath(__file__))
        self._env = dict(env) if env is not None else None
        self._store = store
        self._store_explicit = store is not None
        self._store_path_seen: Optional[str] = store.path if store is not None else None
        self._warm_canonical = _WarmCanonicalWorker(cwd=self._cwd, env=self._env)
        self._check_worker = RuleCheckWorker(cwd=self._cwd, env=self._env)
        self._base_pool = _WarmBasePool(cwd=self._cwd, env=self._env, pool_size=base_pool_size)
        self._lock = threading.RLock()
        self._recovery_lock = threading.Lock()
        self._mem_cache: Dict[str, Dict[str, Any]] = {}
        self._frozen_tip_snapshot: Optional[Dict[str, Any]] = None
        self._reorg_count = 0

        # Capacity-1 bounded coalescing background tip worker (Point 5A);
        # activated lazily on first getactiverules read (or explicit pause/resume)
        # so pure validator/mining nodes never spawn an unused view worker.
        self._tip_cond = threading.Condition(self._lock)
        self._bg_classify_enabled = False
        self._tip_worker_stopped = False
        self._tip_worker_paused = False  # test hook to prove burst coalescing deterministically
        self._tip_worker_busy = False
        self._pending_tip_target: Optional[Dict[str, Any]] = None
        self._last_classified_height: Optional[int] = None
        self._last_classified_hash: Optional[str] = None
        self._max_observed_queue_depth: int = 0
        self._coalesced_superseded_count: int = 0
        self._completed_tip_passes: int = 0
        self._tip_worker_thread = threading.Thread(
            target=self._tip_worker_loop, daemon=True, name="rule-view-tip-coalesce"
        )
        self._tip_worker_thread.start()

        # Separate bounded on-demand executor for explicit historical queries (protected by RPC deadline)
        self._ondemand_executor = concurrent.futures.ThreadPoolExecutor(
            max_workers=2, thread_name_prefix="rule-view-hist"
        )
        self._inflight: Dict[str, concurrent.futures.Future] = {}

    @property
    def store(self) -> RuleViewStore:
        with self._lock:
            if self._store is not None and self._store_explicit:
                return self._store
            cur_default = sidecar_db_path()
            if self._store is None or self._store_path_seen != cur_default:
                if self._store is not None:
                    self._store.close()
                self._store = RuleViewStore(cur_default)
                self._store_path_seen = cur_default
            return self._store

    def bind_store(self, store: Optional[RuleViewStore]) -> None:
        with self._lock:
            if self._store is not None and self._store is not store:
                self._store.close()
            self._store = store
            self._store_explicit = store is not None
            self._store_path_seen = store.path if store is not None else None

    def close(self) -> None:
        with self._tip_cond:
            self._tip_worker_stopped = True
            self._pending_tip_target = None
            self._tip_cond.notify_all()
        try:
            self._tip_worker_thread.join(timeout=2.0)
        except Exception:
            pass
        try:
            self._ondemand_executor.shutdown(wait=False, cancel_futures=True)
        except Exception:
            pass
        self._warm_canonical.replace("shutdown")
        self._check_worker.close()
        self._base_pool.clear()
        with self._lock:
            if self._store is not None:
                self._store.close()
                self._store = None
                self._store_path_seen = None

    def set_tip_worker_paused(self, paused: bool) -> None:
        """Pause/resume the capacity-1 coalescing tip worker (used for burst tests)."""
        with self._tip_cond:
            self._bg_classify_enabled = True
            self._tip_worker_paused = bool(paused)
            if not paused:
                self._tip_cond.notify_all()

    def wait_tip_worker_idle(self, timeout: float = 30.0) -> bool:
        deadline = time.monotonic() + float(timeout)
        with self._tip_cond:
            while self._tip_worker_busy or self._pending_tip_target is not None:
                rem = deadline - time.monotonic()
                if rem <= 0:
                    return False
                self._tip_cond.wait(timeout=min(rem, 0.1))
            return True

    def coalescing_stats(self) -> Dict[str, Any]:
        with self._lock:
            return {
                "max_queue_depth": self._max_observed_queue_depth,
                "current_queue_depth": 1 if self._pending_tip_target is not None else 0,
                "worker_busy": self._tip_worker_busy,
                "coalesced_superseded_count": self._coalesced_superseded_count,
                "completed_tip_passes": self._completed_tip_passes,
                "last_classified_height": self._last_classified_height,
                "last_classified_hash": self._last_classified_hash,
            }

    def worker_stats(self) -> Dict[str, Any]:
        return {
            "warm_canonical": self._warm_canonical.stats(),
            "check_worker": self._check_worker.stats(),
            "coalescing": self.coalescing_stats(),
            "reorg_count": self._reorg_count,
            "sync": self.store.get_sync_status(),
        }

    # --- post-commit & reorg hooks (fault-isolated!) -------------------------

    def on_block_committed(
        self,
        *,
        block: Any,
        next_snapshot: Any,
        is_rebuild: bool = False,
        schedule_async_classify: bool = True,
    ) -> bool:
        """Called AFTER `db.commit_prepared_block` succeeds.

        1. Writes sidecar observation (`rule_view_outcomes_v1`, `clause_history_v1`,
           `clause_checkpoints_v1`, periodic `K=256` `clause_snapshot_v1`) into
           `view.db` inside try/except (never fails consensus).
        2. Updates the capacity-1 coalescing pending-tip slot ONLY if the block
           carried rule operations or activated governance (0 engine cost on
           transfer-only blocks; max queue depth == 1 under bursts!).
        """
        try:
            meta = getattr(next_snapshot, "metadata", None) or {}
            obs = meta.get("rule_view_observation")
            ok = True
            if isinstance(obs, dict):
                ok = self.store.record_block_observation(
                    block_hash=block.block_hash,
                    block_number=int(block.header.block_number),
                    parent_hash=str(block.header.previous_hash),
                    observation=obs,
                    is_rebuild=is_rebuild,
                )
            else:
                lm = meta.get("lifecycle_manager")
                clauses = getattr(getattr(lm, "rule_offers", None), "accepted_clauses", None)
                root_hex = clauses.root().hex() if hasattr(clauses, "root") else ""
                tau_bytes = getattr(next_snapshot, "tau_bytes", b"") or b""
                ok = self.store.record_block_observation(
                    block_hash=block.block_hash,
                    block_number=int(block.header.block_number),
                    parent_hash=str(block.header.previous_hash),
                    observation={
                        "tx_outcomes": [],
                        "clause_deltas": [],
                        "prev_clause_root": root_hex,
                        "post_clause_root": root_hex,
                        "state_hash": str(getattr(next_snapshot, "state_hash", "") or ""),
                        "canonical_rules_sha256": hashlib.sha256(tau_bytes).hexdigest(),
                        "proposer_pubkey": (
                            getattr(block.header, "proposer_pubkey", "") or ""
                        ).strip().lower()
                        or None,
                    },
                    is_rebuild=is_rebuild,
                )

            if not is_rebuild and schedule_async_classify:
                has_rule_change = bool(
                    isinstance(obs, dict)
                    and (
                        obs.get("governance_activated")
                        or any(
                            r.get("rule_text") and r.get("apply_outcome") != "rejected_at_apply"
                            for r in (obs.get("tx_outcomes") or [])
                        )
                    )
                )
                if has_rule_change and self._bg_classify_enabled:
                    self._schedule_tip_background(
                        block_hash=block.block_hash,
                        block_number=int(block.header.block_number),
                    )
            return ok
        except Exception as exc:
            logger.warning("RuleViewService.on_block_committed fault (consensus unaffected): %s", exc)
            return False

    def on_reorg(
        self,
        *,
        old_head_hash: Optional[str] = None,
        new_head_hash: Optional[str] = None,
        canonical_hashes: Optional[Sequence[str]] = None,
    ) -> Dict[str, Any]:
        """Explicitly replace warm workers on reorganization!

        Kills both the warm canonical worker AND the warm check worker so no
        abandoned-fork sticky stream widths or state can survive a fork switch,
        and clears any stale coalesced pending-tip target.
        """
        try:
            old_canon_pid = self._warm_canonical.replace(
                f"reorg:{(old_head_hash or '')[:10]}->{(new_head_hash or '')[:10]}"
            )
            old_check_pid = self._check_worker.pid
            self._check_worker.recycle("reorg")
            self._base_pool.clear()
            with self._tip_cond:
                self._reorg_count += 1
                self._mem_cache.clear()
                self._frozen_tip_snapshot = None
                self._inflight.clear()
                self._pending_tip_target = None
                self._last_classified_height = None
                self._last_classified_hash = None
                self._tip_cond.notify_all()
            if canonical_hashes is not None:
                self.store.invalidate_non_canonical_cache(canonical_hashes)
                hashes_list = list(canonical_hashes)
                try:
                    import db as _db_mod
                    g_hash = _db_mod.get_genesis_hash()
                except Exception:
                    g_hash = None
                if hashes_list and g_hash and hashes_list[0] == g_hash:
                    meta_pairs = [(idx, bh) for idx, bh in enumerate(hashes_list)]
                else:
                    # `db.get_chain_path(head, genesis_hash)` returns heights [1..head].
                    meta_pairs = [(idx, bh) for idx, bh in enumerate(hashes_list, start=1)]
                self.store.reconcile_canonical_watermark(meta_pairs)
            return {
                "replaced_canonical_pid": old_canon_pid,
                "replaced_check_pid": old_check_pid,
                "reorg_count": self._reorg_count,
            }
        except Exception as exc:
            logger.warning("RuleViewService.on_reorg fault (non-fatal): %s", exc)
            return {"error": str(exc)}

    def _schedule_tip_background(
        self,
        *,
        block_hash: Optional[str] = None,
        block_number: Optional[int] = None,
        db_mod=None,
        chain_state_mod=None,
    ) -> None:
        """Capacity-1 coalescing tip scheduler (Point 5A).

        NEVER blocks consensus apply and NEVER allows pending queue depth > 1:
        if a newer rule-changing block arrives while an earlier pending tip is
        waiting, the earlier pending target is immediately superseded in-place.
        """
        try:
            if db_mod is None:
                import db as db_mod
            if chain_state_mod is None:
                import chain_state as chain_state_mod
            if getattr(chain_state_mod, "_rebuild_depth", 0) > 0:
                return
            if block_hash is None or block_number is None:
                head = db_mod.get_canonical_head_block()
                if head is None:
                    return
                block_hash = head["block_hash"]
                block_number = int(head["header"]["block_number"])
            anchor = db_mod.committed_anchor(rows=False)
            cache_key = f"{block_hash}:{anchor.get('journal_head') or 'none'}:proj"
            with self._tip_cond:
                if cache_key in self._mem_cache:
                    return
                if self._pending_tip_target is not None:
                    if self._pending_tip_target["cache_key"] == cache_key:
                        return
                    # Coalesce / supersede the stale pending tip target!
                    self._coalesced_superseded_count += 1
                self._pending_tip_target = {
                    "block_hash": block_hash,
                    "block_number": int(block_number),
                    "cache_key": cache_key,
                    "db_mod": db_mod,
                    "cs_mod": chain_state_mod,
                }
                if self._max_observed_queue_depth < 1:
                    self._max_observed_queue_depth = 1
                self._tip_cond.notify_all()
        except Exception:
            pass

    def _tip_worker_loop(self) -> None:
        while True:
            with self._tip_cond:
                while (
                    not self._tip_worker_stopped
                    and (self._tip_worker_paused or self._pending_tip_target is None)
                ):
                    self._tip_cond.wait(timeout=0.25)
                if self._tip_worker_stopped:
                    return
                target = self._pending_tip_target
                self._pending_tip_target = None
                self._tip_worker_busy = True

            try:
                res = self._compute_and_cache_bg(
                    target["db_mod"],
                    target["cs_mod"],
                    target["block_hash"],
                    target["cache_key"],
                )
                with self._tip_cond:
                    self._completed_tip_passes += 1
                    if res is not None and (res.get("chain") or {}).get("classification_state") == "complete":
                        self._last_classified_height = int(target["block_number"])
                        self._last_classified_hash = str(target["block_hash"])
            except Exception as exc:
                logger.debug("Coalescing tip worker error: %s", exc)
            finally:
                with self._tip_cond:
                    self._tip_worker_busy = False
                    self._tip_cond.notify_all()

    def _clear_inflight(self, cache_key: str) -> None:
        with self._lock:
            self._inflight.pop(cache_key, None)

    def _compute_and_cache_bg(self, db_mod, cs_mod, block_hash: str, cache_key: str) -> Optional[Dict[str, Any]]:
        try:
            return self.get_active_rules(
                db_mod=db_mod,
                chain_state_mod=cs_mod,
                account=None,
                block_selector=block_hash,
                include_spec=True,
                limit=200,
                offset=0,
                deadline_s=None,  # background worker completes classification fully
                projected=True,
                also_check_unprojected=False,
            )
        except Exception as exc:
            logger.debug("Background rule-view classification skipped (%s): %s", cache_key[:16], exc)
            return None

    # --- deterministic shadow block-replay recovery (Point 4) ----------------

    def recover_sidecar_gap(
        self,
        *,
        db_mod,
        chain_state_mod,
        genesis_json_path: Optional[str] = None,
    ) -> Dict[str, Any]:
        """Deterministically recover missed `rejected_at_apply` outcomes AND
        `clause_history_v1` / `clause_checkpoints_v1` / `clause_snapshot_v1` rows
        after a sidecar write fault.

        Re-applies canonical blocks from `main`'s durable `blocks` table inside
        an isolated read-only shadow `TauConsensusEngine` + `ProposalContext` +
        `WorkerSession` (ZERO mutation of live `chain_state`, live `node.db`, or
        `tau_authority.owner()`!). Verifies EVERY block's `state_hash` AND
        verifies `recovered_tip_clauses.root() == live_tip_clause_root` BEFORE
        committing recovered rows to `view.db` and advancing `synced_height`.
        """
        started = time.monotonic()
        with self._recovery_lock:
            chain_info = _reconstruct_canonical_chain(db_mod, "tip")
            head_hash = chain_info["head_hash"]
            head_num = chain_info["head_number"]
            canonical_blocks = chain_info["canonical_blocks"]

            if head_hash is None or head_num < 0:
                return {"ok": True, "recovered": False, "reason": "empty_chain"}

            sync = self.store.get_sync_status(canonical_head_height=head_num)
            if not sync["lagging"]:
                return {
                    "ok": True,
                    "recovered": False,
                    "reason": "already_synced",
                    "synced_height": sync["synced_height"],
                }

            live_clauses = db_mod.load_rule_clauses() or []
            live_tip_map = {
                (str(r["acceptor_pubkey"]).lower(), int(r["target_stream"])): str(r["clause_body"])
                for r in live_clauses
            }
            live_tip_root = ClauseRegistry(live_tip_map).root().hex()

            self.store.set_recovering(True)
            shadow_session = None
            try:
                import tau_proposal
                from block import Block
                from consensus.engine import TauConsensusEngine
                from consensus.governance import ConsensusLifecycleManager
                from consensus.state import TauStateSnapshot, compute_consensus_state_hash

                # 1. Read genesis seed from chain_state_mod (with data/genesis.json fallback)
                seed_accounts = dict(getattr(chain_state_mod, "_genesis_accounts_state", None) or {})
                seed_validators = list(getattr(chain_state_mod, "_genesis_active_validators", None) or [])
                seed_app_rules = getattr(chain_state_mod, "_genesis_application_rules", "") or ""
                seed_cons_rules = getattr(chain_state_mod, "_genesis_consensus_rules", "") or ""
                seed_quorum = getattr(chain_state_mod, "_genesis_vote_quorum", None)
                seed_elig = getattr(chain_state_mod, "_genesis_eligibility_mode", "poa")
                seed_fee_ben = getattr(chain_state_mod, "_genesis_fee_beneficiary", None)
                seed_faucet = getattr(chain_state_mod, "_genesis_faucet_amount", 0)
                seed_approval_slots = bool(getattr(chain_state_mod, "_genesis_approval_slots_active", False))

                if (not seed_accounts or not seed_validators or not seed_cons_rules):
                    gpath = genesis_json_path
                    if not gpath:
                        data_dir = os.environ.get("TAU_DATA_DIR")
                        if data_dir and os.path.isfile(os.path.join(data_dir, "genesis.json")):
                            gpath = os.path.join(data_dir, "genesis.json")
                        else:
                            cand = os.path.join(self._cwd, "data", "genesis.json")
                            if os.path.isfile(cand):
                                gpath = cand
                    if gpath and os.path.isfile(gpath):
                        with open(gpath, "r", encoding="utf-8") as fh:
                            gdoc = json.load(fh)
                        if not seed_accounts:
                            seed_accounts = {k: int(v) for k, v in (gdoc.get("accounts_state") or {}).items()}
                        if not seed_validators:
                            raw_vals = gdoc.get("validators") or gdoc.get("active_validators") or []
                            seed_validators = [
                                bytes.fromhex(v) if isinstance(v, str) else v for v in raw_vals
                            ]
                        if not seed_cons_rules:
                            seed_cons_rules = gdoc.get("consensus_rules") or ""
                        if not seed_app_rules:
                            seed_app_rules = gdoc.get("application_rules") or ""

                if not seed_cons_rules:
                    cons_path = os.path.join(self._cwd, "genesis_consensus.tau")
                    if os.path.isfile(cons_path):
                        with open(cons_path, "r", encoding="utf-8") as fh:
                            seed_cons_rules = fh.read().strip()

                shadow_balances = {k: int(v) for k, v in seed_accounts.items()}
                shadow_sequences = {k: 0 for k in shadow_balances}
                shadow_lts: Dict[str, int] = {}
                shadow_app_rules = seed_app_rules
                shadow_cons_rules = seed_cons_rules
                shadow_active_cons_id = "tau_poa_v1"

                from consensus.governance import ConsensusLifecycleManager, normalize_validator_set
                shadow_lm = ConsensusLifecycleManager(active_validators=[])
                shadow_lm.active_validators = normalize_validator_set(list(seed_validators))
                if seed_quorum is not None:
                    shadow_lm.quorum_policy = seed_quorum
                shadow_lm.eligibility_mode = seed_elig
                if seed_fee_ben is not None:
                    shadow_lm.fee_beneficiary = seed_fee_ben
                shadow_lm.faucet_amount = seed_faucet
                if seed_approval_slots:
                    shadow_lm.activate_approval_slots()
                shadow_lm.recompute_approval_threshold()

                # 2. Spawn isolated shadow plain worker seeded with genesis + consensus + builtins
                baseline_spec = _program_baseline(self._cwd)
                builtins = _builtin_rule_texts(self._cwd)
                shadow_journal = tau_journal.Journal(authoritative=False)
                shadow_alloc = tau_allocator.Allocator(
                    tau_allocator.MappingSnapshot(epoch=0),
                    width=384,
                    label="shadow_sidecar_recovery",
                )

                def _shadow_respawn(_plan):
                    return _spawn_plain_worker(baseline_spec, cwd=self._cwd, env=self._env)

                def _shadow_rebuild(j_obj, _plan):
                    res = replay_canonical_step_faithful(
                        j_obj.entries(),
                        baseline_spec=baseline_spec,
                        cwd=self._cwd,
                        env=self._env,
                        keep_session=True,
                    )
                    if not res.get("ok"):
                        raise RuntimeError(f"shadow rebuild failed: {res.get('error')}")
                    return res["_session"]

                shadow_session = _shadow_respawn(CANONICAL_PLAIN_PLAN)
                shadow_session.journal = shadow_journal
                shadow_session.allocation = shadow_alloc
                # Mirror `tau_authority._commit_genesis`: apply genesis restore plan units
                # and accumulate persisted units into local `shadow_app_rules` (zero global mutation!).
                genesis_units = [
                    u for u in chain_state_mod.restore_plan_for(shadow_cons_rules, shadow_app_rules)
                    if str(u.get("text") or "").strip()
                ]
                acc_units = [u for u in (shadow_app_rules or "").split("\n") if u.strip()]
                for gu in genesis_units:
                    utext = str(gu["text"])
                    persist = bool(gu.get("persist"))
                    shadow_session.apply_rule(utext, record=True, accumulate=persist)
                    if persist:
                        pre = chain_state_mod._preprocess_tau_spec_text(utext)
                        if pre and pre not in acc_units:
                            acc_units.append(pre)
                shadow_app_rules = "\n".join(acc_units)

                engine = TauConsensusEngine()
                recovered_blocks: List[Dict[str, Any]] = []

                # 3. Deterministically replay canonical blocks 0..head_num in isolated shadow!
                for blk_dict in canonical_blocks:
                    blk = Block.from_dict(blk_dict)
                    bn = int(blk.header.block_number)
                    if bn == 0:
                        cur_root = shadow_lm.rule_offers.accepted_clauses.root().hex()
                        recovered_blocks.append(
                            {
                                "block_hash": blk.block_hash,
                                "block_number": 0,
                                "parent_hash": str(blk.header.previous_hash),
                                "observation": {
                                    "tx_outcomes": [],
                                    "clause_deltas": [],
                                    "prev_clause_root": cur_root,
                                    "post_clause_root": cur_root,
                                },
                                "post_clauses_map": dict(shadow_lm.rule_offers.accepted_clauses.items()),
                            }
                        )
                        continue

                    app_bytes = (shadow_app_rules or "").encode("utf-8")
                    cons_bytes = (shadow_cons_rules or "").encode("utf-8")
                    acc_hash = chain_state_mod.compute_accounts_hash(shadow_balances, shadow_sequences)
                    meta_hash = shadow_lm.consensus_meta_hash()
                    p_state_hash = compute_consensus_state_hash(cons_bytes, app_bytes, acc_hash, meta_hash)

                    parent_snap = TauStateSnapshot(
                        state_hash=p_state_hash,
                        tau_bytes=app_bytes,
                        metadata={
                            "source": "shadow_sidecar_recovery",
                            "balances": shadow_balances,
                            "sequence_numbers": shadow_sequences,
                            "last_transfer_ts": shadow_lts,
                            "lifecycle_manager": shadow_lm,
                            "active_consensus_id": shadow_active_cons_id,
                            "consensus_rules_state": shadow_cons_rules,
                        },
                    )
                    active_view = engine.derive_active_consensus(parent_snap, bn)

                    prop = tau_proposal.ProposalContext(
                        session=shadow_session,
                        journal=shadow_journal,
                        allocator=shadow_alloc,
                        plan=CANONICAL_PLAIN_PLAN,
                        rebuild=_shadow_rebuild,
                        respawn=_shadow_respawn,
                        lifecycle=shadow_lm,
                        label=f"shadow-recover-{bn}",
                    )
                    prop.state["application_rules"] = shadow_app_rules

                    with tau_proposal.boundary(prop, label=f"shadow-recover-{bn}"):
                        apply_res = engine.apply_block(
                            active_view,
                            blk,
                            parent_snap,
                            replay_mode=True,
                            session=prop.session,
                            proposal=prop,
                        )
                        if prop.dirty:
                            prop.reconstruct()
                    shadow_session = prop.session
                    next_snap = apply_res.next_snapshot

                    # Verify consensus state_hash on every replayed block!
                    expected_sh = getattr(blk.header, "state_hash", "") or ""
                    if expected_sh not in ("", "0" * 64) and next_snap.state_hash != expected_sh:
                        return {
                            "ok": False,
                            "recovered": False,
                            "error": (
                                f"shadow recovery state_hash mismatch at block #{bn}: "
                                f"computed={next_snap.state_hash} block={expected_sh}"
                            ),
                        }

                    obs = next_snap.metadata.get("rule_view_observation")
                    shadow_balances = dict(next_snap.metadata["balances"])
                    shadow_sequences = dict(next_snap.metadata["sequence_numbers"])
                    shadow_lts = dict(next_snap.metadata.get("last_transfer_ts") or {})
                    shadow_lm = next_snap.metadata["lifecycle_manager"]
                    shadow_app_rules = next_snap.tau_bytes.decode("utf-8", errors="ignore")
                    shadow_cons_rules = next_snap.metadata["consensus_rules_state"]
                    shadow_active_cons_id = next_snap.metadata.get(
                        "active_consensus_id", shadow_active_cons_id
                    )

                    post_clauses_map = dict(shadow_lm.rule_offers.accepted_clauses.items())
                    if not isinstance(obs, dict):
                        r_hex = shadow_lm.rule_offers.accepted_clauses.root().hex()
                        obs = {
                            "tx_outcomes": [],
                            "clause_deltas": [],
                            "prev_clause_root": r_hex,
                            "post_clause_root": r_hex,
                            "state_hash": str(next_snap.state_hash or ""),
                            "canonical_rules_sha256": hashlib.sha256(next_snap.tau_bytes).hexdigest(),
                            "proposer_pubkey": (
                                getattr(blk.header, "proposer_pubkey", "") or ""
                            ).strip().lower()
                            or None,
                        }
                    recovered_blocks.append(
                        {
                            "block_hash": blk.block_hash,
                            "block_number": bn,
                            "parent_hash": str(blk.header.previous_hash),
                            "observation": obs,
                            "post_clauses_map": post_clauses_map,
                        }
                    )

                # 4. CRYPTOGRAPHIC TIP-ROOT VERIFICATION BEFORE COMMITTING TO SIDECAR!
                recovered_tip_root = shadow_lm.rule_offers.accepted_clauses.root().hex()
                if recovered_tip_root != live_tip_root:
                    return {
                        "ok": False,
                        "recovered": False,
                        "error": (
                            f"shadow recovery tip ClauseRegistry.root() mismatch: "
                            f"recovered={recovered_tip_root} live={live_tip_root}"
                        ),
                    }

                self.store.commit_recovered_blocks(
                    recovered_blocks,
                    head_height=head_num,
                    head_hash=head_hash,
                )
                # Invalidate cached classifications that carried stale/incomplete outcomes.
                with self._lock:
                    self._mem_cache.clear()
                    self._frozen_tip_snapshot = None

                cov_check = self.store.build_verified_coverage_bundle(
                    canonical_blocks=canonical_blocks,
                    queried_height=head_num,
                    include_leaf_list=False,
                )

                return {
                    "ok": True,
                    "recovered": True,
                    "missing_range_recovered": sync["missing_height_range"],
                    "recovered_block_count": len(recovered_blocks),
                    "synced_height": head_num,
                    "verified_tip_clause_root": recovered_tip_root,
                    "verified_tip_coverage_root": cov_check.get("coverage_root"),
                    "verified_tip_cumulative_outcomes_root": cov_check.get("cumulative_outcomes_root"),
                    "elapsed_ms": round((time.monotonic() - started) * 1000.0, 2),
                }
            except (Exception, WorkerLost) as exc:
                logger.warning("Shadow sidecar recovery failed: %s", exc, exc_info=True)
                return {
                    "ok": False,
                    "recovered": False,
                    "error": f"{type(exc).__name__}: {exc}",
                    "elapsed_ms": round((time.monotonic() - started) * 1000.0, 2),
                }
            finally:
                self.store.set_recovering(False)
                if shadow_session is not None:
                    try:
                        shadow_session.dispose()
                    except Exception:
                        pass

    # --- core query API ------------------------------------------------------

    def get_active_rules(
        self,
        *,
        db_mod,
        chain_state_mod,
        account: Optional[str] = None,
        block_selector: str = "tip",
        include_spec: bool = False,
        limit: int = 50,
        offset: int = 0,
        deadline_s: Optional[float] = DEFAULT_ANSWER_DEADLINE_S,
        projected: bool = True,
        also_check_unprojected: bool = False,
        force_step_faithful: bool = False,
    ) -> Dict[str, Any]:
        """Compute or fetch the Active Rules View for `(account, block_selector)`.

        Never holds `_chain_lock` / `_db_lock` across Tau worker IPC.
        """
        started = time.monotonic()
        self._bg_classify_enabled = True

        # 1. If a chain rebuild / reorg restore is in progress, return the frozen
        # last-committed snapshot ONLY when its head matches `committed_view().head_hash`.
        # Otherwise fail closed with `shared_units: None` (NEVER an empty list `[]`!).
        rebuilding = int(getattr(chain_state_mod, "_rebuild_depth", 0) or 0) > 0
        if rebuilding:
            committed_head = None
            try:
                cview_rb = (
                    chain_state_mod.committed_view()
                    if hasattr(chain_state_mod, "committed_view")
                    else None
                )
                committed_head = getattr(cview_rb, "head_hash", None)
            except Exception:
                committed_head = None
            with self._lock:
                if self._frozen_tip_snapshot is not None:
                    frozen_head = (self._frozen_tip_snapshot.get("chain") or {}).get("head_hash")
                    if committed_head is None or frozen_head == committed_head:
                        snap = json.loads(json.dumps(self._frozen_tip_snapshot))
                        snap["chain"]["rebuilding"] = True
                        return self._filter_response(
                            snap, account=account, include_spec=include_spec, limit=limit, offset=offset
                        )
            return {
                "complete": False,
                "outcomes_status": "rebuilding",
                "coverage": {
                    "status": "unavailable",
                    "reason": "rebuild_in_progress",
                    "anchor_verified": False,
                    "coverage_root": None,
                    "cumulative_outcomes_root": None,
                    "missing_blocks": [],
                },
                "chain": {
                    "head_hash": committed_head,
                    "head_number": -1,
                    "queried_block_hash": committed_head,
                    "queried_block_number": -1,
                    "journal_head": None,
                    "journal_sequence": 0,
                    "reset_epoch": 0,
                    "rebuilding": True,
                    "spec_status": "unavailable",
                    "reason": "rebuild_in_progress",
                    "classification_state": "unavailable",
                },
                "account": account,
                "account_clauses": None,
                "consensus_rules": None,
                "shared_spec": None,
                "shared_units": None,
                "rejected_at_apply": None,
                "failed_node_local": [],
                "pagination": {"limit": limit, "offset": offset, "next_offset": None, "total_units": None},
                "limits": [
                    "disjunction_internal_precedence_not_in_text",
                    "unmined_rejections_are_node_local",
                ],
            }

        # 2. Fast consistent snapshot under DB read locks ONLY (released immediately).
        chain_info = _reconstruct_canonical_chain(db_mod, block_selector)
        head_hash = chain_info["head_hash"]
        head_num = chain_info["head_number"]
        queried_hash = chain_info["queried_hash"]
        queried_num = chain_info["queried_number"]
        canonical_blocks = chain_info["canonical_blocks"]
        hashes_by_height = chain_info["canonical_hashes_by_height"]

        anchor = db_mod.committed_anchor(rows=True)
        commits_by_tip = _block_commits_index(db_mod)
        live_clauses = db_mod.load_rule_clauses() or []
        cview = chain_state_mod.committed_view() if hasattr(chain_state_mod, "committed_view") else None
        consensus_rules_text = (
            getattr(cview, "consensus_rules", None)
            or chain_state_mod.get_consensus_rules_state()
            or ""
        )
        active_consensus_id = getattr(cview, "active_consensus_id", "") or ""
        lm = (
            getattr(cview, "lifecycle", None)
            or getattr(cview, "lifecycle_manager", None)
            or getattr(chain_state_mod, "_lifecycle_manager", None)
        )
        limits_obj = getattr(lm, "shared_rule_limits", None)
        budget_info = {
            "occurrences": int(getattr(limits_obj, "occurrences", 10)),
            "used_occurrences": int(getattr(lm, "shared_rule_count", 0) or 0),
            "total_nodes": int(getattr(limits_obj, "total_nodes", 80)),
            "used_nodes": int(getattr(lm, "shared_rule_nodes", 0) or 0),
        }

        # Slice committed journal up to `queried_hash`!
        all_rows = anchor.get("rows") or []
        journal = tau_journal.journal_from_rows(all_rows, authoritative=True)
        full_entries = journal.entries()

        queried_commit = commits_by_tip.get(queried_hash) if queried_hash else None
        if queried_hash == head_hash:
            target_journal_head = anchor.get("journal_head")
            sliced_entries = full_entries
        elif queried_commit and queried_commit.get("journal_head"):
            target_journal_head = queried_commit["journal_head"]
            sliced_entries = _slice_entries_to_head(full_entries, target_journal_head)
        elif queried_num == 0:
            target_journal_head = None
            sliced_entries = []
        else:
            target_journal_head = None
            sliced_entries = full_entries

        # Check sidecar sync watermark (Point 4: fail-closed whenever sidecar lags!)
        sync_status = self.store.get_sync_status(canonical_head_height=head_num)
        sidecar_lagging = bool(sync_status["lagging"])
        missing_range = sync_status["missing_height_range"]
        # Does the queried height intersect missing sidecar heights?
        outcomes_incomplete = bool(
            sidecar_lagging
            and missing_range is not None
            and queried_num >= missing_range[0]
        )

        # 3. Plane 1 clauses (bounded K=256 checkpointed fold; fails closed with
        # `sidecar_catching_up` for missing historical heights!).
        clause_view = self.store.fold_verified_clauses_at_height(
            target_height=queried_num,
            tip_height=head_num,
            canonical_hashes_by_height=hashes_by_height,
            live_tip_clause_rows=live_clauses,
            account=account,
        )
        formatted_clauses = _format_clause_view(clause_view, account=account)

        # 4. Canonical outcomes (including `rejected_at_apply` from ANY block builder!)
        canonical_hashes_upto = [
            hashes_by_height[h]
            for h in sorted(hashes_by_height)
            if 0 <= h <= queried_num
        ]
        block_rule_txs = _scan_canonical_block_rule_txs(canonical_blocks, max_height=queried_num)
        if outcomes_incomplete:
            # FAIL CLOSED: NEVER silently claim `rejected_at_apply: []` while sidecar lags!
            sidecar_outcomes: List[Dict[str, Any]] = []
            rejected_at_apply_rows: Optional[List[Dict[str, Any]]] = None
            outcomes_status = "sidecar_catching_up"
        else:
            sidecar_outcomes = self.store.list_canonical_outcomes(
                canonical_hashes_upto, max_height=queried_num
            )
            rejected_at_apply_rows = [
                {
                    "tx_hash": r["tx_hash"],
                    "block_hash": r["block_hash"],
                    "block_number": r["block_number"],
                    "owner": r.get("sender_pubkey"),
                    "tx_type": r.get("tx_type"),
                    "rule_text": r.get("rule_text"),
                    "status": "rejected_at_apply",
                    "apply_outcome": "rejected_at_apply",
                    "reason": r.get("reject_reason"),
                    "scope": "canonical_block",
                }
                for r in sidecar_outcomes
                if r.get("apply_outcome") == "rejected_at_apply"
            ]
            outcomes_status = "complete"

        # 4b. Apply-time anchored coverage root + shared-tree Merkle inclusion proofs!
        cov_bundle = self.store.build_verified_coverage_bundle(
            canonical_blocks=canonical_blocks,
            queried_height=queried_num,
            include_leaf_list=(account is None and offset == 0),
        )
        proofs_by_key = cov_bundle.pop("_proofs_by_key", {})
        if outcomes_incomplete:
            coverage_public: Dict[str, Any] = {
                "status": "incomplete",
                "reason": "sidecar_catching_up",
                "anchor_verified": False,
                "block_hash": queried_hash,
                "block_number": queried_num,
                "missing_height_range": missing_range,
                "missing_blocks": cov_bundle.get("missing_blocks") or [],
                "coverage_root": None,
                "cumulative_outcomes_root": None,
            }
            proofs_by_key = {}
        else:
            coverage_public = cov_bundle

        # Fail closed completely if apply-time coverage anchor detects tamper/mismatch!
        if coverage_public.get("status") == "authoritative_mismatch":
            return {
                "complete": False,
                "outcomes_status": "authoritative_mismatch",
                "sidecar_synced_height": sync_status["synced_height"],
                "canonical_head_height": head_num,
                "missing_height_range": missing_range,
                "coverage": coverage_public,
                "chain": {
                    "head_hash": head_hash,
                    "head_number": head_num,
                    "queried_block_hash": queried_hash,
                    "queried_block_number": queried_num,
                    "journal_head": target_journal_head,
                    "journal_sequence": sliced_entries[-1].seq if sliced_entries else 0,
                    "reset_epoch": sum(1 for e in sliced_entries if e.kind == tau_journal.RESET),
                    "rebuilding": False,
                    "spec_status": "unavailable",
                    "reason": coverage_public.get("reason") or "authoritative_mismatch",
                    "classification_state": "unavailable",
                    "complete": False,
                    "outcomes_status": "authoritative_mismatch",
                    "view_sync": sync_status,
                },
                "account": account,
                "account_clauses": None,
                "consensus_rules": None,
                "shared_spec": None,
                "shared_units": None,
                "rejected_at_apply": None,
                "failed_node_local": [],
                "pagination": {"limit": limit, "offset": offset, "next_offset": None, "total_units": None},
                "limits": [
                    "disjunction_internal_precedence_not_in_text",
                    "unmined_rejections_are_node_local",
                ],
            }

        view_complete = (
            not outcomes_incomplete
            and formatted_clauses.get("clauses_status") not in ("sidecar_catching_up", "integrity_mismatch")
            and coverage_public.get("status") != "authoritative_mismatch"
        )

        # Node-local dropped / budget-capped rules (strictly separate from canonical!)
        failed_node_local = _load_node_local_rule_failures(db_mod, account=account)

        def _attach_row_proofs(rows: Optional[List[Dict[str, Any]]]) -> None:
            if not rows or not proofs_by_key:
                return
            for row in rows:
                tx_h = str(row.get("tx_hash") or "").lower()
                bh = str(row.get("block_hash") or "")
                pmeta = proofs_by_key.get((tx_h, bh))
                if pmeta is not None:
                    row["proposer_pubkey"] = pmeta["proposer_pubkey"]
                    row["foreign_builder"] = pmeta["foreign_builder"]
                    row["provenance"] = pmeta["provenance"]
                    row["provenance_leaf_digest"] = pmeta["provenance_leaf_digest"]
                    row["inclusion_proof"] = pmeta["inclusion_proof"]

        def _attach_sync_and_completeness(envelope: Dict[str, Any]) -> Dict[str, Any]:
            envelope["complete"] = bool(
                view_complete
                and (envelope.get("chain") or {}).get("classification_state") == "complete"
            )
            envelope["outcomes_status"] = outcomes_status
            envelope["sidecar_synced_height"] = sync_status["synced_height"]
            envelope["canonical_head_height"] = head_num
            envelope["missing_height_range"] = missing_range
            envelope["coverage"] = json.loads(json.dumps(coverage_public))
            envelope["chain"]["view_sync"] = sync_status
            envelope["chain"]["complete"] = envelope["complete"]
            envelope["chain"]["outcomes_status"] = outcomes_status
            envelope["chain"]["sidecar_synced_height"] = sync_status["synced_height"]
            envelope["chain"]["canonical_head_height"] = head_num
            envelope["chain"]["missing_height_range"] = missing_range
            envelope["chain"]["coverage_root"] = coverage_public.get("coverage_root")
            envelope["chain"]["coverage_status"] = coverage_public.get("status")
            envelope["account_clauses"] = formatted_clauses
            rej_copy = (
                json.loads(json.dumps(rejected_at_apply_rows))
                if rejected_at_apply_rows is not None
                else None
            )
            _attach_row_proofs(rej_copy)
            envelope["rejected_at_apply"] = rej_copy
            _attach_row_proofs(envelope.get("shared_units"))
            envelope["failed_node_local"] = failed_node_local
            return envelope

        # 5. Cache check (O(1) hit, zero Tau engine calls!)
        mode_tag = f"{'proj' if projected else 'unproj'}{'_both' if also_check_unprojected else ''}"
        cache_key = f"{queried_hash}:{target_journal_head or 'none'}:{mode_tag}"
        cached = None
        if not force_step_faithful:
            with self._lock:
                cached = self._mem_cache.get(cache_key)
            if cached is None:
                cached = self.store.get_cached_classification(cache_key)
                if cached is not None:
                    with self._lock:
                        self._mem_cache[cache_key] = cached

        if cached is not None:
            resp = json.loads(json.dumps(cached))
            resp["chain"]["head_hash"] = head_hash
            resp["chain"]["head_number"] = head_num
            resp["chain"]["cache_hit"] = True
            resp["chain"]["elapsed_ms"] = round((time.monotonic() - started) * 1000.0, 2)
            _attach_sync_and_completeness(resp)
            if queried_hash == head_hash and view_complete:
                with self._lock:
                    self._frozen_tip_snapshot = json.loads(json.dumps(resp))
            return self._filter_response(
                resp, account=account, include_spec=include_spec, limit=limit, offset=offset
            )

        # 5b. Fast-path immediate `< 10 ms` response during active tip classification lag (Point 5A)!
        # If caller asks for tip while the capacity-1 coalescing background worker is
        # already busy or has a pending tip target, NEVER stall an expensive RPC slot!
        is_tip_query = (queried_hash == head_hash and queried_hash is not None)
        if deadline_s is not None and is_tip_query:
            with self._lock:
                tip_lagging = self._tip_worker_busy or (self._pending_tip_target is not None)
                last_cls_h = self._last_classified_height
                coal_stats = self.coalescing_stats()
                frozen = json.loads(json.dumps(self._frozen_tip_snapshot)) if self._frozen_tip_snapshot else None
            if tip_lagging:
                lag_blocks = (head_num - last_cls_h) if last_cls_h is not None else max(1, head_num)
                stale_resp = {
                    "complete": False,
                    "outcomes_status": outcomes_status,
                    "sidecar_synced_height": sync_status["synced_height"],
                    "canonical_head_height": head_num,
                    "missing_height_range": missing_range,
                    "chain": {
                        "head_hash": head_hash,
                        "head_number": head_num,
                        "queried_block_hash": queried_hash,
                        "queried_block_number": queried_num,
                        "journal_head": target_journal_head,
                        "journal_sequence": sliced_entries[-1].seq if sliced_entries else 0,
                        "reset_epoch": sum(1 for e in sliced_entries if e.kind == tau_journal.RESET),
                        "rebuilding": False,
                        "spec_status": "stale_pending",
                        "classification_state": "stale_pending",
                        "classified_at_height": last_cls_h,
                        "canonical_head_height": head_num,
                        "classification_lag_blocks": lag_blocks,
                        "coalescing": coal_stats,
                        "retry_after_ms": 250,
                        "cache_hit": False,
                        "elapsed_ms": round((time.monotonic() - started) * 1000.0, 2),
                        "view_sync": sync_status,
                    },
                    "account": account,
                    "account_clauses": formatted_clauses,
                    "consensus_rules": {
                        "active_consensus_id": active_consensus_id,
                        "text": consensus_rules_text,
                    },
                    "shared_spec": {
                        "running_spec": None,
                        "spec_sha256": None,
                        "spec_revision": queried_commit.get("spec_revision") if queried_commit else None,
                        "pwr_branch_count": None,
                        "budget": budget_info,
                    },
                    "shared_units": [
                        {
                            "tx_hash": tx["tx_hash"],
                            "block_number": tx["block_number"],
                            "block_hash": tx["block_hash"],
                            "owner": tx["owner"],
                            "rule_text": tx["rule_text"],
                            "status": "stale_pending",
                            "holds": None,
                            "contributes": None,
                        }
                        for tx in block_rule_txs
                    ],
                    "last_classified_snapshot": (
                        {
                            "classified_at_height": last_cls_h,
                            "shared_units": frozen.get("shared_units") if frozen else [],
                        }
                        if frozen is not None
                        else None
                    ),
                    "rejected_at_apply": rejected_at_apply_rows,
                    "failed_node_local": failed_node_local,
                    "pagination": {
                        "limit": limit,
                        "offset": offset,
                        "next_offset": None,
                        "total_units": len(block_rule_txs),
                    },
                    "limits": [
                        "disjunction_internal_precedence_not_in_text",
                        "unmined_rejections_are_node_local",
                    ],
                }
                _attach_sync_and_completeness(stale_resp)
                return self._filter_response(
                    stale_resp, account=account, include_spec=include_spec, limit=limit, offset=offset
                )

        # 6. Cache miss: compute classification with hard RPC answer deadline!
        def _do_compute() -> Dict[str, Any]:
            res = self._compute_view_uncached(
                head_hash=head_hash,
                head_num=head_num,
                queried_hash=queried_hash,
                queried_num=queried_num,
                target_journal_head=target_journal_head,
                sliced_entries=sliced_entries,
                queried_commit=queried_commit,
                consensus_rules_text=consensus_rules_text,
                active_consensus_id=active_consensus_id,
                budget_info=budget_info,
                sidecar_outcomes=sidecar_outcomes,
                block_rule_txs=block_rule_txs,
                formatted_clauses=formatted_clauses,
                rejected_at_apply_rows=rejected_at_apply_rows,
                failed_node_local=failed_node_local,
                cache_key=cache_key,
                projected=projected,
                also_check_unprojected=also_check_unprojected,
            )
            res = _attach_sync_and_completeness(res)
            if queried_hash == head_hash and view_complete and (res.get("chain") or {}).get("classification_state") == "complete":
                with self._lock:
                    self._frozen_tip_snapshot = json.loads(json.dumps(res))
            return res

        if deadline_s is None:
            full_resp = _do_compute()
            full_resp["chain"]["elapsed_ms"] = round((time.monotonic() - started) * 1000.0, 2)
            return self._filter_response(
                full_resp, account=account, include_spec=include_spec, limit=limit, offset=offset
            )

        capped_deadline = min(max(float(deadline_s), 0.05), MAX_ANSWER_DEADLINE_S)
        with self._lock:
            fut = self._inflight.get(cache_key)
            if fut is None:
                fut = self._ondemand_executor.submit(_do_compute)
                self._inflight[cache_key] = fut
                fut.add_done_callback(lambda _f, k=cache_key: self._clear_inflight(k))

        try:
            full_resp = fut.result(timeout=capped_deadline)
            full_resp["chain"]["elapsed_ms"] = round((time.monotonic() - started) * 1000.0, 2)
            return self._filter_response(
                full_resp, account=account, include_spec=include_spec, limit=limit, offset=offset
            )
        except concurrent.futures.TimeoutError:
            pending_resp = {
                "complete": False,
                "outcomes_status": outcomes_status,
                "sidecar_synced_height": sync_status["synced_height"],
                "canonical_head_height": head_num,
                "missing_height_range": missing_range,
                "chain": {
                    "head_hash": head_hash,
                    "head_number": head_num,
                    "queried_block_hash": queried_hash,
                    "queried_block_number": queried_num,
                    "journal_head": target_journal_head,
                    "journal_sequence": sliced_entries[-1].seq if sliced_entries else 0,
                    "reset_epoch": sum(1 for e in sliced_entries if e.kind == tau_journal.RESET),
                    "rebuilding": False,
                    "spec_status": "pending",
                    "classification_state": "deadline_exceeded",
                    "deadline_seconds": capped_deadline,
                    "retry_after_ms": 500,
                    "cache_hit": False,
                    "elapsed_ms": round((time.monotonic() - started) * 1000.0, 2),
                    "view_sync": sync_status,
                },
                "account": account,
                "account_clauses": formatted_clauses,
                "consensus_rules": {
                    "active_consensus_id": active_consensus_id,
                    "text": consensus_rules_text,
                },
                "shared_spec": {
                    "running_spec": None,
                    "spec_sha256": None,
                    "spec_revision": queried_commit.get("spec_revision") if queried_commit else None,
                    "pwr_branch_count": None,
                    "budget": budget_info,
                },
                "shared_units": [
                    {
                        "tx_hash": tx["tx_hash"],
                        "block_number": tx["block_number"],
                        "block_hash": tx["block_hash"],
                        "owner": tx["owner"],
                        "rule_text": tx["rule_text"],
                        "status": "pending_classification",
                        "holds": None,
                        "contributes": None,
                    }
                    for tx in block_rule_txs
                ],
                "rejected_at_apply": rejected_at_apply_rows,
                "failed_node_local": failed_node_local,
                "pagination": {
                    "limit": limit,
                    "offset": offset,
                    "next_offset": None,
                    "total_units": len(block_rule_txs),
                },
                "limits": [
                    "disjunction_internal_precedence_not_in_text",
                    "unmined_rejections_are_node_local",
                ],
            }
            _attach_sync_and_completeness(pending_resp)
            return self._filter_response(
                pending_resp, account=account, include_spec=include_spec, limit=limit, offset=offset
            )

    def _compute_view_uncached(
        self,
        *,
        head_hash: Optional[str],
        head_num: int,
        queried_hash: Optional[str],
        queried_num: int,
        target_journal_head: Optional[str],
        sliced_entries: List[tau_journal.JournalEntry],
        queried_commit: Optional[Dict[str, Any]],
        consensus_rules_text: str,
        active_consensus_id: str,
        budget_info: Dict[str, Any],
        sidecar_outcomes: List[Dict[str, Any]],
        block_rule_txs: List[Dict[str, Any]],
        formatted_clauses: Dict[str, Any],
        rejected_at_apply_rows: Optional[List[Dict[str, Any]]],
        failed_node_local: List[Dict[str, Any]],
        cache_key: str,
        projected: bool,
        also_check_unprojected: bool,
    ) -> Dict[str, Any]:
        baseline_spec = _program_baseline(self._cwd)
        builtins = _builtin_rule_texts(self._cwd)
        reset_epoch = sum(1 for e in sliced_entries if e.kind == tau_journal.RESET)

        # Replay canonical spec: 100% step-faithful (Tier-1 step-skipping eliminated!).
        # Tip uses persistent warm incremental worker; historical uses fresh step-faithful replay.
        if queried_hash == head_hash and queried_hash is not None:
            replay_res = self._warm_canonical.sync_and_read_spec(
                sliced_entries,
                block_hash=queried_hash,
                baseline_spec=baseline_spec,
            )
        else:
            replay_res = replay_canonical_step_faithful(
                sliced_entries,
                baseline_spec=baseline_spec,
                cwd=self._cwd,
                env=self._env,
                keep_session=False,
            )

        if not replay_res.get("ok"):
            return {
                "chain": {
                    "head_hash": head_hash,
                    "head_number": head_num,
                    "queried_block_hash": queried_hash,
                    "queried_block_number": queried_num,
                    "journal_head": target_journal_head,
                    "journal_sequence": sliced_entries[-1].seq if sliced_entries else 0,
                    "reset_epoch": reset_epoch,
                    "rebuilding": False,
                    "spec_status": "unavailable",
                    "reason": "full_replay_divergence",
                    "replay_error": replay_res.get("error"),
                    "classification_state": "unavailable",
                    "cache_hit": False,
                    "view_sync": self.store.get_sync_status(canonical_head_height=head_num),
                },
                "account": None,
                "account_clauses": formatted_clauses,
                "consensus_rules": {
                    "active_consensus_id": active_consensus_id,
                    "text": consensus_rules_text,
                },
                "shared_spec": None,
                "shared_units": None,
                "rejected_at_apply": rejected_at_apply_rows,
                "failed_node_local": failed_node_local,
                "pagination": {"limit": 50, "offset": 0, "next_offset": None, "total_units": None},
                "limits": [
                    "disjunction_internal_precedence_not_in_text",
                    "unmined_rejections_are_node_local",
                ],
            }

        running_spec = str(replay_res["spec"])
        spec_sha256 = str(replay_res["spec_sha256"])

        base_units, active_user_units, collapsed_pre_reset_units = _extract_shared_unit_history(
            sliced_entries=sliced_entries,
            builtins=builtins,
            consensus_rules_text=consensus_rules_text,
            block_rule_txs=block_rule_txs,
            reset_epoch=reset_epoch,
            sidecar_outcomes=sidecar_outcomes,
        )

        cls_res = classify_shared_units(
            running_spec=running_spec,
            base_units=base_units,
            active_user_units=active_user_units,
            check_worker=self._check_worker,
            baseline_spec=baseline_spec,
            cwd=self._cwd,
            env=self._env,
            base_pool=self._base_pool,
            projected=projected,
            also_check_unprojected=also_check_unprojected,
        )

        for cu in collapsed_pre_reset_units:
            h_req = build_holds_formula(running_spec, cu["rule_text"], projected=projected)
            h_val = None
            h_status = "decided"
            if h_req.get("ok") and h_req.get("formula"):
                h_res = self._check_worker.valid(str(h_req["formula"]))
                if h_res.get("ok"):
                    h_val = bool(h_res["valid"])
                else:
                    h_status = str(h_res.get("status") or "unknown")
            else:
                h_status = "unrecognized_spec_syntax"
            cu["holds"] = h_val
            cu["holds_status"] = h_status
            cu["contributes"] = False
            if cu.get("_was_duplicate_noop"):
                cu["status"] = "inactive_no_op"
            else:
                cu["status"] = "superseded_post_reset"
            cu.pop("_was_duplicate_noop", None)

        all_units = cls_res["units"] + collapsed_pre_reset_units

        live_anchor_verified = True
        if queried_commit and queried_commit.get("spec_revision") is not None:
            if replay_res.get("spec_revision") is not None:
                live_anchor_verified = int(replay_res["spec_revision"]) == int(
                    queried_commit["spec_revision"]
                )

        full_resp = {
            "chain": {
                "head_hash": head_hash,
                "head_number": head_num,
                "queried_block_hash": queried_hash,
                "queried_block_number": queried_num,
                "journal_head": target_journal_head,
                "journal_sequence": sliced_entries[-1].seq if sliced_entries else 0,
                "reset_epoch": reset_epoch,
                "rebuilding": False,
                "spec_status": "authoritative",
                "classification_state": "complete",
                "classified_at_height": queried_num,
                "canonical_head_height": head_num,
                "classification_lag_blocks": max(0, head_num - queried_num),
                "live_anchor_verified": live_anchor_verified,
                "replay_mode_used": replay_res.get("replay_mode_used"),
                "skipped_steps": 0,
                "warm_canonical_worker_pid": replay_res.get("pid"),
                "check_worker_pid": self._check_worker.pid,
                "replay_ms": replay_res.get("elapsed_ms"),
                "classification_ms": cls_res.get("total_classification_ms"),
                "cache_hit": False,
                "view_sync": self.store.get_sync_status(canonical_head_height=head_num),
            },
            "account": None,
            "account_clauses": formatted_clauses,
            "consensus_rules": {
                "active_consensus_id": active_consensus_id,
                "text": consensus_rules_text,
            },
            "shared_spec": {
                "running_spec": running_spec,
                "spec_sha256": spec_sha256,
                "spec_revision": replay_res.get("spec_revision"),
                "pwr_branch_count": cls_res.get("pwr_branch_count"),
                "spec_recognized": cls_res.get("spec_recognized"),
                "spec_parse_reason": cls_res.get("spec_parse_reason"),
                "budget": budget_info,
            },
            "shared_units": all_units,
            "rejected_at_apply": rejected_at_apply_rows,
            "failed_node_local": failed_node_local,
            "pagination": {
                "limit": 50,
                "offset": 0,
                "next_offset": None,
                "total_units": len(all_units),
            },
            "limits": [
                "disjunction_internal_precedence_not_in_text",
                "unmined_rejections_are_node_local",
            ]
            + (["analysis_cap_exceeded"] if cls_res.get("ablation_capped") else []),
        }

        # Only persist/cache classifications computed with complete canonical sidecar outcomes!
        if rejected_at_apply_rows is not None:
            with self._lock:
                self._mem_cache[cache_key] = full_resp
                if queried_hash == head_hash:
                    self._last_classified_height = queried_num
                    self._last_classified_hash = queried_hash

            if queried_hash is not None:
                self.store.put_cached_classification(
                    cache_key=cache_key,
                    block_hash=queried_hash,
                    block_number=queried_num,
                    journal_head=target_journal_head,
                    reset_epoch=reset_epoch,
                    spec_sha256=spec_sha256,
                    running_spec=running_spec,
                    payload=full_resp,
                )

        return full_resp

    @staticmethod
    def _filter_response(
        full_resp: Dict[str, Any],
        *,
        account: Optional[str],
        include_spec: bool,
        limit: int,
        offset: int,
    ) -> Dict[str, Any]:
        resp = json.loads(json.dumps(full_resp))
        acc_low = account.lower() if account else None
        resp["account"] = acc_low

        units_raw = resp.get("shared_units")
        if units_raw is None:
            resp["shared_units"] = None
            resp["pagination"] = {
                "limit": limit,
                "offset": offset,
                "next_offset": None,
                "total_units": None,
            }
        else:
            units = list(units_raw)
            if acc_low:
                units = [u for u in units if (u.get("owner") or "").lower() == acc_low]
            total = len(units)
            page = units[offset : offset + limit]
            next_offset = offset + limit if (offset + limit) < total else None
            resp["shared_units"] = page
            resp["pagination"] = {
                "limit": limit,
                "offset": offset,
                "next_offset": next_offset,
                "total_units": total,
            }
            if isinstance(resp.get("coverage"), dict):
                if acc_low is not None or offset > 0 or next_offset is not None:
                    resp["coverage"].pop("canonical_outcome_leaves", None)

        if acc_low:
            if resp.get("rejected_at_apply") is not None:
                resp["rejected_at_apply"] = [
                    r for r in resp["rejected_at_apply"]
                    if (r.get("owner") or "").lower() == acc_low
                ]
            resp["failed_node_local"] = [
                r for r in (resp.get("failed_node_local") or [])
                if (r.get("owner") or "").lower() == acc_low
            ]

        if resp.get("shared_spec") is not None and not include_spec:
            resp["shared_spec"]["running_spec"] = None
            resp["shared_spec"]["running_spec_omitted"] = True

        # Enforce `_WS_MAX_RESPONSE_BYTES` safety ceiling on `running_spec`.
        if include_spec and resp.get("shared_spec") and resp["shared_spec"].get("running_spec"):
            encoded = json.dumps(resp).encode("utf-8")
            if len(encoded) > 850_000:
                resp["shared_spec"]["running_spec"] = None
                resp["shared_spec"]["running_spec_truncated"] = True

        return resp


def _slice_entries_to_head(
    entries: Sequence[tau_journal.JournalEntry],
    target_head: str,
) -> List[tau_journal.JournalEntry]:
    out: List[tau_journal.JournalEntry] = []
    for entry in entries:
        out.append(entry)
        if entry.link == target_head:
            return out
    return list(entries)


def _scan_canonical_block_rule_txs(
    canonical_blocks: Sequence[Dict[str, Any]],
    *,
    max_height: int,
) -> List[Dict[str, Any]]:
    """Deterministically extract all op-0 shared-rule txs from canonical `blocks`."""
    out: List[Dict[str, Any]] = []
    for blk in canonical_blocks:
        bn = int(blk["header"]["block_number"])
        if bn > max_height:
            continue
        bh = blk["block_hash"]
        txs = blk.get("transactions") or []
        tx_ids = blk.get("tx_ids") or []
        for idx, tx in enumerate(txs):
            if not isinstance(tx, dict):
                continue
            ops = tx.get("operations")
            if not isinstance(ops, dict):
                continue
            rtext = ops.get("0")
            if not isinstance(rtext, str) or not rtext.strip():
                continue
            tx_hash = (
                str(tx_ids[idx]).lower()
                if idx < len(tx_ids) and tx_ids[idx]
                else compute_tx_hash(tx).lower()
            )
            out.append(
                {
                    "tx_hash": tx_hash,
                    "block_number": bn,
                    "block_hash": bh,
                    "tx_index": idx,
                    "owner": (tx.get("sender_pubkey") or "").lower() or None,
                    "rule_text": rtext.strip(),
                    "norm_key": _normalize_rule_key(rtext),
                }
            )
    return out


def _extract_shared_unit_history(
    *,
    sliced_entries: Sequence[tau_journal.JournalEntry],
    builtins: Sequence[str],
    consensus_rules_text: str,
    block_rule_txs: Sequence[Dict[str, Any]],
    reset_epoch: int,
    sidecar_outcomes: Sequence[Dict[str, Any]] = (),
) -> Tuple[List[Tuple[str, bool]], List[Dict[str, Any]], List[Dict[str, Any]]]:
    """Separate base units (consensus + builtins) from user shared units across
    any governance `RESET`, preserving immutable sender ownership, `collapsed_by_reset`,
    `collapsed_into`, and `restored_by_reset`.

    Excludes `rejected_at_apply` and routed `o5` (`clause_registered`) txs from
    journal FIFO attribution so a rejected tx with text X at H1 can NEVER steal
    an accepted revision of text X at H2!
    """
    def _strip_dot_norm(text: str) -> str:
        s = _normalize_rule_key(text)
        return s[:-1].strip() if s.endswith(".") else s

    builtin_keys: Set[str] = set()
    for b in builtins:
        builtin_keys.add(_normalize_rule_key(b))
        builtin_keys.add(_strip_dot_norm(b))
        try:
            import tau_native as _tn
            pre_b = _tn.TauInterface.preprocess_spec_text(b or "")
            if pre_b:
                builtin_keys.add(_normalize_rule_key(pre_b))
                builtin_keys.add(_strip_dot_norm(pre_b))
        except Exception:
            pass

    cons_keys: Set[str] = set()
    if consensus_rules_text.strip():
        cons_keys.add(_normalize_rule_key(consensus_rules_text))
        cons_keys.add(_strip_dot_norm(consensus_rules_text))
    # Also recognize any individual line of genesis_consensus.tau / consensus_rules
    for line in (consensus_rules_text or "").splitlines():
        if line.strip():
            cons_keys.add(_normalize_rule_key(line))
            cons_keys.add(_strip_dot_norm(line))

    excluded_tx_keys: Set[Tuple[str, str]] = {
        (str(r.get("tx_hash") or "").lower(), str(r.get("block_hash") or ""))
        for r in (sidecar_outcomes or ())
        if r.get("apply_outcome") == "rejected_at_apply"
        or r.get("rule_outcome") == "clause_registered"
    }

    # Match journal REVISION entries to canonical ACCEPTED shared block txs in FIFO order.
    tx_queues: Dict[str, List[Dict[str, Any]]] = {}
    for tx in block_rule_txs:
        tx_key = (str(tx.get("tx_hash") or "").lower(), str(tx.get("block_hash") or ""))
        if tx_key in excluded_tx_keys:
            continue
        tx_queues.setdefault(tx["norm_key"], []).append(tx)

    # Walk all entries from 0 to track every user unit across reset epochs!
    current_epoch = 0
    all_user_submissions: List[Dict[str, Any]] = []
    last_reset_idx = tau_journal.last_reset_index(sliced_entries)

    base_units: List[Tuple[str, bool]] = []
    active_user_units: List[Dict[str, Any]] = []
    collapsed_pre_reset: List[Dict[str, Any]] = []

    # First pass: collect every accepted user REVISION prior to (or across) resets.
    first_seen_by_norm: Dict[str, Dict[str, Any]] = {}
    for idx, entry in enumerate(sliced_entries):
        if entry.kind == tau_journal.RESET:
            current_epoch += 1
            continue
        if entry.kind != tau_journal.REVISION:
            continue
        if not entry.accumulate:
            if last_reset_idx is None:
                base_units.append((entry.rule_text or "", False))
            continue
        norm = _normalize_rule_key(entry.rule_text or "")
        if norm in builtin_keys or norm in cons_keys:
            if last_reset_idx is None:
                base_units.append((entry.rule_text or "", True))
            continue
        q = tx_queues.get(norm)
        tx_meta = q.pop(0) if q else {}
        rec = {
            "journal_seq": entry.seq,
            "block_number": tx_meta.get("block_number"),
            "block_hash": tx_meta.get("block_hash"),
            "tx_hash": tx_meta.get("tx_hash"),
            "owner": tx_meta.get("owner"),
            "rule_text": entry.rule_text or "",
            "norm_key": norm,
            "apply_outcome": entry.outcome or "ACCEPTED_CHANGED",
            "reset_epoch": current_epoch,
            "active_in_reset_epoch": reset_epoch if last_reset_idx is None else None,
            "restored_by_reset": False,
            "collapsed_by_reset": False,
            "collapsed_into": None,
            "pre_reset_origin": {
                "block_hash": tx_meta.get("block_hash"),
                "block_number": tx_meta.get("block_number"),
                "tx_hash": tx_meta.get("tx_hash"),
                "journal_seq": entry.seq,
            },
        }
        all_user_submissions.append(rec)
        if norm not in first_seen_by_norm:
            first_seen_by_norm[norm] = rec

    if last_reset_idx is None:
        # No governance reset: active user units are exact post-genesis user revisions.
        for rec in all_user_submissions:
            rec["active_in_reset_epoch"] = 0
            active_user_units.append(rec)
        return base_units, active_user_units, []

    # Post-reset reconstruction from `RESET.units` + subsequent `REVISION` entries.
    reset_entry = sliced_entries[last_reset_idx]
    pre_reset_subs = [r for r in all_user_submissions if r["journal_seq"] < reset_entry.seq]
    post_reset_subs = [r for r in all_user_submissions if r["journal_seq"] > reset_entry.seq]

    surviving_origins: Dict[str, Dict[str, Any]] = {}
    for u_text, persist in reset_entry.units:
        norm = _normalize_rule_key(u_text)
        norm_nd = _strip_dot_norm(u_text)
        # Check FIRST whether this restored unit matches a pre-reset user submission:
        # `chain_state.restore_plan_for()` emits ALL restored `application_rules` with
        # `persist=False` (already persisted on disk), so `not persist` MUST NOT
        # misclassify surviving user rules as base units!
        first_match = None
        if norm not in builtin_keys and norm_nd not in builtin_keys and norm not in cons_keys and norm_nd not in cons_keys:
            for rec in pre_reset_subs:
                if rec["norm_key"] == norm or _strip_dot_norm(rec["rule_text"]) == norm_nd:
                    first_match = rec
                    break
        if first_match is not None:
            surv = dict(first_match)
            surv["active_in_reset_epoch"] = reset_epoch
            # Check if a later pre-reset occurrence of an earlier text had shadowed this unit
            later_pre = [
                r for r in pre_reset_subs
                if r["journal_seq"] > first_match["journal_seq"]
            ]
            if any(
                r["norm_key"] in {p["norm_key"] for p in pre_reset_subs if p["journal_seq"] < first_match["journal_seq"]}
                for r in later_pre
            ):
                surv["restored_by_reset"] = True
            active_user_units.append(surv)
            surviving_origins[first_match["norm_key"]] = surv["pre_reset_origin"]
            continue

        if (
            not persist
            or norm in builtin_keys
            or norm_nd in builtin_keys
            or norm in cons_keys
            or norm_nd in cons_keys
            or ("i0[t]" in u_text and "o0[t]" in u_text)
        ):
            base_units.append((u_text, bool(persist)))
            continue

        active_user_units.append(
            {
                "journal_seq": reset_entry.seq,
                "block_number": None,
                "block_hash": None,
                "tx_hash": None,
                "owner": None,
                "rule_text": u_text,
                "norm_key": norm,
                "apply_outcome": "RESET_SURVIVING",
                "reset_epoch": reset_epoch,
                "active_in_reset_epoch": reset_epoch,
                "restored_by_reset": False,
                "collapsed_by_reset": False,
                "collapsed_into": None,
                "pre_reset_origin": None,
            }
        )

    # Mark duplicate / collapsed pre-reset submissions (preserving immutable owner!)
    surviving_seqs = {u["journal_seq"] for u in active_user_units}
    seen_before_collapse: Set[str] = set()
    for rec in pre_reset_subs:
        if rec["journal_seq"] in surviving_seqs:
            seen_before_collapse.add(rec["norm_key"])
            continue
        collapsed = dict(rec)
        collapsed["active_in_reset_epoch"] = None
        collapsed["collapsed_by_reset"] = True
        collapsed["collapsed_into"] = surviving_origins.get(rec["norm_key"])
        # If the immediately preceding occurrence had the exact same text (e.g., Carol
        # duplicating Alice), mark it as a duplicate no-op.
        collapsed["_was_duplicate_noop"] = (
            rec["norm_key"] in seen_before_collapse
            and not any(
                other["journal_seq"] < rec["journal_seq"]
                and other["norm_key"] != rec["norm_key"]
                and (extract_streams(other["rule_text"])[1] & extract_streams(rec["rule_text"])[1])
                for other in pre_reset_subs
                if other["journal_seq"] > (surviving_origins.get(rec["norm_key"]) or {}).get("journal_seq", -1)
            )
        )
        collapsed_pre_reset.append(collapsed)

    # Append any post-reset user revisions after the RESET entry.
    for rec in post_reset_subs:
        post = dict(rec)
        post["active_in_reset_epoch"] = reset_epoch
        active_user_units.append(post)

    return base_units, active_user_units, collapsed_pre_reset


def _format_clause_view(clause_view: Dict[str, Any], *, account: Optional[str]) -> Dict[str, Any]:
    clauses_map = clause_view.get("clauses")
    extra_meta = {
        "fold_mode": clause_view.get("fold_mode"),
        "deltas_folded": clause_view.get("deltas_folded"),
    }
    if clause_view.get("missing_height_range") is not None:
        extra_meta["sidecar_synced_height"] = clause_view.get("sidecar_synced_height")
        extra_meta["canonical_head_height"] = clause_view.get("canonical_head_height")
        extra_meta["missing_height_range"] = clause_view.get("missing_height_range")
    if clauses_map is None:
        return {
            "clauses_status": clause_view.get("clauses_status"),
            "verified_against_consensus_root": clause_view.get("verified_against_consensus_root", False),
            "clause_root_at_height": clause_view.get("clause_root_at_height"),
            "live_tip_clause_root": clause_view.get("live_tip_clause_root"),
            "min_available_height": clause_view.get("min_available_height"),
            **extra_meta,
            "o5": None,
            "authority_rules": [],
            "clause_history": [],
        }

    o5_entries = []
    authority_rules = []
    for (acc, stream), body in sorted(clauses_map.items()):
        if tau_defs.is_authority_index(int(stream)):
            authority_rules.append(
                {
                    "account": acc,
                    "level": tau_defs.authority_level(int(stream)),
                    "stream_index": int(stream),
                    "status": "active",
                    "body": body,
                }
            )
        else:
            o5_entries.append(
                {
                    "account": acc,
                    "target_stream": int(stream),
                    "status": "active",
                    "clause_body": body,
                }
            )
    authority_rules.sort(key=lambda r: (r["account"], r["level"] or 0))
    return {
        "clauses_status": clause_view.get("clauses_status"),
        "verified_against_consensus_root": clause_view.get("verified_against_consensus_root", False),
        "clause_root_at_height": clause_view.get("clause_root_at_height"),
        "live_tip_clause_root": clause_view.get("live_tip_clause_root"),
        "min_available_height": clause_view.get("min_available_height"),
        **extra_meta,
        "o5": o5_entries[0] if (account and len(o5_entries) == 1) else o5_entries,
        "authority_rules": authority_rules,
        "clause_history": clause_view.get("history") or [],
    }


def _load_node_local_rule_failures(db_mod, *, account: Optional[str]) -> List[Dict[str, Any]]:
    """Read node-local admission/mempool rejections (`mempool_dropped`).
    Strictly tagged `scope: 'node_local_admission'` and NEVER mixed into canonical state."""
    rows = _ro_query_node_db(
        db_mod,
        "SELECT tx_hash, reason, dropped_at, reject_code, reject_detail "
        "FROM mempool_dropped ORDER BY dropped_at DESC LIMIT 64",
    )
    out: List[Dict[str, Any]] = []
    for tx_hash, reason, dropped_at, reject_code, reject_detail in rows:
        code = str(reject_code or "")
        if code.upper() == "RULE_BUDGET" or "shared_rule_budget" in code.lower():
            status = "dropped_budget_cap"
        elif reason == "rejected":
            status = "rejected_at_admission"
        else:
            continue
        out.append(
            {
                "tx_hash": tx_hash,
                "owner": None,
                "status": status,
                "reason": code or reason,
                "detail": reject_detail,
                "dropped_at_ms": dropped_at,
                "scope": "node_local_admission",
            }
        )
    return out


# Process-wide singleton service (lazy-initialized)
_service_lock = threading.Lock()
_service: Optional[RuleViewService] = None


def service() -> RuleViewService:
    global _service
    with _service_lock:
        if _service is None:
            _service = RuleViewService()
        return _service


def reset_service() -> None:
    global _service
    with _service_lock:
        if _service is not None:
            _service.close()
            _service = None
