"""Active Rules View service (Bounty 02 Revision v2).

Unifies all three rule execution planes on `IDNI/tau-testnet` without altering
consensus state hashes or holding commit/state/DB locks across Tau engine IPC:

- Plane 1: Per-account clauses (`o5` + `R1..R4`) from `rule_clauses_v1` at tip
  and root-verified `clause_history_v1` at earlier canonical heights (explicit
  `unavailable_before_min_height` when older than recorded history).
- Plane 2: Shared application spec from committed `tau_journal_v1` + canonical
  `blocks`, with two-tier faithful replay (Tier 1 rule-only fast path with
  automatic Tier 2 full step-faithful fallback on any fingerprint mismatch or
  temporal reference), warm canonical worker with explicit replacement on reorg,
  and exact semantic `holds` / `contributes` over ordered PWR branches
  (`Effective(S)` — never comparing branch counts).
- Plane 3: Consensus rules (`o6`/`o7`/`o9`) and governance reset epoch tracking.

Sidecar fault isolation:
- All local view tables live in `<node_db_path>.rule_view.db` (`RuleViewStore`),
  written AFTER `db.commit_prepared_block` commits. A fault in observation or
  sidecar writes can NEVER fail a block or alter a consensus verdict.
"""
from __future__ import annotations

import concurrent.futures
import hashlib
import json
import logging
import os
import re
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
) -> Optional[Dict[str, Any]]:
    """Pure, post-verdict, post-state-hash observer extraction.

    Wrapped defensively so it can NEVER raise into `consensus/engine.py` or
    modify any consensus object.
    """
    try:
        tx_rows: List[Dict[str, Any]] = []
        txs = getattr(block, "transactions", None) or []
        tx_ids = getattr(block, "tx_ids", None) or []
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
        allow_tier1_fast_path: bool = True,
        force_step_faithful: bool = False,
    ) -> Dict[str, Any]:
        """Bring the warm canonical worker up to `entries` and return its
        authoritative `current_spec()` via the read-only `spec` op.

        Two-tier replay on cold/reset/reorg rebuild:
        - Tier 1 (fast path): replay `RESET` + `REVISION` entries only, checking
          exact `outcome` AND exact `result_fingerprint` on every entry.
        - Tier 2 (automatic step-faithful fallback): if ANY entry mismatches
          fingerprint or if any unit contains a temporal reference `[t-k]` (or
          `force_step_faithful=True`), immediately replay ALL entries (`RESET`,
          `REVISION`, AND `STEP`) from the last `RESET` forward.
        - Incremental tip advance on warm worker: always feeds the exact delta
          entries (`REVISION` + `STEP`) so the warm worker stays step-faithful.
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
                    return {
                        "ok": True,
                        "spec": spec_resp["spec"],
                        "spec_sha256": _sha256_text(spec_resp["spec"]),
                        "spec_revision": spec_resp.get("spec_revision"),
                        "time_point": spec_resp.get("time_point"),
                        "pid": spec_resp.get("pid") or self._session.pid,
                        "replay_mode_used": "warm_incremental",
                        "tier1_fallback_reason": None,
                        "replayed_entries": len(delta),
                        "elapsed_ms": round((time.monotonic() - started) * 1000.0, 2),
                    }
                except Exception as exc:
                    # Fall through to full clean rebuild if incremental diverged or crashed
                    logger.warning("Warm canonical worker incremental advance failed (%s); rebuilding", exc)
                    self._session.dispose()
                    self._session = None
                    self.replacements += 1
                    self.last_replacement_reason = f"incremental_error:{type(exc).__name__}"
                    self._entry_links = []

            # If we had an existing warm worker that is NOT a prefix (e.g., fork/reorg
            # or reset), dispose of it explicitly!
            if self._session is not None:
                try:
                    self._session.dispose()
                except Exception:
                    pass
                self._session = None
                self.replacements += 1
                self.last_replacement_reason = "canonical_prefix_changed_or_reset"
                self._entry_links = []

            result = replay_canonical_two_tier(
                entries,
                baseline_spec=baseline_spec,
                cwd=self._cwd,
                env=self._env,
                allow_tier1_fast_path=allow_tier1_fast_path and not force_step_faithful,
            )
            if not result["ok"]:
                return result

            session = result.pop("_session")
            self._session = session
            self._journal_head = entries[-1].link if entries else None
            self._journal_seq = entries[-1].seq if entries else 0
            self._block_hash = block_hash
            self._reset_epoch = reset_epoch
            self._step_faithful = result["replay_mode_used"] != "tier1_rule_only"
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


def replay_canonical_two_tier(
    entries: Sequence[tau_journal.JournalEntry],
    *,
    baseline_spec: str,
    cwd: Optional[str] = None,
    env: Optional[dict] = None,
    allow_tier1_fast_path: bool = True,
    keep_session: bool = True,
) -> Dict[str, Any]:
    """Deterministic two-tier replay from the last `RESET` entry forward.

    - Tier 1 skips `STEP` entries if no unit reads `[t-k]` and verifies exact
      `outcome` + `result_fingerprint` on every `RESET`/`REVISION` entry.
    - If ANY entry fails verification under Tier 1 (e.g., step-dependent engine
      pick at a revision step), automatically falls back to Tier 2 (full
      step-faithful replay of EVERY `RESET`, `REVISION`, and `STEP` entry).
    - Only fails closed if Tier 2 itself diverges from the committed journal.
    """
    started = time.monotonic()
    begin = 0
    last_reset = tau_journal.last_reset_index(entries)
    if last_reset is not None:
        begin = last_reset
    active_slice = list(entries[begin:])

    # Check if any rule in the slice mentions `[t-k]`
    has_temporal = False
    for entry in active_slice:
        if entry.kind == tau_journal.REVISION and _has_temporal_reference(entry.rule_text):
            has_temporal = True
            break
        if entry.kind == tau_journal.RESET:
            for unit_text, _persist in entry.units:
                if _has_temporal_reference(unit_text):
                    has_temporal = True
                    break

    has_steps = any(e.kind == tau_journal.STEP for e in active_slice)
    tier1_fallback_reason: Optional[str] = None

    def _run_slice(include_steps: bool):
        session = _spawn_plain_worker(baseline_spec, cwd=cwd, env=env)
        replayed = 0
        try:
            for entry in active_slice:
                if entry.kind == tau_journal.STEP and not include_steps:
                    continue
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
                    _apply_and_verify_entry(session, entry)
                    replayed += 1
            spec_resp = session.current_spec()
            if not spec_resp.get("ok"):
                raise RuntimeError(f"spec op failed: {spec_resp}")
            return session, spec_resp, replayed
        except BaseException:
            session.dispose()
            raise

    # Try Tier 1 when allowed, no temporal reference, and there are actually steps to skip.
    if allow_tier1_fast_path and not has_temporal and has_steps:
        try:
            session, spec_resp, replayed = _run_slice(include_steps=False)
            out = {
                "ok": True,
                "spec": spec_resp["spec"],
                "spec_sha256": _sha256_text(spec_resp["spec"]),
                "spec_revision": spec_resp.get("spec_revision"),
                "time_point": spec_resp.get("time_point"),
                "pid": spec_resp.get("pid") or session.pid,
                "replay_mode_used": "tier1_rule_only",
                "tier1_fallback_reason": None,
                "replayed_entries": replayed,
                "skipped_steps": sum(1 for e in active_slice if e.kind == tau_journal.STEP),
                "elapsed_ms": round((time.monotonic() - started) * 1000.0, 2),
            }
            if keep_session:
                out["_session"] = session
            else:
                session.dispose()
            return out
        except tau_journal.DivergenceError as exc:
            tier1_fallback_reason = str(exc)
            logger.info(
                "Tier 1 rule-only replay diverged (%s); falling back to Tier 2 step-faithful replay",
                exc,
            )

    if has_temporal and allow_tier1_fast_path:
        tier1_fallback_reason = "temporal_reference_detected"

    # Tier 2: Full step-faithful replay
    try:
        session, spec_resp, replayed = _run_slice(include_steps=True)
        mode = (
            "tier2_step_faithful_fallback"
            if tier1_fallback_reason is not None
            else "tier2_step_faithful"
        )
        out = {
            "ok": True,
            "spec": spec_resp["spec"],
            "spec_sha256": _sha256_text(spec_resp["spec"]),
            "spec_revision": spec_resp.get("spec_revision"),
            "time_point": spec_resp.get("time_point"),
            "pid": spec_resp.get("pid") or session.pid,
            "replay_mode_used": mode,
            "tier1_fallback_reason": tier1_fallback_reason,
            "replayed_entries": replayed,
            "skipped_steps": 0,
            "elapsed_ms": round((time.monotonic() - started) * 1000.0, 2),
        }
        if keep_session:
            out["_session"] = session
        else:
            session.dispose()
        return out
    except Exception as exc:
        return {
            "ok": False,
            "spec": None,
            "spec_sha256": None,
            "spec_revision": None,
            "time_point": None,
            "pid": None,
            "replay_mode_used": "failed",
            "tier1_fallback_reason": tier1_fallback_reason,
            "error": str(exc),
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
                except Exception:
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


def _block_commits_index(db_mod) -> Dict[str, Dict[str, Any]]:
    """Map `tip` block_hash -> block_commits_v1 row (best effort)."""
    out: Dict[str, Dict[str, Any]] = {}
    conn = getattr(db_mod, "_db_conn", None)
    lock = getattr(db_mod, "_db_lock", None)
    if conn is None:
        return out
    try:
        if lock is not None:
            lock.acquire()
        rows = conn.execute(
            "SELECT execution_id, tip, parent, journal_head, allocator_digest, "
            "plan_id, plan_json, spec_revision, time_point, committed_at "
            "FROM block_commits_v1 ORDER BY rowid ASC"
        ).fetchall()
    except Exception:
        return out
    finally:
        if lock is not None:
            try:
                lock.release()
            except Exception:
                pass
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
    """Process-scoped Active Rules View service.

    Owns:
    - `RuleViewStore` (`view.db` sidecar, completely isolated from `node.db`)
    - `_WarmCanonicalWorker` (persistent full-width canonical replay worker,
      replaced on reorgs)
    - `RuleCheckWorker` (persistent `tau.valid()` worker with sticky-width
      recycling and reorg replacement)
    - `_WarmBasePool` (pre-warmed genesis+builtins workers for fast warm ablations)
    - Async post-commit classification executor + frozen last-committed snapshot
      for rebuild safety (`_rebuild_depth > 0`).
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
        self._store_path_seen: Optional[str] = store.path if store is not None else None
        self._warm_canonical = _WarmCanonicalWorker(cwd=self._cwd, env=self._env)
        self._check_worker = RuleCheckWorker(cwd=self._cwd, env=self._env)
        self._base_pool = _WarmBasePool(cwd=self._cwd, env=self._env, pool_size=base_pool_size)
        self._lock = threading.RLock()
        self._mem_cache: Dict[str, Dict[str, Any]] = {}
        self._frozen_tip_snapshot: Optional[Dict[str, Any]] = None
        self._bg_executor = concurrent.futures.ThreadPoolExecutor(
            max_workers=1, thread_name_prefix="rule-view-bg"
        )
        self._inflight: Dict[str, concurrent.futures.Future] = {}
        self._reorg_count = 0

    @property
    def store(self) -> RuleViewStore:
        with self._lock:
            expected = self._store.path if self._store is not None else sidecar_db_path()
            cur_default = sidecar_db_path()
            # If node's DB_PATH changed (e.g. between tests), re-bind sidecar cleanly.
            if self._store is None or (
                self._store_path_seen != cur_default and self._store_path_seen is not None
                and self._store.path == self._store_path_seen
                and cur_default != expected
            ):
                if self._store is not None:
                    self._store.close()
                self._store = RuleViewStore(cur_default)
                self._store_path_seen = cur_default
            return self._store

    def bind_store(self, store: RuleViewStore) -> None:
        with self._lock:
            if self._store is not None and self._store is not store:
                self._store.close()
            self._store = store
            self._store_path_seen = store.path

    def close(self) -> None:
        self._warm_canonical.replace("shutdown")
        self._check_worker.close()
        self._base_pool.clear()
        with self._lock:
            if self._store is not None:
                self._store.close()
                self._store = None
                self._store_path_seen = None

    def worker_stats(self) -> Dict[str, Any]:
        return {
            "warm_canonical": self._warm_canonical.stats(),
            "check_worker": self._check_worker.stats(),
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
           `clause_checkpoints_v1`) into `view.db` inside try/except (never fails
           consensus).
        2. Schedules asynchronous background classification ONLY if the block
           carried rule operations or activated governance (0 engine cost on
           transfer-only blocks!).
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
                )
            else:
                # Even on empty/transfer blocks, advance synced_height watermark.
                lm = meta.get("lifecycle_manager")
                clauses = getattr(getattr(lm, "rule_offers", None), "accepted_clauses", None)
                root_hex = clauses.root().hex() if hasattr(clauses, "root") else ""
                ok = self.store.record_block_observation(
                    block_hash=block.block_hash,
                    block_number=int(block.header.block_number),
                    parent_hash=str(block.header.previous_hash),
                    observation={
                        "tx_outcomes": [],
                        "clause_deltas": [],
                        "prev_clause_root": root_hex,
                        "post_clause_root": root_hex,
                    },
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
                if has_rule_change:
                    self._schedule_tip_background()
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
        abandoned-fork sticky stream widths or state can survive a fork switch.
        """
        try:
            old_canon_pid = self._warm_canonical.replace(
                f"reorg:{(old_head_hash or '')[:10]}->{(new_head_hash or '')[:10]}"
            )
            old_check_pid = self._check_worker.pid
            self._check_worker.recycle("reorg")
            self._base_pool.clear()
            with self._lock:
                self._reorg_count += 1
                self._mem_cache.clear()
                self._frozen_tip_snapshot = None
                self._inflight.clear()
            if canonical_hashes is not None:
                self.store.invalidate_non_canonical_cache(canonical_hashes)
            return {
                "replaced_canonical_pid": old_canon_pid,
                "replaced_check_pid": old_check_pid,
                "reorg_count": self._reorg_count,
            }
        except Exception as exc:
            logger.warning("RuleViewService.on_reorg fault (non-fatal): %s", exc)
            return {"error": str(exc)}

    def _schedule_tip_background(self) -> None:
        try:
            import db as _db
            import chain_state as _cs
            if getattr(_cs, "_rebuild_depth", 0) > 0:
                return
            head = _db.get_canonical_head_block()
            if head is None:
                return
            anchor = _db.committed_anchor(rows=False)
            cache_key = f"{head['block_hash']}:{anchor.get('journal_head') or 'none'}"
            with self._lock:
                if cache_key in self._mem_cache or cache_key in self._inflight:
                    return
                fut = self._bg_executor.submit(
                    self._compute_and_cache_bg, _db, _cs, head["block_hash"], cache_key
                )
                self._inflight[cache_key] = fut
                fut.add_done_callback(lambda _f, k=cache_key: self._clear_inflight(k))
        except Exception:
            pass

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

        # 1. If a chain rebuild is in progress, return the frozen last-committed
        # snapshot immediately (never mix half-rebuilt SQLite rows with prior head).
        rebuilding = int(getattr(chain_state_mod, "_rebuild_depth", 0) or 0) > 0
        if rebuilding:
            with self._lock:
                if self._frozen_tip_snapshot is not None:
                    snap = json.loads(json.dumps(self._frozen_tip_snapshot))
                    snap["chain"]["rebuilding"] = True
                    return self._filter_response(
                        snap, account=account, include_spec=include_spec, limit=limit, offset=offset
                    )
            return {
                "chain": {
                    "head_hash": None,
                    "head_number": -1,
                    "queried_block_hash": None,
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
                "shared_units": [],
                "rejected_at_apply": [],
                "failed_node_local": [],
                "pagination": {"limit": limit, "offset": offset, "next_offset": None, "total_units": 0},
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

        # 3. Plane 1 clauses (verified against consensus-committed ClauseRegistry.root()!).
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
        sidecar_outcomes = self.store.list_canonical_outcomes(
            canonical_hashes_upto, max_height=queried_num
        )
        # Fallback sender/tx metadata directly from canonical blocks in case
        # `view.db` lagged behind after an injected/disk fault!
        block_rule_txs = _scan_canonical_block_rule_txs(canonical_blocks, max_height=queried_num)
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

        # Node-local dropped / budget-capped rules (strictly separate from canonical!)
        failed_node_local = _load_node_local_rule_failures(db_mod, account=account)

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
            resp["chain"]["view_sync"] = self.store.get_sync_status()
            resp["account_clauses"] = formatted_clauses
            resp["rejected_at_apply"] = rejected_at_apply_rows
            resp["failed_node_local"] = failed_node_local
            if queried_hash == head_hash:
                with self._lock:
                    self._frozen_tip_snapshot = json.loads(json.dumps(resp))
            return self._filter_response(
                resp, account=account, include_spec=include_spec, limit=limit, offset=offset
            )

        # 6. Cache miss: compute classification with hard RPC answer deadline!
        # Wait on a background future up to `deadline_s` so we NEVER hold an
        # expensive RPC slot past the deadline!
        def _do_compute() -> Dict[str, Any]:
            return self._compute_view_uncached(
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
                force_step_faithful=force_step_faithful,
            )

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
                fut = self._bg_executor.submit(_do_compute)
                self._inflight[cache_key] = fut
                fut.add_done_callback(lambda _f, k=cache_key: self._clear_inflight(k))

        try:
            full_resp = fut.result(timeout=capped_deadline)
            full_resp["chain"]["elapsed_ms"] = round((time.monotonic() - started) * 1000.0, 2)
            return self._filter_response(
                full_resp, account=account, include_spec=include_spec, limit=limit, offset=offset
            )
        except concurrent.futures.TimeoutError:
            # Hard RPC answer deadline hit: release expensive slot immediately and
            # return immediate structural/registry/journal/clause metadata!
            pending_resp = {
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
                    "view_sync": self.store.get_sync_status(),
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
        rejected_at_apply_rows: List[Dict[str, Any]],
        failed_node_local: List[Dict[str, Any]],
        cache_key: str,
        projected: bool,
        also_check_unprojected: bool,
        force_step_faithful: bool,
    ) -> Dict[str, Any]:
        baseline_spec = _program_baseline(self._cwd)
        builtins = _builtin_rule_texts(self._cwd)
        reset_epoch = sum(1 for e in sliced_entries if e.kind == tau_journal.RESET)

        # Replay canonical spec: use persistent warm worker for tip, disposable for historical.
        if queried_hash == head_hash and queried_hash is not None:
            replay_res = self._warm_canonical.sync_and_read_spec(
                sliced_entries,
                block_hash=queried_hash,
                baseline_spec=baseline_spec,
                allow_tier1_fast_path=not force_step_faithful,
                force_step_faithful=force_step_faithful,
            )
        else:
            replay_res = replay_canonical_two_tier(
                sliced_entries,
                baseline_spec=baseline_spec,
                cwd=self._cwd,
                env=self._env,
                allow_tier1_fast_path=not force_step_faithful,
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
                    "view_sync": self.store.get_sync_status(),
                },
                "account": None,
                "account_clauses": formatted_clauses,
                "consensus_rules": {
                    "active_consensus_id": active_consensus_id,
                    "text": consensus_rules_text,
                },
                "shared_spec": None,
                "shared_units": [],
                "rejected_at_apply": rejected_at_apply_rows,
                "failed_node_local": failed_node_local,
                "pagination": {"limit": 50, "offset": 0, "next_offset": None, "total_units": 0},
                "limits": [
                    "disjunction_internal_precedence_not_in_text",
                    "unmined_rejections_are_node_local",
                ],
            }

        running_spec = str(replay_res["spec"])
        spec_sha256 = str(replay_res["spec_sha256"])

        # Reconstruct ordered user shared units (with pre-reset history, immutable owner,
        # `collapsed_by_reset`, `collapsed_into`, `restored_by_reset`)!
        base_units, active_user_units, collapsed_pre_reset_units = _extract_shared_unit_history(
            sliced_entries=sliced_entries,
            builtins=builtins,
            consensus_rules_text=consensus_rules_text,
            block_rule_txs=block_rule_txs,
            reset_epoch=reset_epoch,
        )

        # Classify every active post-reset user unit!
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

        # Also evaluate `holds` against the post-reset spec for any pre-reset collapsed units!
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
                "live_anchor_verified": live_anchor_verified,
                "replay_mode_used": replay_res.get("replay_mode_used"),
                "tier1_fallback_reason": replay_res.get("tier1_fallback_reason"),
                "warm_canonical_worker_pid": replay_res.get("pid"),
                "check_worker_pid": self._check_worker.pid,
                "replay_ms": replay_res.get("elapsed_ms"),
                "classification_ms": cls_res.get("total_classification_ms"),
                "cache_hit": False,
                "view_sync": self.store.get_sync_status(),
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

        with self._lock:
            self._mem_cache[cache_key] = full_resp
            if queried_hash == head_hash:
                self._frozen_tip_snapshot = json.loads(json.dumps(full_resp))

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

        units = resp.get("shared_units") or []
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

        if acc_low:
            resp["rejected_at_apply"] = [
                r for r in (resp.get("rejected_at_apply") or [])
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
) -> Tuple[List[Tuple[str, bool]], List[Dict[str, Any]], List[Dict[str, Any]]]:
    """Separate base units (consensus + builtins) from user shared units across
    any governance `RESET`, preserving immutable sender ownership, `collapsed_by_reset`,
    `collapsed_into`, and `restored_by_reset`."""
    builtin_keys = {_normalize_rule_key(b) for b in builtins}
    cons_keys = {_normalize_rule_key(consensus_rules_text)} if consensus_rules_text.strip() else set()
    # Also recognize any individual line of genesis_consensus.tau / consensus_rules
    for line in (consensus_rules_text or "").splitlines():
        if line.strip():
            cons_keys.add(_normalize_rule_key(line))

    # Match journal REVISION entries to canonical block txs in FIFO order by rule text.
    tx_queues: Dict[str, List[Dict[str, Any]]] = {}
    for tx in block_rule_txs:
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
        if not persist or norm in builtin_keys or norm in cons_keys:
            base_units.append((u_text, bool(persist)))
            continue
        # Match surviving slot to FIRST-SEEN canonical pre-reset submission!
        first_match = None
        for rec in pre_reset_subs:
            if rec["norm_key"] == norm:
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
            surviving_origins[norm] = surv["pre_reset_origin"]
        else:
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
    if clauses_map is None:
        return {
            "clauses_status": clause_view.get("clauses_status"),
            "verified_against_consensus_root": clause_view.get("verified_against_consensus_root", False),
            "clause_root_at_height": clause_view.get("clause_root_at_height"),
            "live_tip_clause_root": clause_view.get("live_tip_clause_root"),
            "min_available_height": clause_view.get("min_available_height"),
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
        "o5": o5_entries[0] if (account and len(o5_entries) == 1) else o5_entries,
        "authority_rules": authority_rules,
        "clause_history": clause_view.get("history") or [],
    }


def _load_node_local_rule_failures(db_mod, *, account: Optional[str]) -> List[Dict[str, Any]]:
    """Read node-local admission/mempool rejections (`mempool_dropped`).
    Strictly tagged `scope: 'node_local_admission'` and NEVER mixed into canonical state."""
    conn = getattr(db_mod, "_db_conn", None)
    lock = getattr(db_mod, "_db_lock", None)
    if conn is None:
        return []
    try:
        if lock is not None:
            lock.acquire()
        rows = conn.execute(
            "SELECT tx_hash, reason, dropped_at, reject_code, reject_detail "
            "FROM mempool_dropped ORDER BY dropped_at DESC LIMIT 64"
        ).fetchall()
    except Exception:
        return []
    finally:
        if lock is not None:
            try:
                lock.release()
            except Exception:
                pass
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
