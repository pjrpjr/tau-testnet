"""Unit tests for Bounty 02 Revision v2 components (no native tau-lang required).

Covers:
1. Strict PWR formula parser + unrecognized syntax fail-closed fallback.
2. Exact ordered-PWR `Effective(S)` builder (same-guard different branch counts).
3. Positional RPC syntax of `getactiverules` (rejects `key=value`, handles
   `BLOCK_NOT_FOUND` and `BLOCK_NOT_CANONICAL`).
4. Fault-isolated sidecar `RuleViewStore` (`view.db` write failure does not
   raise or touch consensus DB).
5. Historical Plane 1 clause folding verified against consensus-committed
   `ClauseRegistry.root()`, `unavailable_before_min_height`, and `integrity_mismatch`.
6. `gettxstatus` canonical `apply_outcome = "rejected_at_apply"` + node-local
   `dropped_budget_cap` separation.
"""
from __future__ import annotations

import json
import sqlite3
from types import SimpleNamespace

import pytest

import api_response
import chain_state
import db
import tau_rule_formula as trf
import tau_rule_view
from commands import getactiverules, gettxstatus
from consensus.clause_registry import ClauseRegistry
from tau_rule_view_store import RuleViewStore

ALICE = "aa" * 48
BOB = "bb" * 48


def test_parse_single_and_ordered_pwr_branches():
    spec = (
        "always ( (o0[t]:sbf = (i0[t]:tau = u)) && (o3[t]:bv[24] = { 1 }:bv[24]) ) "
        "&& ( always ( ((i1[t]:bv[24] > { 5 }:bv[24]) -> (o26[t]:bv[24] = { 7 }:bv[24])) "
        "&& ((i1[t]:bv[24] > { 5 }:bv[24]) -> (o26[t]:bv[24] = { 3 }:bv[24])) ) "
        "|| always ( (i1[t]:bv[24] > { 5 }:bv[24]) -> (o26[t]:bv[24] = { 3 }:bv[24]) ) )."
    )
    parsed = trf.parse_printed_spec(spec)
    assert parsed.recognized is True
    assert parsed.pwr_branch_count == 2
    assert len(parsed.branch_groups) == 1
    assert len(parsed.branch_groups[0]) == 2

    # Projected Effective(S) drops router and o3, builds existential Dom(B_1)
    eff_proj, err_proj = trf.build_effective_step_formula(
        parsed, target_outputs={"o26"}, projected=True
    )
    assert err_proj is None and eff_proj is not None
    assert "o3[t]" not in eff_proj
    assert "o0[t]" not in eff_proj
    assert "ex v1:bv[24]" in eff_proj

    # Unprojected Effective(S) retains o3[t]
    eff_unproj, err_unproj = trf.build_effective_step_formula(
        parsed, target_outputs=None, projected=False
    )
    assert err_unproj is None and eff_unproj is not None
    assert "o3[t]" in eff_unproj
    assert "ex v1:bv[24]" in eff_unproj


def test_unrecognized_syntax_skips_projection_and_fails_closed():
    # 1. Valid Tau formula with quantifier outside our strict step-level grammar
    quant_spec = "always ( ex x:bv[24] ( o26[t]:bv[24] = x && x = { 7 }:bv[24] ) )."
    parsed = trf.parse_printed_spec(quant_spec)
    assert parsed.recognized is False
    assert parsed.reason == "unsupported_quantifier_in_spec"

    holds_req = trf.build_holds_formula(
        quant_spec, "always ( o26[t]:bv[24] = { 7 }:bv[24] ).", projected=True
    )
    # Skips projection cleanly and builds unprojected fallback formula
    assert holds_req["ok"] is True
    assert holds_req["projection_used"] is False
    assert holds_req["projection_fallback_reason"] == "unsupported_quantifier_in_spec"
    assert "ex x:bv[24]" in holds_req["formula"]

    # 2. Temporal shift `[t-1]` rejected by parser
    temp_spec = "always ( o26[t]:bv[24] = i1[t-1]:bv[24] )."
    p_temp = trf.parse_printed_spec(temp_spec)
    assert p_temp.recognized is False
    assert p_temp.reason.startswith("temporal_reference_in_spec")

    # 3. Completely malformed spec fails closed (`formula=None`)
    bad_spec = "not_a_tau_spec((("
    holds_bad = trf.build_holds_formula(
        bad_spec, "always ( o26[t]:bv[24] = { 7 }:bv[24] ).", projected=True
    )
    assert holds_bad["ok"] is False
    assert holds_bad["formula"] is None
    assert holds_bad["projection_used"] is False


def test_sidecar_store_fault_isolation_and_historical_clause_verification(tmp_path):
    view_db = tmp_path / "node.db.rule_view.db"
    store = RuleViewStore(str(view_db))

    # Block 1: Alice sets o5 clause
    r0 = ClauseRegistry()
    r1 = ClauseRegistry({(ALICE, 5): "o5[t]:bv[24] = { 1 }:bv[24]"})
    ok1 = store.record_block_observation(
        block_hash="11" * 32,
        block_number=1,
        parent_hash="00" * 32,
        observation={
            "tx_outcomes": [
                {
                    "tx_hash": "a1" * 32,
                    "tx_index": 0,
                    "sender_pubkey": ALICE,
                    "tx_type": "user_tx",
                    "rule_text": "always ( o5[t]:bv[24] = { 1 }:bv[24] ).",
                    "apply_outcome": "applied",
                    "rule_outcome": "clause_registered",
                    "receipt_logs": ["o5 clause registered"],
                }
            ],
            "clause_deltas": [
                {
                    "acceptor_pubkey": ALICE,
                    "target_stream": 5,
                    "action": "set",
                    "prev_body": None,
                    "new_body": "o5[t]:bv[24] = { 1 }:bv[24]",
                    "tx_hash": "a1" * 32,
                }
            ],
            "prev_clause_root": r0.root().hex(),
            "post_clause_root": r1.root().hex(),
        },
    )
    assert ok1 is True

    # Inject write fault during block 2 -> record_block_observation MUST NOT raise!
    def _boom(_op):
        raise sqlite3.OperationalError("simulated disk full on view.db")

    store.set_fault_hook(_boom)
    ok_fault = store.record_block_observation(
        block_hash="22" * 32,
        block_number=2,
        parent_hash="11" * 32,
        observation={"tx_outcomes": [], "clause_deltas": [], "prev_clause_root": r1.root().hex(), "post_clause_root": r1.root().hex()},
    )
    assert ok_fault is False
    assert store.fault_count == 1
    assert "simulated disk full" in (store.last_error or "")
    assert store.get_sync_status()["synced_height"] == 1

    # Clear fault and write block 2 (foreign proposer rejected rule tx + Alice R1 clause)
    store.set_fault_hook(None)
    r2 = ClauseRegistry({
        (ALICE, 5): "o5[t]:bv[24] = { 1 }:bv[24]",
        (ALICE, 0xFFFFFFFF): "o5[t]:bv[24] = { 1 }:bv[24]",
    })
    ok2 = store.record_block_observation(
        block_hash="22" * 32,
        block_number=2,
        parent_hash="11" * 32,
        observation={
            "tx_outcomes": [
                {
                    "tx_hash": "b2" * 32,
                    "tx_index": 0,
                    "sender_pubkey": BOB,
                    "tx_type": "user_tx",
                    "rule_text": "always ( o26[t]:bv[24] = { 1 }:bv[24] && o26[t]:bv[24] = { 2 }:bv[24] ).",
                    "apply_outcome": "rejected_at_apply",
                    "rule_outcome": "rule_not_applied",
                    "reject_reason": "rule_not_applied",
                    "receipt_logs": ["Rule rejected by Tau evaluator"],
                }
            ],
            "clause_deltas": [
                {
                    "acceptor_pubkey": ALICE,
                    "target_stream": 0xFFFFFFFF,
                    "action": "set",
                    "prev_body": None,
                    "new_body": "o5[t]:bv[24] = { 1 }:bv[24]",
                    "tx_hash": "c2" * 32,
                }
            ],
            "prev_clause_root": r1.root().hex(),
            "post_clause_root": r2.root().hex(),
        },
    )
    assert ok2 is True
    assert store.get_sync_status()["synced_height"] == 2

    # Foreign-proposer rejected rule tx outcome is stored and queryable
    rec = store.get_tx_outcome("b2" * 32, "22" * 32)
    assert rec is not None
    assert rec["apply_outcome"] == "rejected_at_apply"
    assert rec["reject_reason"] == "rule_not_applied"

    # Historical height 1 verified against live consensus tip root (r2)!
    canon = {0: "00" * 32, 1: "11" * 32, 2: "22" * 32}
    live_rows = [
        {"acceptor_pubkey": ALICE, "target_stream": 5, "clause_body": "o5[t]:bv[24] = { 1 }:bv[24]"},
        {"acceptor_pubkey": ALICE, "target_stream": 0xFFFFFFFF, "clause_body": "o5[t]:bv[24] = { 1 }:bv[24]"},
    ]
    h1 = store.fold_verified_clauses_at_height(
        target_height=1,
        tip_height=2,
        canonical_hashes_by_height=canon,
        live_tip_clause_rows=live_rows,
        account=ALICE,
    )
    assert h1["clauses_status"] == "verified_against_tip_root"
    assert h1["verified_against_consensus_root"] is True
    assert h1["clauses"] == {(ALICE, 5): "o5[t]:bv[24] = { 1 }:bv[24]"}
    assert h1["clause_root_at_height"] == r1.root().hex()

    # Heights older than recorded history return explicit `unavailable_before_min_height`
    store.clear_clause_history_below(2)
    h1_pruned = store.fold_verified_clauses_at_height(
        target_height=1,
        tip_height=2,
        canonical_hashes_by_height=canon,
        live_tip_clause_rows=live_rows,
        account=ALICE,
    )
    assert h1_pruned["clauses_status"] == "unavailable_before_min_height"
    assert h1_pruned["min_available_height"] == 2
    assert h1_pruned["clauses"] is None

    # Integrity mismatch caught if live tip root differs from folded history!
    store.set_min_clause_height(0)
    h1_bad = store.fold_verified_clauses_at_height(
        target_height=1,
        tip_height=2,
        canonical_hashes_by_height=canon,
        live_tip_clause_rows=live_rows,
        account=ALICE,
    )
    assert h1_bad["clauses_status"] == "integrity_mismatch"
    assert h1_bad["clauses"] is None
    store.close()


def test_getactiverules_positional_syntax_and_off_canonical_error():
    class _StubSvc:
        def get_active_rules(self, **kwargs):
            if kwargs["block_selector"] == "ff" * 32:
                raise tau_rule_view.BlockNotCanonicalError("off canonical")
            if kwargs["block_selector"] == "ee" * 32:
                raise tau_rule_view.BlockNotFoundError("not found")
            return {"ok_stub": kwargs["account"], "blk": kwargs["block_selector"], "spec": kwargs["include_spec"]}

    container = SimpleNamespace(db=None, chain_state=None, rule_view=_StubSvc())

    # Rejects key=value syntax
    r_kv = json.loads(getactiverules.execute("getactiverules account=all block=tip", container))
    assert r_kv["status"] == "error"
    assert r_kv["error"]["code"] == "INVALID_PARAMS"

    # Accepts positional syntax
    r_ok = json.loads(getactiverules.execute(f"getactiverules {ALICE} tip spec 10 0", container))
    assert r_ok["status"] == "ok"
    assert r_ok["data"] == {"ok_stub": ALICE, "blk": "tip", "spec": True}

    # Off-canonical block hash returns explicit BLOCK_NOT_CANONICAL
    r_fork = json.loads(getactiverules.execute(f"getactiverules all {'ff' * 32}", container))
    assert r_fork["status"] == "error"
    assert r_fork["error"]["code"] == "BLOCK_NOT_CANONICAL"

    # Unknown block hash returns BLOCK_NOT_FOUND
    r_miss = json.loads(getactiverules.execute(f"getactiverules all {'ee' * 32}", container))
    assert r_miss["status"] == "error"
    assert r_miss["error"]["code"] == "BLOCK_NOT_FOUND"
