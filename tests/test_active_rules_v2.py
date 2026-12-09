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


def test_soundness_gated_projection_closes_input_only_and_non_total_cases():
    # 1. Input-only conjunct (`i1 < 50`) MUST skip projection (fail-closed to unprojected)
    sp_input_only = (
        "always ( (i1[t]:bv[24] < { 50 }:bv[24]) "
        "&& ((i1[t]:bv[24] < { 100 }:bv[24]) -> (o26[t]:bv[24] = { 7 }:bv[24])) )."
    )
    unit = "always ( o26[t]:bv[24] = { 7 }:bv[24] )."
    h_in = trf.build_holds_formula(sp_input_only, unit, projected=True)
    assert h_in["ok"] is True
    assert h_in["projection_used"] is False
    assert h_in["projection_skip_reason"] == "input_only_conjunct"
    assert "i1[t]:bv[24] < { 50 }:bv[24]" in h_in["formula"]

    # 2. Non-total conjunct on shared input (`(i1 < 50) && (o27 = 9)`) MUST skip projection
    sp_non_total = (
        "always ( ((i1[t]:bv[24] < { 50 }:bv[24]) && (o27[t]:bv[24] = { 9 }:bv[24])) "
        "&& ((i1[t]:bv[24] < { 100 }:bv[24]) -> (o26[t]:bv[24] = { 7 }:bv[24])) )."
    )
    h_nt = trf.build_holds_formula(sp_non_total, unit, projected=True)
    assert h_nt["ok"] is True
    assert h_nt["projection_used"] is False
    assert h_nt["projection_skip_reason"] == "non_total_dropped_conjunct:o27"
    assert "o27[t]:bv[24]" in h_nt["formula"]

    # 3. Single-atom non-total unsigned relation (`o27 < i1`, UNSAT when i1 == 0) MUST skip projection
    sp_underflow = (
        "always ( (o27[t]:bv[24] < i1[t]:bv[24]) "
        "&& ((i1[t]:bv[24] != { 0 }:bv[24]) -> (o26[t]:bv[24] = { 7 }:bv[24])) )."
    )
    h_uf = trf.build_holds_formula(sp_underflow, unit, projected=True)
    assert h_uf["ok"] is True
    assert h_uf["projection_used"] is False
    assert h_uf["projection_skip_reason"] == "non_total_dropped_conjunct:o27"

    # 4. Real Tau builtins (including complementary 2-arm 384-bit o3) ARE provably total -> projected!
    sp_builtins = (
        "always ( o7[t]:bv[16] = { 1 }:bv[16] && o6[t]:bv[16] = i10[t]:bv[16] "
        "&& (o2[t]:bv[24] = 0 && i2[t]:bv[24] < i1[t]:bv[24] || o2[t]:bv[24] = { 1 }:bv[24] && i2[t]:bv[24] !< i1[t]:bv[24]) "
        "&& (o3[t]:bv[16] = 0 && i4[t]:bv[384] = i3[t]:bv[384] || o3[t]:bv[16] = { 1 }:bv[16] && i4[t]:bv[384] != i3[t]:bv[384]) "
        "&& (o4[t]:bv[24] = 0 && i1[t]:bv[24] = 0 || i1[t]:bv[24] != 0 && o4[t]:bv[24] = { 1 }:bv[24]) "
        "&& o1[t]:bv[24] = i1[t]:bv[24] && o26[t]:bv[24] = { 7 }:bv[24] )."
    )
    h_ok = trf.build_holds_formula(sp_builtins, unit, projected=True)
    assert h_ok["ok"] is True
    assert h_ok["projection_used"] is True
    assert h_ok["projection_skip_reason"] is None
    assert "o3[t]" not in h_ok["formula"]
    assert "o26[t]" in h_ok["formula"]


def test_contiguous_sidecar_watermark_and_fail_closed_gettxstatus(tmp_path):
    store = RuleViewStore(str(tmp_path / "wm.rule_view.db"))
    r0 = ClauseRegistry()
    r1 = ClauseRegistry({(ALICE, 5): "o5[t]:bv[24] = { 1 }:bv[24]"})

    assert store.record_block_observation(
        block_hash="11" * 32,
        block_number=1,
        parent_hash="00" * 32,
        observation={
            "tx_outcomes": [],
            "clause_deltas": [{"acceptor_pubkey": ALICE, "target_stream": 5, "action": "set", "prev_body": None, "new_body": "o5[t]:bv[24] = { 1 }:bv[24]"}],
            "prev_clause_root": r0.root().hex(),
            "post_clause_root": r1.root().hex(),
        },
    )
    # Block 2 fails to write!
    store.set_fault_hook(lambda _op: (_ for _ in ()).throw(sqlite3.OperationalError("disk full")))
    assert not store.record_block_observation(
        block_hash="22" * 32,
        block_number=2,
        parent_hash="11" * 32,
        observation={"tx_outcomes": [], "clause_deltas": [], "prev_clause_root": r1.root().hex(), "post_clause_root": r1.root().hex()},
    )
    # Fault clears, Block 3 arrives BEFORE recovery runs -> watermark MUST NOT jump past gap at 2!
    store.set_fault_hook(None)
    assert store.record_block_observation(
        block_hash="33" * 32,
        block_number=3,
        parent_hash="22" * 32,
        observation={"tx_outcomes": [], "clause_deltas": [], "prev_clause_root": r1.root().hex(), "post_clause_root": r1.root().hex()},
    )
    st = store.get_sync_status(canonical_head_height=3)
    assert st["synced_height"] == 1
    assert st["dirty_from_height"] == 2
    assert st["lagging"] is True
    assert st["missing_height_range"] == [2, 3]

    # Historical clause read at height 2 MUST fail closed with `sidecar_catching_up`!
    canon = {0: "00" * 32, 1: "11" * 32, 2: "22" * 32, 3: "33" * 32}
    live_rows = [{"acceptor_pubkey": ALICE, "target_stream": 5, "clause_body": "o5[t]:bv[24] = { 1 }:bv[24]"}]
    h2 = store.fold_verified_clauses_at_height(
        target_height=2,
        tip_height=3,
        canonical_hashes_by_height=canon,
        live_tip_clause_rows=live_rows,
        account=ALICE,
    )
    assert h2["clauses_status"] == "sidecar_catching_up"
    assert h2["clauses"] is None
    assert h2["missing_height_range"] == [2, 3]

    # `gettxstatus` for a tx confirmed in missing height 2 MUST fail closed!
    svc = tau_rule_view.service()
    old_store = svc._store
    svc.bind_store(store)
    try:
        out = gettxstatus._rule_outcome_fields("ab" * 32, "22" * 32, block_number=2, head_number=3)
        assert out["complete"] is False
        assert out["outcomes_status"] == "sidecar_catching_up"
        assert out["apply_outcome"] == "sidecar_catching_up"
        assert out["missing_height_range"] == [2, 3]
    finally:
        svc.bind_store(old_store)
        store.close()


def test_clause_snapshot_checkpointed_fold_and_indexed_account_seek(tmp_path):
    store = RuleViewStore(str(tmp_path / "snap.rule_view.db"), snapshot_stride=4)
    canon = {0: "00" * 32}
    reg = ClauseRegistry()
    expected_at_h = {}
    for h in range(1, 13):
        bh = f"{h:064x}"
        canon[h] = bh
        acc = ALICE if h % 2 == 1 else BOB
        body = f"o5[t]:bv[24] = {{ {h} }}:bv[24]"
        prev_root = reg.root().hex()
        prev_body = reg.get((acc, 5))
        reg[(acc, 5)] = body
        post_root = reg.root().hex()
        assert store.record_block_observation(
            block_hash=bh,
            block_number=h,
            parent_hash=canon[h - 1],
            observation={
                "tx_outcomes": [],
                "clause_deltas": [
                    {
                        "acceptor_pubkey": acc,
                        "target_stream": 5,
                        "action": "set" if prev_body is None else "updated",
                        "prev_body": prev_body,
                        "new_body": body,
                        "tx_hash": f"aa{h:062x}",
                    }
                ],
                "prev_clause_root": prev_root,
                "post_clause_root": post_root,
            },
        )
        expected_at_h[h] = (dict(reg.items()), post_root)

    live_rows = [
        {"acceptor_pubkey": acc, "target_stream": stream, "clause_body": body}
        for (acc, stream), body in expected_at_h[12][0].items()
    ]
    # Checkpointed fold at height 6 uses snapshot at height 4 and folds <= 4 deltas!
    res_h6 = store.fold_verified_clauses_at_height(
        target_height=6,
        tip_height=12,
        canonical_hashes_by_height=canon,
        live_tip_clause_rows=live_rows,
    )
    assert res_h6["clauses_status"] == "verified_against_tip_root"
    assert res_h6["fold_mode"] == "checkpointed_k256"
    assert res_h6["snapshot_height_used"] == 4
    assert res_h6["deltas_folded"] <= 4
    assert res_h6["clauses"] == expected_at_h[6][0]
    assert res_h6["clause_root_at_height"] == expected_at_h[6][1]

    # Indexed per-account seek matches exact state at height 6!
    idx_alice = store.lookup_account_clauses_indexed(
        account=ALICE, target_height=6, canonical_hashes_by_height=canon
    )
    assert idx_alice == {(ALICE, 5): "o5[t]:bv[24] = { 5 }:bv[24]"}
    idx_bob = store.lookup_account_clauses_indexed(
        account=BOB, target_height=6, canonical_hashes_by_height=canon
    )
    assert idx_bob == {(BOB, 5): "o5[t]:bv[24] = { 6 }:bv[24]"}
    store.close()


def test_capacity_one_coalescing_tip_queue_bounds_burst(tmp_path):
    svc = tau_rule_view.RuleViewService(store=RuleViewStore(str(tmp_path / "burst.db")), base_pool_size=0)
    computed_hashes = []
    try:
        svc.set_tip_worker_paused(True)

        def _fake_compute(db_mod, cs_mod, block_hash, cache_key):
            computed_hashes.append(block_hash)
            return {"chain": {"classification_state": "complete"}}

        svc._compute_and_cache_bg = _fake_compute
        fake_db = SimpleNamespace(committed_anchor=lambda rows=False: {"journal_head": "jh"})
        fake_cs = SimpleNamespace(_rebuild_depth=0)

        # Burst 5 back-to-back rule-changing blocks while worker is busy/paused!
        for h in range(1, 6):
            svc._schedule_tip_background(
                block_hash=f"{h:064x}",
                block_number=h,
                db_mod=fake_db,
                chain_state_mod=fake_cs,
            )

        stats_during = svc.coalescing_stats()
        assert stats_during["max_queue_depth"] == 1
        assert stats_during["current_queue_depth"] == 1
        assert stats_during["coalesced_superseded_count"] == 4

        # Unpause -> completes latest tip (#5) in ONE coalesced pass (not 5x)!
        svc.set_tip_worker_paused(False)
        assert svc.wait_tip_worker_idle(timeout=5.0)
        stats_after = svc.coalescing_stats()
        assert stats_after["max_queue_depth"] == 1
        assert stats_after["completed_tip_passes"] == 1
        assert computed_hashes == [f"{5:064x}"]
        assert stats_after["last_classified_height"] == 5
    finally:
        svc.close()
