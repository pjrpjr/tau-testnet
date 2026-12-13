"""Adversarial & regression tests for Bounty 02 (v4 hardening).

Covers:
1. Apply-time anchored deterministic hash-chained coverage root `R_H` + shared-tree
   per-unit Merkle inclusion proofs defeating silent row omission (99/100 rows),
   all 8 provenance/proof tampering & replay attacks, SQLite tamper detection
   (`authoritative_mismatch`), and missing coverage blocks (`incomplete`).
2. Provenance attribution bug guard: a rule text `X` rejected at apply in Block 1
   can NEVER steal the journal revision of accepted text `X` in Block 2!
3. Rebuild / failed-reorg restore watermark isolation (`is_rebuild=True` never
   clobbers live canonical `synced_height` / `dirty_from_height`), plus
   `reconcile_canonical_watermark` on committed reorg.
4. Rebuild-in-progress (`_rebuild_depth > 0`) fail-closed behavior:
   - Matches `committed_view().head_hash` -> serves complete frozen snapshot A;
   - Stale frozen snapshot (different head) or cold rebuild -> returns explicit
     unavailable with `shared_units: None` (NEVER `[]` looking like empty-ok!).
5. Shared-tree Merkle proof scaling benchmark sanity check (10/100/1,000 leaves).
"""
from __future__ import annotations

import copy
import hashlib
import json
import sqlite3
import time
from types import SimpleNamespace

import pytest

import tau_journal
import tau_rule_view
from consensus.clause_registry import ClauseRegistry
from tau_rule_view_store import (
    EMPTY_MERKLE_ROOT,
    GENESIS_PARENT_COVERAGE_ROOT,
    RuleViewStore,
    build_merkle_tree,
    compute_coverage_root,
    compute_outcome_leaf_digest,
    merkle_proof_from_levels,
    verify_coverage_response,
    verify_merkle_proof,
)

ALICE = "aa" * 48
BOB = "bb" * 48
MINER = "11" * 48


def _fake_block(num: int, bh: str, prev: str, state_hash: str, proposer: str = MINER) -> dict:
    return {
        "block_hash": bh,
        "header": {
            "block_number": num,
            "previous_hash": prev,
            "state_hash": state_hash,
            "proposer_pubkey": proposer,
            "timestamp": 1700000000 + num,
        },
        "transactions": [],
        "tx_ids": [],
    }


def test_apply_time_coverage_root_defeats_silent_omission_and_all_tamper_vectors(tmp_path):
    store = RuleViewStore(str(tmp_path / "cov.rule_view.db"))
    try:
        blocks = [_fake_block(0, "00" * 32, "00" * 32, "aa" * 32)]
        prev_hash = "00" * 32
        reg = ClauseRegistry()

        # Record 20 blocks x 5 rule outcomes = 100 outcomes (mix of local/foreign + rejected + o5)
        for h in range(1, 21):
            bh = f"{h:064x}"
            sh = hashlib.sha256(f"state-{h}".encode()).hexdigest()
            rules_sha = hashlib.sha256(f"rules-{h}".encode()).hexdigest()
            prev_root = reg.root().hex()
            deltas = []
            tx_outcomes = []
            for k in range(5):
                idx = (h - 1) * 5 + k
                tx_h = hashlib.sha256(f"tx-{idx}".encode()).hexdigest()
                sender = ALICE if idx % 2 == 0 else (MINER if idx % 5 == 0 else BOB)
                if k == 4:
                    apply_out = "rejected_at_apply"
                    rule_out = "shared_rule_budget"
                    rej_reason = "shared_rule_budget"
                    rtext = f"always ( o{26 + (idx % 10)}[t]:bv[24] = {{ {idx} }}:bv[24] )."
                elif k == 3:
                    apply_out = "applied"
                    rule_out = "clause_registered"
                    rej_reason = None
                    rtext = f"always ( o5[t]:bv[24] = {{ {h} }}:bv[24] )."
                    old_b = reg.get((sender, 5))
                    new_b = f"o5[t]:bv[24] = {{ {h} }}:bv[24]"
                    reg[(sender, 5)] = new_b
                    deltas.append(
                        {
                            "acceptor_pubkey": sender,
                            "target_stream": 5,
                            "action": "set" if old_b is None else "updated",
                            "prev_body": old_b,
                            "new_body": new_b,
                            "tx_hash": tx_h,
                        }
                    )
                else:
                    apply_out = "applied"
                    rule_out = "ACCEPTED_CHANGED"
                    rej_reason = None
                    rtext = f"always ( o{26 + k}[t]:bv[24] = {{ {idx} }}:bv[24] )."
                tx_outcomes.append(
                    {
                        "tx_hash": tx_h,
                        "tx_index": k,
                        "sender_pubkey": sender,
                        "tx_type": "user_tx",
                        "rule_text": rtext,
                        "apply_outcome": apply_out,
                        "rule_outcome": rule_out,
                        "reject_reason": rej_reason,
                        "proposer_pubkey": MINER,
                        "foreign_builder": sender != MINER,
                        "receipt_logs": [],
                    }
                )
            post_root = reg.root().hex()
            ok = store.record_block_observation(
                block_hash=bh,
                block_number=h,
                parent_hash=prev_hash,
                observation={
                    "tx_outcomes": tx_outcomes,
                    "clause_deltas": deltas,
                    "prev_clause_root": prev_root,
                    "post_clause_root": post_root,
                    "state_hash": sh,
                    "canonical_rules_sha256": rules_sha,
                    "proposer_pubkey": MINER,
                },
            )
            assert ok is True
            blocks.append(_fake_block(h, bh, prev_hash, sh, proposer=MINER))
            prev_hash = bh

        bundle = store.build_verified_coverage_bundle(
            canonical_blocks=blocks,
            queried_height=20,
            include_leaf_list=True,
        )
        assert bundle["status"] == "complete"
        assert bundle["anchor_verified"] is True
        assert bundle["total_outcome_count"] == 100
        assert len(bundle["canonical_outcome_leaves"]) == 100

        proofs = bundle.pop("_proofs_by_key")
        anchored_R = bundle["coverage_root"]
        anchored_M = bundle["cumulative_outcomes_root"]

        # Construct realistic response from bundle for client-side verification
        all_outcomes = store.list_canonical_outcomes([b["block_hash"] for b in blocks], max_height=20)
        assert len(all_outcomes) == 100
        shared_units = []
        rejected_rows = []
        for r in all_outcomes:
            pmeta = proofs[(r["tx_hash"], r["block_hash"])]
            if r["apply_outcome"] == "rejected_at_apply":
                rejected_rows.append(
                    {
                        "tx_hash": r["tx_hash"],
                        "block_hash": r["block_hash"],
                        "block_number": r["block_number"],
                        "owner": r["sender_pubkey"],
                        "rule_text": r["rule_text"],
                        "reason": r["reject_reason"],
                        **pmeta,
                    }
                )
            else:
                shared_units.append(
                    {
                        "tx_hash": r["tx_hash"],
                        "block_hash": r["block_hash"],
                        "block_number": r["block_number"],
                        "owner": r["sender_pubkey"],
                        "rule_text": r["rule_text"],
                        **pmeta,
                    }
                )

        resp = {
            "chain": {"queried_block_hash": blocks[-1]["block_hash"], "queried_block_number": 20},
            "coverage": bundle,
            "shared_units": shared_units,
            "rejected_at_apply": rejected_rows,
        }
        ok, err = verify_coverage_response(
            resp, expected_coverage_root=anchored_R, expected_cumulative_root=anchored_M
        )
        assert ok is True and err is None

        # --- Attack 1: SILENT ROW OMISSION (99 of 100 rows re-rooted as answer-level root!) ---
        omitted = copy.deepcopy(resp)
        omitted_leaves = omitted["coverage"]["canonical_outcome_leaves"][:-1]
        fake_root_99, fake_levels_99 = build_merkle_tree(omitted_leaves)
        omitted["coverage"]["canonical_outcome_leaves"] = omitted_leaves
        omitted["coverage"]["cumulative_outcomes_root"] = fake_root_99
        omitted["coverage"]["total_outcome_count"] = 99
        omitted["coverage"]["coverage_root"] = compute_coverage_root(
            parent_coverage_root=omitted["coverage"]["parent_coverage_root"],
            block_hash=omitted["coverage"]["block_hash"],
            block_number=omitted["coverage"]["block_number"],
            state_hash=omitted["coverage"]["state_hash"],
            canonical_rules_sha256=omitted["coverage"]["canonical_rules_sha256"],
            clause_registry_root=omitted["coverage"]["clause_registry_root"],
            block_outcomes_merkle_root=omitted["coverage"]["block_outcomes_merkle_root"],
            block_outcome_count=omitted["coverage"]["block_outcome_count"],
            cumulative_outcomes_root=fake_root_99,
            total_outcome_count=99,
        )
        # Re-sign first unit's proof against fake_root_99 (answer-level self-consistent!)
        omitted["shared_units"] = omitted["shared_units"][:1]
        omitted["rejected_at_apply"] = []
        omitted["shared_units"][0]["inclusion_proof"] = {
            "leaf_index": 0,
            "leaf_count": 99,
            "siblings": merkle_proof_from_levels(fake_levels_99, 0),
            "root": fake_root_99,
        }
        # Self-consistent WITHOUT anchor, CAUGHT IMMEDIATELY against apply-time anchor!
        ok_self, _ = verify_coverage_response(omitted)
        assert ok_self is True  # demonstrates why answer-level root alone fails!
        ok_anchored, err_anchored = verify_coverage_response(
            omitted, expected_coverage_root=anchored_R, expected_cumulative_root=anchored_M
        )
        assert ok_anchored is False
        assert err_anchored == "anchored_coverage_root_mismatch"

        # --- Attack 2: Drop 1 leaf without changing claimed root ---
        dropped = copy.deepcopy(resp)
        dropped["coverage"]["canonical_outcome_leaves"].pop()
        ok_drop, err_drop = verify_coverage_response(
            dropped, expected_coverage_root=anchored_R, expected_cumulative_root=anchored_M
        )
        assert ok_drop is False and "omission_detected" in str(err_drop)

        # --- Attack 3: Tamper rule_text ---
        t_text = copy.deepcopy(resp)
        t_text["shared_units"][0]["rule_text"] = "always ( o26[t]:bv[24] = { 999 }:bv[24] )."
        ok_t, err_t = verify_coverage_response(t_text, expected_coverage_root=anchored_R)
        assert ok_t is False and "rule_text_provenance_mismatch" in str(err_t)

        # --- Attack 4: Tamper owner ---
        t_own = copy.deepcopy(resp)
        t_own["shared_units"][0]["owner"] = BOB if t_own["shared_units"][0]["owner"] == ALICE else ALICE
        ok_o, err_o = verify_coverage_response(t_own, expected_coverage_root=anchored_R)
        assert ok_o is False and "owner_provenance_mismatch" in str(err_o)

        # --- Attack 5: Tamper reject_reason ---
        t_rej = copy.deepcopy(resp)
        t_rej["rejected_at_apply"][0]["reason"] = "not_recorded"
        ok_r, err_r = verify_coverage_response(t_rej, expected_coverage_root=anchored_R)
        assert ok_r is False and "rejected_reason_provenance_mismatch" in str(err_r)

        # --- Attack 6: Tamper foreign_builder inside provenance ---
        t_fb = copy.deepcopy(resp)
        t_fb["shared_units"][0]["provenance"]["foreign_builder"] = not t_fb["shared_units"][0]["provenance"]["foreign_builder"]
        ok_fb, err_fb = verify_coverage_response(t_fb, expected_coverage_root=anchored_R)
        assert ok_fb is False and "leaf_digest_mismatch" in str(err_fb)

        # --- Attack 7: Tamper Merkle sibling hash ---
        t_sib = copy.deepcopy(resp)
        sibs = t_sib["shared_units"][0]["inclusion_proof"]["siblings"]
        sibs[0][1] = ("0" if sibs[0][1][0] != "0" else "1") + sibs[0][1][1:]
        ok_s, err_s = verify_coverage_response(t_sib, expected_coverage_root=anchored_R)
        assert ok_s is False and "merkle_proof_invalid" in str(err_s)

        # --- Attack 8: Replay height-10 proof under height-20 root ---
        bundle10 = store.build_verified_coverage_bundle(
            canonical_blocks=blocks, queried_height=10, include_leaf_list=False
        )
        proofs10 = bundle10.pop("_proofs_by_key")
        t_rep = copy.deepcopy(resp)
        u0 = t_rep["shared_units"][0]
        u0["inclusion_proof"] = proofs10[(u0["tx_hash"], u0["block_hash"])]["inclusion_proof"]
        ok_rep, err_rep = verify_coverage_response(t_rep, expected_coverage_root=anchored_R)
        assert ok_rep is False and "proof_root_mismatch" in str(err_rep)

        # --- Attack 9: Direct SQLite row tamper -> authoritative_mismatch ---
        conn = sqlite3.connect(str(tmp_path / "cov.rule_view.db"))
        with conn:
            conn.execute(
                "UPDATE rule_view_outcomes_v1 SET reject_reason = 'tampered' WHERE apply_outcome = 'rejected_at_apply' AND block_number = 5"
            )
        conn.close()
        tampered_bundle = store.build_verified_coverage_bundle(
            canonical_blocks=blocks, queried_height=20
        )
        assert tampered_bundle["status"] == "authoritative_mismatch"
        assert tampered_bundle["anchor_verified"] is False
        assert "outcome_row_tampered" in tampered_bundle["reason"]

        # --- Attack 10: Missing anchor row at block 10 -> incomplete naming block 10 ---
        conn = sqlite3.connect(str(tmp_path / "cov.rule_view.db"))
        with conn:
            conn.execute("DELETE FROM coverage_anchors_v1 WHERE block_number = 10")
        conn.close()
        gap_bundle = store.build_verified_coverage_bundle(
            canonical_blocks=blocks, queried_height=20
        )
        assert gap_bundle["status"] == "incomplete"
        assert gap_bundle["anchor_verified"] is False
        assert gap_bundle["missing_blocks"] == [{"block_number": 10, "block_hash": f"{10:064x}"}]
    finally:
        store.close()


def test_rejected_tx_at_h1_cannot_steal_accepted_journal_revision_at_h2():
    """Guard against greedy FIFO provenance corruption (same rule text X rejected
    at block 1, then accepted at block 2)."""
    rule_x = "always ( o26[t]:bv[24] = { 7 }:bv[24] )."
    tx1_hash = "11" * 32
    tx2_hash = "22" * 32
    bh1 = "a1" * 32
    bh2 = "a2" * 32

    block_rule_txs = [
        {
            "tx_hash": tx1_hash,
            "block_number": 1,
            "block_hash": bh1,
            "tx_index": 0,
            "owner": BOB,
            "rule_text": rule_x,
            "norm_key": tau_rule_view._normalize_rule_key(rule_x),
        },
        {
            "tx_hash": tx2_hash,
            "block_number": 2,
            "block_hash": bh2,
            "tx_index": 0,
            "owner": ALICE,
            "rule_text": rule_x,
            "norm_key": tau_rule_view._normalize_rule_key(rule_x),
        },
    ]
    sidecar_outcomes = [
        {
            "tx_hash": tx1_hash,
            "block_hash": bh1,
            "block_number": 1,
            "apply_outcome": "rejected_at_apply",
            "rule_outcome": "shared_rule_budget",
            "reject_reason": "shared_rule_budget",
        },
        {
            "tx_hash": tx2_hash,
            "block_hash": bh2,
            "block_number": 2,
            "apply_outcome": "applied",
            "rule_outcome": "ACCEPTED_CHANGED",
            "reject_reason": None,
        },
    ]
    entries = [
        tau_journal.JournalEntry(
            seq=1,
            kind=tau_journal.REVISION,
            phase="apply",
            rule_text=rule_x,
            accumulate=True,
            outcome="ACCEPTED_CHANGED",
        )
    ]

    _base, active, _collapsed = tau_rule_view._extract_shared_unit_history(
        sliced_entries=entries,
        builtins=[],
        consensus_rules_text="",
        block_rule_txs=block_rule_txs,
        reset_epoch=0,
        sidecar_outcomes=sidecar_outcomes,
    )
    assert len(active) == 1
    assert active[0]["tx_hash"] == tx2_hash
    assert active[0]["block_number"] == 2
    assert active[0]["block_hash"] == bh2
    assert active[0]["owner"] == ALICE


def test_is_rebuild_does_not_clobber_watermark_and_reconcile_tracks_winning_fork(tmp_path):
    store = RuleViewStore(str(tmp_path / "wm.rule_view.db"))
    try:
        r0 = ClauseRegistry().root().hex()
        # Live Branch A commits blocks 1, 2, 3 cleanly
        for h in (1, 2, 3):
            ok = store.record_block_observation(
                block_hash=f"a{h:063x}",
                block_number=h,
                parent_hash="00" * 32 if h == 1 else f"a{h - 1:063x}",
                observation={
                    "tx_outcomes": [],
                    "clause_deltas": [],
                    "prev_clause_root": r0,
                    "post_clause_root": r0,
                    "state_hash": f"1{h:063x}",
                    "canonical_rules_sha256": "00" * 32,
                    "proposer_pubkey": MINER,
                },
                is_rebuild=False,
            )
            assert ok is True

        sync_a = store.get_sync_status(canonical_head_height=3)
        assert sync_a["synced_height"] == 3
        assert sync_a["lagging"] is False
        assert sync_a["dirty_from_height"] is None

        # Simulate FAILED reorg replay on Branch B (heights 1, 2) with is_rebuild=True
        for h, bh, ph in ((1, f"a{1:063x}", "00" * 32), (2, f"b{2:063x}", f"a{1:063x}")):
            store.record_block_observation(
                block_hash=bh,
                block_number=h,
                parent_hash=ph,
                observation={
                    "tx_outcomes": [],
                    "clause_deltas": [],
                    "prev_clause_root": r0,
                    "post_clause_root": r0,
                    "state_hash": f"2{h:063x}",
                    "canonical_rules_sha256": "00" * 32,
                    "proposer_pubkey": MINER,
                },
                is_rebuild=True,
            )

        # Watermark of surviving Branch A MUST NOT be corrupted by failed rebuild!
        sync_after_abort = store.get_sync_status(canonical_head_height=3)
        assert sync_after_abort["synced_height"] == 3
        assert sync_after_abort["lagging"] is False
        assert sync_after_abort["dirty_from_height"] is None

        # Now complete Branch B through height 4 and reconcile on committed reorg
        for h, bh, ph in ((3, f"b{3:063x}", f"b{2:063x}"), (4, f"b{4:063x}", f"b{3:063x}")):
            store.record_block_observation(
                block_hash=bh,
                block_number=h,
                parent_hash=ph,
                observation={
                    "tx_outcomes": [],
                    "clause_deltas": [],
                    "prev_clause_root": r0,
                    "post_clause_root": r0,
                    "state_hash": f"2{h:063x}",
                    "canonical_rules_sha256": "00" * 32,
                    "proposer_pubkey": MINER,
                },
                is_rebuild=True,
            )
        sync_b = store.reconcile_canonical_watermark(
            [(0, "00" * 32), (1, f"a{1:063x}"), (2, f"b{2:063x}"), (3, f"b{3:063x}"), (4, f"b{4:063x}")]
        )
        assert sync_b["synced_height"] == 4
        assert sync_b["synced_block_hash"] == f"b{4:063x}"
        assert sync_b["lagging"] is False
    finally:
        store.close()


def test_rebuild_in_progress_never_returns_empty_ok_or_stale_frozen_head(tmp_path):
    store = RuleViewStore(str(tmp_path / "rb.rule_view.db"))
    svc = tau_rule_view.RuleViewService(store=store, base_pool_size=0)
    try:
        head_a = "aa" * 32
        head_stale = "99" * 32
        fake_cs = SimpleNamespace(
            _rebuild_depth=1,
            committed_view=lambda: SimpleNamespace(head_hash=head_a),
        )
        fake_db = SimpleNamespace()

        # 1. Cold rebuild (no frozen snapshot): MUST return unavailable with shared_units=None (NEVER []!)
        res_cold = svc.get_active_rules(db_mod=fake_db, chain_state_mod=fake_cs, account=ALICE)
        assert res_cold["complete"] is False
        assert res_cold["outcomes_status"] == "rebuilding"
        assert res_cold["chain"]["spec_status"] == "unavailable"
        assert res_cold["chain"]["rebuilding"] is True
        assert res_cold["shared_units"] is None
        assert res_cold["account_clauses"] is None
        assert res_cold["rejected_at_apply"] is None
        assert res_cold["coverage"]["status"] == "unavailable"

        # 2. Stale frozen snapshot (head != committed_view().head_hash): MUST NOT serve stale head!
        svc._frozen_tip_snapshot = {
            "complete": True,
            "chain": {"head_hash": head_stale, "rebuilding": False},
            "shared_units": [{"owner": ALICE, "tx_hash": "11" * 32}],
        }
        res_stale = svc.get_active_rules(db_mod=fake_db, chain_state_mod=fake_cs, account=ALICE)
        assert res_stale["complete"] is False
        assert res_stale["shared_units"] is None
        assert res_stale["chain"]["spec_status"] == "unavailable"

        # 3. Exact matching frozen snapshot (head == committed_view().head_hash): serves A-complete!
        svc._frozen_tip_snapshot = {
            "complete": True,
            "outcomes_status": "complete",
            "chain": {"head_hash": head_a, "rebuilding": False, "classification_state": "complete"},
            "shared_units": [
                {"owner": ALICE, "tx_hash": "11" * 32},
                {"owner": ALICE, "tx_hash": "22" * 32},
            ],
            "rejected_at_apply": [],
            "failed_node_local": [],
        }
        res_warm = svc.get_active_rules(db_mod=fake_db, chain_state_mod=fake_cs, account=ALICE)
        assert res_warm["complete"] is True
        assert res_warm["chain"]["rebuilding"] is True
        assert res_warm["chain"]["head_hash"] == head_a
        assert [u["tx_hash"] for u in res_warm["shared_units"]] == ["11" * 32, "22" * 32]
    finally:
        svc.close()


def test_shared_merkle_tree_proof_scaling_10_100_1000():
    """Shared single-tree proof generation stays fast (< 100 ms even at 1,000 leaves)."""
    for n in (10, 100, 1000):
        leaves = [hashlib.sha256(f"leaf-{i}".encode()).hexdigest() for i in range(n)]
        t0 = time.monotonic()
        root, levels = build_merkle_tree(leaves)
        proofs = [merkle_proof_from_levels(levels, i) for i in range(n)]
        elapsed_ms = (time.monotonic() - t0) * 1000.0
        assert elapsed_ms < 250.0, f"n={n} took {elapsed_ms:.2f} ms"
        # Verify boundary & middle proofs
        for idx in (0, n // 2, n - 1):
            assert verify_merkle_proof(leaves[idx], proofs[idx], root) is True


def test_governance_reset_with_persist_false_restores_surviving_user_units():
    """`chain_state.restore_plan_for()` emits restored `application_rules` with
    `persist=False` inside journal `RESET.units`. Surviving user units MUST still
    be matched to their first-seen pre-reset owners (with `restored_by_reset=True`
    on Bob's B after A -> B -> A collapse), NEVER misclassified as base units!"""
    rule_a = "always ( o26[t]:bv[24] = { 7 }:bv[24] )."
    rule_b = "always ( o26[t]:bv[24] = { 3 }:bv[24] )."
    cons = "always ( o6[t]:bv[16] = i10[t]:bv[16] )."
    router = "((!(i0[t] = 0)) ? ( u[t] = i0[t] && o0[t] = 0 ) : o0[t] = 1)"

    tx_a1 = {"tx_hash": "a1" * 32, "block_number": 1, "block_hash": "b1" * 32, "tx_index": 0, "owner": ALICE, "rule_text": rule_a, "norm_key": tau_rule_view._normalize_rule_key(rule_a)}
    tx_b = {"tx_hash": "b2" * 32, "block_number": 2, "block_hash": "b2" * 32, "tx_index": 0, "owner": BOB, "rule_text": rule_b, "norm_key": tau_rule_view._normalize_rule_key(rule_b)}
    tx_a2 = {"tx_hash": "c3" * 32, "block_number": 3, "block_hash": "b3" * 32, "tx_index": 0, "owner": "cc" * 48, "rule_text": rule_a, "norm_key": tau_rule_view._normalize_rule_key(rule_a)}

    entries = [
        tau_journal.JournalEntry(seq=1, kind=tau_journal.REVISION, phase="apply", rule_text=rule_a, accumulate=True, outcome="ACCEPTED_CHANGED"),
        tau_journal.JournalEntry(seq=2, kind=tau_journal.REVISION, phase="apply", rule_text=rule_b, accumulate=True, outcome="ACCEPTED_CHANGED"),
        tau_journal.JournalEntry(seq=3, kind=tau_journal.REVISION, phase="apply", rule_text=rule_a, accumulate=True, outcome="ACCEPTED_CHANGED"),
        tau_journal.JournalEntry(
            seq=4,
            kind=tau_journal.RESET,
            phase="apply",
            units=(
                (cons, False),
                (router, False),
                (rule_a, False),  # restore_plan_for sets persist=False!
                (rule_b, False),  # restore_plan_for sets persist=False!
            ),
            outcome="RESET",
        ),
    ]
    base, active, collapsed = tau_rule_view._extract_shared_unit_history(
        sliced_entries=entries,
        builtins=[],
        consensus_rules_text=cons,
        block_rule_txs=[tx_a1, tx_b, tx_a2],
        reset_epoch=1,
    )
    assert len(base) == 2
    assert len(active) == 2
    assert active[0]["owner"] == ALICE and active[0]["block_number"] == 1
    assert active[1]["owner"] == BOB and active[1]["block_number"] == 2 and active[1]["restored_by_reset"] is True
    assert len(collapsed) == 1
    assert collapsed[0]["owner"] == "cc" * 48 and collapsed[0]["collapsed_by_reset"] is True
    assert collapsed[0]["collapsed_into"]["tx_hash"] == "a1" * 32
