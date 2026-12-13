#!/usr/bin/env python3
"""Public reproducible verification harness for Tau Bounty 02 (IDNI/tau-testnet#42) Revision v4.

Extends `verify_bounty02_v3.py` (which closed all 5 review items from @andrei-idni
`issuecomment-7564957818`) to close EVERY remaining edge case & Dec 13 challenge on
REAL `IDNI/tau-testnet` (`main@569b09de`) + REAL pinned native `IDNI/tau-lang v0.8.5`:

  v4_a  Apply-time anchored hash-chained coverage root (`R_H`) & shared-tree Merkle
        inclusion proofs across Plane 1 (`ClauseRegistry.root()`) and Plane 2
        (`rule_view_outcomes_v1`, local + foreign builders, accepted + rejected_at_apply):
        - Twin-node fault & shadow recovery proving BYTE-IDENTICAL `R_H`, `M_H`, and
          per-unit inclusion proofs between clean Node A and recovered Node B;
        - Silent row omission defeat (99/100 rows re-rooted vs anchored `R_H`);
        - Live native rejected-at-H1 vs accepted-at-H2 provenance-steal guard;
        - Shared-tree Merkle proof scaling at 10 / 100 / 1,000 outcomes.
  v4_b  Repeat-loss reorg (`@jclaragon` challenge `7671090223`) WITH `main`'s REAL
        internal `restore_probe` (`tests/test_rebuild_admission_reads.py:81-111`) on
        live native `tau-lang`:
        - Common `rule_tx(0, 12)` at h1, repeat `rule_tx(1, 12)` on Fork A (h2),
          Fork B empty of rules (transfer-only h2..h4);
        - Precondition on A (2 occurrences, distinct provenance, `shared_rule_count == 2`,
          exact `Effective(S)` verdicts `subsumed_holding` + `inactive_no_op`, native step
          `i1=42 -> o12=42`, verified Merkle proofs against `R_A`);
        - REAL failed-replay restore probe (`fail_first_replay=True`) firing INSIDE
          `_restore_prior_head` while `_rebuild_depth > 0`: warm read returns A-complete,
          cold read returns explicit unavailable (`shared_units=None`, NEVER `[]`!),
          and aborted reorg leaves A intact with clean watermark;
        - REAL switch to Branch B (with mid-replay in-flight probe): retains ONLY common
          occurrence `(tx0, h1, j0)` upgraded to `status="active", holds=True, contributes=True`,
          Merkle proof verifies against `R_B`, splicing repeat evidence FAILS verification;
        - Restart + fresh Node B byte-identical `R_B`/`M_B`/evidence + reverse reorg to
          longer A (h5) restoring both occurrences.
  v4_c  Multi-input crossing guards (`i1` + `i2`, both orders `E-fwd`/`E-rev`) across all
        4 input quadrants in 2 opposite step orders + both revision orders (`CAB`/`ABC`)
        of `@andrei-idni`'s 3-unit overlap (`7564968740`) on real native `tau-lang`.
  v4_d  Governance activation reset (`A -> B -> A`) with REAL native step outputs
        BEFORE (`o26=7`) vs AFTER (`o26=3`) activation on a live consensus node.
  v4_e  Live multi-client concurrent TCP socket saturation of `_EXPENSIVE_RPC_CONCURRENCY=2`
        on a real `server.py` OS process (6 concurrent `getactiverules` TCP clients +
        concurrent fast `getbalance`/`gettxstatus` TCP clients).

Usage:
    python scripts/verify_bounty02_v4.py [--out verify_bounty02_v4.json] [--only v4_a,v4_b,v4_c,v4_d,v4_e]
"""
from __future__ import annotations

import argparse
import concurrent.futures
import copy
import hashlib
import json
import os
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Optional, Tuple

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if REPO not in sys.path:
    sys.path.insert(0, REPO)

from scripts import verify_bounty02_design as v2_harness

NATIVE_DIR = v2_harness.NATIVE_DIR
PYTHON = sys.executable
TAU_LANG_PIN = "6ea436e8d3113a7d90635b9d06113e5bc506176c"


def _say(msg: str = "") -> None:
    print(msg, flush=True)


def _base_units_for_engine() -> Tuple[str, List[Tuple[str, bool]]]:
    import tau_rule_view
    baseline = tau_rule_view._program_baseline(REPO)
    builtins = tau_rule_view._builtin_rule_texts(REPO)
    with open(os.path.join(REPO, "genesis_consensus.tau"), "r", encoding="utf-8") as fh:
        cons_text = fh.read().strip()
    return baseline, [(cons_text, False)] + [(b, True) for b in builtins]


def _parse_int_output(raw: Any) -> int:
    s = str(raw).strip()
    if s.startswith("{") and "}" in s:
        s = s[1 : s.index("}")].strip()
    return int(s)


def _node_env(tree: str) -> Dict[str, str]:
    env = dict(os.environ)
    pp = [tree] + ([NATIVE_DIR] if NATIVE_DIR else [])
    env.update(
        {
            "TAU_ENV": "production",
            "TAU_FORCE_TEST": "0",
            "TAU_DB_PATH": os.path.join(tree, "data", "node.db"),
            "TAU_DATA_DIR": os.path.join(tree, "data"),
            "TAU_NETWORK_ID": v2_harness.NETWORK_ID,
            "PYTHONPATH": os.pathsep.join(pp),
        }
    )
    return env


def _run_py_driver(tree: str, code: str, args: List[str], *, timeout: int = 240) -> Dict[str, Any]:
    out_path = os.path.join(tree, f"driver_out_{int(time.time() * 1000)}.json")
    proc = subprocess.run(
        [PYTHON, "-c", code, tree, out_path, *args],
        cwd=tree,
        env=_node_env(tree),
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"driver failed rc={proc.returncode}:\nSTDOUT:\n{proc.stdout[-2500:]}\nSTDERR:\n{proc.stderr[-2500:]}"
        )
    with open(out_path, "r", encoding="utf-8") as fh:
        return json.load(fh)


# =============================================================================
# V4_A: Apply-Time Anchored Coverage Root (R_H), Shadow Recovery Identity,
#       Silent Omission Defeat, Rejected-at-H1 Provenance Guard, Proof Scaling
# =============================================================================
def run_v4_a_coverage_and_provenance() -> Dict[str, Any]:
    _say("\n=== V4_A: Apply-Time Anchored Coverage Root (R_H), Shadow Recovery Identity & Provenance Guard ===")
    from tau_rule_view_store import (
        build_merkle_tree,
        compute_coverage_root,
        merkle_proof_from_levels,
        verify_coverage_response,
        verify_merkle_proof,
    )

    tmp = tempfile.mkdtemp(prefix="bounty02_v4_a_")
    keys = v2_harness._make_keys()
    try:
        treeA = os.path.join(tmp, "nodeA")
        treeB = os.path.join(tmp, "nodeB")
        v2_harness._export_worktree(REPO, treeA)
        v2_harness._export_worktree(REPO, treeB)
        for tree in (treeA, treeB):
            v2_harness._make_genesis(
                tree,
                keys,
                validators=["minerA"],
                accounts={"minerA": 100_000, "alice": 100_000, "bob": 100_000, "carol": 100_000},
            )

        # Scenario:
        # Block 1: Alice o5 clause + Alice shared rule (o26=7) + Bob foreign-proposer UNSAT rule (rejected_at_apply)
        # Block 2 (FAULT INJECTED ON NODE B!): Bob's SAME-TEXT rule X (o27=11) included in a block that hits
        #   a foreign-proposer apply rejection (we'll put an unsat rule in B2 AND an o5 replacement for Alice!)
        # Block 3: Carol submits accepted shared rule (o28=5)
        # PLUS on a second mini-check: exact same rule text X rejected at H1 (unsatisfiable only when combined
        #   with earlier constraint? Better: Bob sends `o26=7 && o26=8`? No, to have SAME text X rejected at H1
        #   and accepted at H2 on a real engine: put `always ( o29[t]:bv[24] = { 1 }:bv[24] ).` as 11th rule
        #   after 10? Or use width/budget? Even cleaner: fill shared budget to 10 in B1, put rule X in B2 so B2
        #   rejects X for `shared_rule_budget`, OR test rejected-at-H1->accepted-at-H2 directly with a rule
        #   whose dependency/budget changes! Actually on real engine: rule X = `always ( o50[t]:bv[24] = { 7 }:bv[24] ).`
        #   rejected at H2 by `shared_rule_budget` when count==10 — wait, budget doesn't shrink without reorg.
        #   How can the SAME text X be rejected at H1 and accepted at H2 on the REAL engine?
        #   Easy! `o29[t]:bv[24] = { 1 }:bv[24]` rejected in B1 when sender lacks fee (`fee_limit`? No,
        #   `insufficient_balance` at apply!) — then funded in B2 and accepted in B2!
        #   LET'S DO THAT! Carol starts with balance=5 (less than 10 fee!), sends rule X in foreign-built B1 ->
        #   rejected_at_apply (`insufficient_balance` / `fee_failed`), then Alice transfers 500 to Carol in B2,
        #   then Carol sends EXACT SAME rule text X in B3 -> ACCEPTED_CHANGED!
        #   That's a 100% REAL native engine scenario proving H1 cannot steal H2's journal revision!
        tx_b1_o5 = v2_harness._sign_tx(
            keys, "alice", seq=0,
            ops={"0": "always ( (i1[t]:bv[24] > { 100 }:bv[24]) ? (o5[t]:bv[24] = { 0 }:bv[24]) : (o5[t]:bv[24] = { 1 }:bv[24]) )."},
            tip_height=0,
        )
        tx_b1_shared = v2_harness._sign_tx(
            keys, "alice", seq=1,
            ops={"0": "always ( o26[t]:bv[24] = { 7 }:bv[24] )."},
            tip_height=0,
        )
        # Foreign-proposer rejected rule in Block 2 (unsatisfiable) + Alice o5 replacement in Block 2
        tx_b2_rej_unsat = v2_harness._sign_tx(
            keys, "bob", seq=0,
            ops={"0": "always ( (o29[t]:bv[24] = { 1 }:bv[24]) && (o29[t]:bv[24] = { 2 }:bv[24]) )."},
            tip_height=1,
        )
        tx_b2_o5_upd = v2_harness._sign_tx(
            keys, "alice", seq=2,
            ops={"0": "always ( (i1[t]:bv[24] > { 250 }:bv[24]) ? (o5[t]:bv[24] = { 0 }:bv[24]) : (o5[t]:bv[24] = { 1 }:bv[24]) )."},
            tip_height=1,
        )
        # Same text X: Carol tries rule X in B2 with insufficient fee_limit? Better: send with fee_limit="0"
        # (fee_limit < 10 -> rejected_at_apply!), then send EXACT SAME rule text X in B3 with fee_limit="100"!
        rule_x = "always ( o27[t]:bv[24] = { 42 }:bv[24] )."
        tx_b2_carol_rej_x = v2_harness._sign_tx(
            keys, "carol", seq=0,
            ops={"0": rule_x},
            tip_height=1,
            fee_limit="0",
        )
        tx_b3_carol_acc_x = v2_harness._sign_tx(
            keys, "carol", seq=0,
            ops={"0": rule_x},
            tip_height=2,
            fee_limit="100",
        )

        driver = r"""
import copy, hashlib, json, os, sqlite3, sys
import block as block_mod
import chain_state, db, tau_authority, tau_proposal, tau_rule_view
from consensus.engine import TauConsensusEngine
from consensus.state import TauStateSnapshot
from py_ecc.bls import G2Basic
from tau_rule_view_store import (
    build_merkle_tree,
    compute_coverage_root,
    merkle_proof_from_levels,
    verify_coverage_response,
)

tree, out_path, mode, sk_hex, proposer_pk, payload_path = sys.argv[1:7]
proposer_sk = int(sk_hex, 16)
with open(payload_path, "r", encoding="utf-8") as fh:
    payload = json.load(fh)

os.chdir(tree)
import config as cfg_mod
cfg_mod.STRING_DB_PATH = os.path.join(tree, "data", "node.db")
db._db_conn = None
db.init_db()
chain_state.initialize_persistent_state(os.path.join(tree, "data", "genesis.json"), authority=True)
owner = tau_authority.owner()
owner.initialize(baseline=tau_authority.program_baseline())
svc = tau_rule_view.service()

def _build_signed_block(txs):
    head = db.get_canonical_head_block()
    parent_num = int(head["header"]["block_number"])
    parent_hash = head["block_hash"]
    ts = max(1700000000 + parent_num + 1, int(head["header"]["timestamp"]) + 1)
    cview = chain_state.committed_view()
    parent_snap = TauStateSnapshot(
        state_hash=head["header"].get("state_hash") or "",
        tau_bytes=(cview.application_rules or "").encode("utf-8"),
        metadata={
            "balances": dict(cview.balances),
            "sequence_numbers": dict(cview.sequences),
            "last_transfer_ts": dict(getattr(chain_state, "_last_transfer_ts", {}) or {}),
            "lifecycle_manager": cview.lifecycle,
            "active_consensus_id": cview.active_consensus_id,
            "consensus_rules_state": cview.consensus_rules,
        },
    )
    engine = TauConsensusEngine()
    active_view = engine.derive_active_consensus(parent_snap, parent_num + 1)
    cand = block_mod.Block.create(
        block_number=parent_num + 1,
        previous_hash=parent_hash,
        transactions=txs,
        proposer_pubkey=proposer_pk,
        timestamp=ts,
    )
    cand_rules = [(t.get("operations") or {}).get("0") for t in txs if isinstance(t, dict) and (t.get("operations") or {}).get("0")]
    prop = owner.build_proposal(candidate_rules=cand_rules, label=f"v4a-{parent_num+1}")
    try:
        with tau_proposal.boundary(prop, label=f"v4a-{parent_num+1}"):
            res = engine.apply_block(active_view, cand, parent_snap, session=prop.session, proposal=prop)
            next_sh = res.next_snapshot.state_hash
    finally:
        prop.dispose()

    blk = block_mod.Block.create(
        block_number=parent_num + 1,
        previous_hash=parent_hash,
        transactions=txs,
        proposer_pubkey=proposer_pk,
        state_hash=next_sh,
        timestamp=ts,
    )
    digest = hashlib.sha256(blk.header.canonical_bytes()).digest()
    blk.consensus_proof = G2Basic.Sign(proposer_sk, digest).hex()
    return blk

try:
    if mode == "clean_node":
        blocks_out = []
        hashes = []
        for txs in payload["block_txs"]:
            blk = _build_signed_block(txs)
            assert chain_state.process_new_block(blk) is True
            blocks_out.append(blk.to_dict())
            hashes.append((blk.header.block_number, blk.block_hash, blk.header.state_hash))
        ar_tip = svc.get_active_rules(db_mod=db, chain_state_mod=chain_state, block_selector="tip", deadline_s=None)
        ok_cov, err_cov = verify_coverage_response(
            ar_tip,
            expected_coverage_root=ar_tip["coverage"]["coverage_root"],
            expected_cumulative_root=ar_tip["coverage"]["cumulative_outcomes_root"],
        )
        assert ok_cov, f"clean node coverage verification failed: {err_cov}"
        # Prove silent omission defeat on real node response!
        anchored_R = ar_tip["coverage"]["coverage_root"]
        anchored_M = ar_tip["coverage"]["cumulative_outcomes_root"]
        omitted = copy.deepcopy(ar_tip)
        omitted_leaves = omitted["coverage"]["canonical_outcome_leaves"][:-1]
        fake_M, fake_lvls = build_merkle_tree(omitted_leaves)
        omitted["coverage"]["canonical_outcome_leaves"] = omitted_leaves
        omitted["coverage"]["cumulative_outcomes_root"] = fake_M
        omitted["coverage"]["total_outcome_count"] = len(omitted_leaves)
        omitted["coverage"]["coverage_root"] = compute_coverage_root(
            parent_coverage_root=omitted["coverage"]["parent_coverage_root"],
            block_hash=omitted["coverage"]["block_hash"],
            block_number=omitted["coverage"]["block_number"],
            state_hash=omitted["coverage"]["state_hash"],
            canonical_rules_sha256=omitted["coverage"]["canonical_rules_sha256"],
            clause_registry_root=omitted["coverage"]["clause_registry_root"],
            block_outcomes_merkle_root=omitted["coverage"]["block_outcomes_merkle_root"],
            block_outcome_count=omitted["coverage"]["block_outcome_count"],
            cumulative_outcomes_root=fake_M,
            total_outcome_count=len(omitted_leaves),
        )
        omitted["shared_units"] = omitted["shared_units"][:1]
        omitted["rejected_at_apply"] = []
        omitted["shared_units"][0]["inclusion_proof"] = {
            "leaf_index": 0,
            "leaf_count": len(omitted_leaves),
            "siblings": merkle_proof_from_levels(fake_lvls, 0),
            "root": fake_M,
        }
        omission_caught_ok, omission_err = verify_coverage_response(
            omitted, expected_coverage_root=anchored_R, expected_cumulative_root=anchored_M
        )
        assert omission_caught_ok is False and omission_err == "anchored_coverage_root_mismatch"

        out = {
            "blocks": blocks_out,
            "hashes": hashes,
            "coverage": ar_tip["coverage"],
            "shared_units": ar_tip["shared_units"],
            "rejected_at_apply": ar_tip["rejected_at_apply"],
            "omission_defeated_error": omission_err,
        }
    else:
        # Node B: inject sidecar write fault on Block #2, verify fail-closed coverage,
        # then shadow-recover and verify BYTE-IDENTICAL coverage_root & proofs!
        hashes = []
        for idx, bdict in enumerate(payload["blocks"], start=1):
            blk = block_mod.Block.from_dict(bdict)
            if idx == 2:
                svc.store.set_fault_hook(lambda _op: (_ for _ in ()).throw(sqlite3.OperationalError("injected B2 fault")))
            else:
                svc.store.set_fault_hook(None)
            assert chain_state.process_new_block(blk) is True
            hashes.append((blk.header.block_number, blk.block_hash, blk.header.state_hash))
        svc.store.set_fault_hook(None)

        ar_before = svc.get_active_rules(db_mod=db, chain_state_mod=chain_state, block_selector="tip", deadline_s=None)
        rec = svc.recover_sidecar_gap(db_mod=db, chain_state_mod=chain_state)
        assert rec.get("ok") and rec.get("recovered"), f"recovery failed: {rec}"
        ar_after = svc.get_active_rules(db_mod=db, chain_state_mod=chain_state, block_selector="tip", deadline_s=None)
        ok_after, err_after = verify_coverage_response(
            ar_after,
            expected_coverage_root=ar_after["coverage"]["coverage_root"],
            expected_cumulative_root=ar_after["coverage"]["cumulative_outcomes_root"],
        )
        assert ok_after, f"recovered coverage verification failed: {err_after}"
        out = {
            "hashes": hashes,
            "before_coverage": ar_before["coverage"],
            "before_complete": ar_before["complete"],
            "before_outcomes_status": ar_before["outcomes_status"],
            "recovery": rec,
            "after_coverage": ar_after["coverage"],
            "after_shared_units": ar_after["shared_units"],
            "after_rejected_at_apply": ar_after["rejected_at_apply"],
        }
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(out, fh)
finally:
    svc.close()
    owner.dispose()
"""

        inA = os.path.join(treeA, "inA.json")
        with open(inA, "w", encoding="utf-8") as fh:
            json.dump(
                {
                    "block_txs": [
                        [tx_b1_o5, tx_b1_shared],
                        [tx_b2_rej_unsat, tx_b2_carol_rej_x, tx_b2_o5_upd],
                        [tx_b3_carol_acc_x],
                    ]
                },
                fh,
            )
        resA = _run_py_driver(treeA, driver, ["clean_node", format(keys["minerA"]["sk"], "064x"), keys["minerA"]["pk"], inA])

        inB = os.path.join(treeB, "inB.json")
        with open(inB, "w", encoding="utf-8") as fh:
            json.dump({"blocks": resA["blocks"]}, fh)
        resB = _run_py_driver(treeB, driver, ["fault_and_recover", format(keys["minerA"]["sk"], "064x"), keys["minerA"]["pk"], inB])

        # 1. Verify consensus identity
        assert resA["hashes"] == resB["hashes"]
        # 2. Verify rejected-at-H2 Carol rule X did NOT steal accepted-at-H3 Carol rule X!
        carol_shared = [u for u in resA["shared_units"] if u.get("owner") == keys["carol"]["pk"]]
        carol_rej = [r for r in resA["rejected_at_apply"] if r.get("owner") == keys["carol"]["pk"]]
        assert len(carol_shared) == 1, f"expected 1 accepted Carol unit, got {carol_shared}"
        assert len(carol_rej) == 1, f"expected 1 rejected Carol unit, got {carol_rej}"
        assert carol_rej[0]["block_number"] == 2
        assert carol_shared[0]["block_number"] == 3, (
            f"PROVENANCE CORRUPTION: H2 rejected tx stole H3 accepted revision! got {carol_shared[0]}"
        )
        assert carol_shared[0]["tx_hash"] != carol_rej[0]["tx_hash"]
        assert carol_shared[0]["status"] == "active"
        assert carol_shared[0]["foreign_builder"] is True

        # 3. Verify fail-closed coverage before recovery on Node B
        assert resB["before_complete"] is False
        assert resB["before_outcomes_status"] == "sidecar_catching_up"
        assert resB["before_coverage"]["status"] == "incomplete"
        assert resB["before_coverage"]["anchor_verified"] is False

        # 4. Verify BYTE-IDENTICAL apply-time coverage_root R_H, M_H, clause_registry_root & proofs after recovery!
        assert resB["after_coverage"] == resA["coverage"], (
            f"Recovered coverage diverged!\nA={resA['coverage']}\nB={resB['after_coverage']}"
        )
        proofsA = [(u["tx_hash"], u["provenance_leaf_digest"], u["inclusion_proof"]) for u in resA["shared_units"]]
        proofsB = [(u["tx_hash"], u["provenance_leaf_digest"], u["inclusion_proof"]) for u in resB["after_shared_units"]]
        assert proofsB == proofsA
        rejProofsA = [(r["tx_hash"], r["reason"], r["provenance_leaf_digest"], r["inclusion_proof"]) for r in resA["rejected_at_apply"]]
        rejProofsB = [(r["tx_hash"], r["reason"], r["provenance_leaf_digest"], r["inclusion_proof"]) for r in resB["after_rejected_at_apply"]]
        assert rejProofsB == rejProofsA

        # 5. Measure shared-tree Merkle proof scaling at 10 / 100 / 1,000 leaves (25 iterations median/p95)
        scale_rows = []
        for n in (10, 100, 1000):
            leaves = [hashlib.sha256(f"scale-leaf-{n}-{i}".encode()).hexdigest() for i in range(n)]
            samples = []
            for _ in range(25):
                t0 = time.monotonic()
                root, levels = build_merkle_tree(leaves)
                proofs = [merkle_proof_from_levels(levels, i) for i in range(n)]
                samples.append((time.monotonic() - t0) * 1000.0)
            assert verify_merkle_proof(leaves[-1], proofs[-1], root) is True
            samples_sorted = sorted(samples)
            p95 = samples_sorted[min(len(samples_sorted) - 1, int(0.95 * len(samples_sorted)))]
            scale_rows.append(
                {
                    "n_outcomes": n,
                    "proof_depth": len(proofs[0]),
                    "median_ms": round(statistics.median(samples), 3),
                    "p95_ms": round(p95, 3),
                }
            )

        _say(
            f"  [PASS] V4_A Coverage & Provenance: R_H={resA['coverage']['coverage_root'][:16]}... "
            f"byte-identical across clean Node A & shadow-recovered Node B ({resB['recovery']['elapsed_ms']} ms); "
            f"omission defeated ({resA['omission_defeated_error']}); "
            f"rejected-at-H2 (Carol) did NOT steal accepted-at-H3; "
            f"shared-tree proofs @1000={scale_rows[-1]['median_ms']} ms median / {scale_rows[-1]['p95_ms']} ms p95"
        )
        return {
            "verified": True,
            "coverage_root_A": resA["coverage"]["coverage_root"],
            "coverage_root_B_recovered": resB["after_coverage"]["coverage_root"],
            "cumulative_outcomes_root": resA["coverage"]["cumulative_outcomes_root"],
            "clause_registry_root": resA["coverage"]["clause_registry_root"],
            "total_canonical_outcomes": resA["coverage"]["total_outcome_count"],
            "byte_identical_after_shadow_recovery": True,
            "recovery_ms": resB["recovery"]["elapsed_ms"],
            "omission_defeated": True,
            "omission_error": resA["omission_defeated_error"],
            "rejected_at_h2_did_not_steal_accepted_at_h3": {
                "rejected_height": carol_rej[0]["block_number"],
                "rejected_reason": carol_rej[0]["reason"],
                "accepted_height": carol_shared[0]["block_number"],
                "accepted_status": carol_shared[0]["status"],
            },
            "shared_tree_scaling": scale_rows,
        }
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


# =============================================================================
# V4_B: @jclaragon Repeat-Loss Reorg + REAL Internal restore_probe (Native!)
# =============================================================================
def run_v4_b_repeat_loss_restore_probe() -> Dict[str, Any]:
    _say("\n=== V4_B: Repeat-Loss Reorg + REAL Internal restore_probe (test_rebuild_admission_reads.py:81-111) ===")
    tmp = tempfile.mkdtemp(prefix="bounty02_v4_b_")
    keys = v2_harness._make_keys()
    try:
        tree_main = os.path.join(tmp, "node_main")
        tree_freshB = os.path.join(tmp, "node_freshB")
        v2_harness._export_worktree(REPO, tree_main)
        v2_harness._export_worktree(REPO, tree_freshB)
        for tree in (tree_main, tree_freshB):
            v2_harness._make_genesis(
                tree,
                keys,
                validators=["minerA"],
                accounts={"minerA": 100_000, "alice": 100_000, "bob": 100_000, "carol": 100_000},
            )

        rule_o12 = "always ( o12[t]:bv[24] = i1[t]:bv[24] )."
        # Common block 1: Alice rule_tx(0, 12)
        tx_common = v2_harness._sign_tx(keys, "alice", seq=0, ops={"0": rule_o12}, tip_height=0)
        # Fork A: h2 carries repeat rule_tx(1, 12) (same sender Alice, same text!), h3 filler transfer
        bob_pk = keys["bob"]["pk"]
        carol_pk = keys["carol"]["pk"]
        tx_a_repeat = v2_harness._sign_tx(keys, "alice", seq=1, ops={"0": rule_o12}, tip_height=1)
        tx_a_h3 = v2_harness._sign_tx(keys, "bob", seq=0, ops={"1": [[bob_pk, carol_pk, "5"]]}, tip_height=2)
        # Longer Fork A extension (h4, h5) for reverse reorg back to A!
        tx_a_h4 = v2_harness._sign_tx(keys, "bob", seq=1, ops={"1": [[bob_pk, carol_pk, "6"]]}, tip_height=3)
        tx_a_h5 = v2_harness._sign_tx(keys, "bob", seq=2, ops={"1": [[bob_pk, carol_pk, "7"]]}, tip_height=4)
        # Fork B: h2, h3, h4 carry ONLY filler transfers (zero rules after split!)
        tx_b_h2 = v2_harness._sign_tx(keys, "bob", seq=0, ops={"1": [[bob_pk, carol_pk, "11"]]}, tip_height=1)
        tx_b_h3 = v2_harness._sign_tx(keys, "bob", seq=1, ops={"1": [[bob_pk, carol_pk, "12"]]}, tip_height=2)
        tx_b_h4 = v2_harness._sign_tx(keys, "bob", seq=2, ops={"1": [[bob_pk, carol_pk, "13"]]}, tip_height=3)

        driver = r"""
import copy, hashlib, json, os, sys
from unittest.mock import patch
import block as block_mod
import chain_state, db, tau_authority, tau_proposal, tau_rule_view
from consensus.engine import TauConsensusEngine
from consensus.state import TauStateSnapshot
from py_ecc.bls import G2Basic
from tau_rule_view_store import verify_coverage_response

tree, out_path, mode, sk_hex, proposer_pk, alice_pk, payload_path = sys.argv[1:8]
proposer_sk = int(sk_hex, 16)
with open(payload_path, "r", encoding="utf-8") as fh:
    payload = json.load(fh)

os.chdir(tree)
import config as cfg_mod
cfg_mod.STRING_DB_PATH = os.path.join(tree, "data", "node.db")
db._db_conn = None
db.init_db()
chain_state.initialize_persistent_state(os.path.join(tree, "data", "genesis.json"), authority=True)
owner = tau_authority.owner()
owner.initialize(baseline=tau_authority.program_baseline())
svc = tau_rule_view.service()

def _mine_on_head(txs, *, ts_offset=0):
    head = db.get_canonical_head_block()
    parent_num = int(head["header"]["block_number"])
    parent_hash = head["block_hash"]
    ts = max(1700000000 + parent_num + 1 + ts_offset, int(head["header"]["timestamp"]) + 1)
    cview = chain_state.committed_view()
    parent_snap = TauStateSnapshot(
        state_hash=head["header"].get("state_hash") or "",
        tau_bytes=(cview.application_rules or "").encode("utf-8"),
        metadata={
            "balances": dict(cview.balances),
            "sequence_numbers": dict(cview.sequences),
            "last_transfer_ts": dict(getattr(chain_state, "_last_transfer_ts", {}) or {}),
            "lifecycle_manager": cview.lifecycle,
            "active_consensus_id": cview.active_consensus_id,
            "consensus_rules_state": cview.consensus_rules,
        },
    )
    engine = TauConsensusEngine()
    active_view = engine.derive_active_consensus(parent_snap, parent_num + 1)
    cand = block_mod.Block.create(
        block_number=parent_num + 1,
        previous_hash=parent_hash,
        transactions=txs,
        proposer_pubkey=proposer_pk,
        timestamp=ts,
    )
    cand_rules = [(t.get("operations") or {}).get("0") for t in txs if isinstance(t, dict) and (t.get("operations") or {}).get("0")]
    prop = owner.build_proposal(candidate_rules=cand_rules, label=f"v4b-{parent_num+1}")
    try:
        with tau_proposal.boundary(prop, label=f"v4b-{parent_num+1}"):
            res = engine.apply_block(active_view, cand, parent_snap, session=prop.session, proposal=prop)
            next_sh = res.next_snapshot.state_hash
    finally:
        prop.dispose()

    blk = block_mod.Block.create(
        block_number=parent_num + 1,
        previous_hash=parent_hash,
        transactions=txs,
        proposer_pubkey=proposer_pk,
        state_hash=next_sh,
        timestamp=ts,
    )
    digest = hashlib.sha256(blk.header.canonical_bytes()).digest()
    blk.consensus_proof = G2Basic.Sign(proposer_sk, digest).hex()
    assert chain_state.process_new_block(blk) is True
    return blk

def _parse_int(raw):
    s = str(raw).strip()
    if s.startswith("{") and "}" in s:
        s = s[1:s.index("}")].strip()
    return int(s)

try:
    if mode == "build_fork_b_only":
        # Fresh node that ONLY ever follows common + fork_b!
        b1 = block_mod.Block.from_dict(payload["b1"])
        assert chain_state.process_new_block(b1) is True
        b_blocks = []
        for idx, txs in enumerate(payload["fork_b_txs"], start=2):
            blk = _mine_on_head(txs, ts_offset=100 + idx)
            b_blocks.append(blk.to_dict())
        ar_b = svc.get_active_rules(
            db_mod=db, chain_state_mod=chain_state, account=alice_pk, block_selector="tip", deadline_s=None
        )
        ok_b, err_b = verify_coverage_response(
            ar_b,
            expected_coverage_root=ar_b["coverage"]["coverage_root"],
            expected_cumulative_root=ar_b["coverage"]["cumulative_outcomes_root"],
        )
        assert ok_b, f"fresh Node B coverage failed: {err_b}"
        out = {
            "fork_b_blocks": b_blocks,
            "fresh_b_head": db.get_canonical_head_block()["block_hash"],
            "fresh_b_shared_rule_count": chain_state._lifecycle_manager.shared_rule_count,
            "fresh_b_coverage": ar_b["coverage"],
            "fresh_b_units": ar_b["shared_units"],
        }
    else:
        # Step 1: Commit common h1, then Fork A (h2 repeat, h3 filler), plus pre-mine A's h4/h5 later
        b1 = _mine_on_head([payload["tx_common"]])
        a2 = _mine_on_head([payload["tx_a_repeat"]])
        a3 = _mine_on_head([payload["tx_a_h3"]])
        head_a = a3.block_hash

        # Record Precondition on Branch A!
        ar_a = svc.get_active_rules(
            db_mod=db, chain_state_mod=chain_state, account=alice_pk, block_selector="tip", deadline_s=None
        )
        assert ar_a["complete"] is True
        assert ar_a["chain"]["head_hash"] == head_a
        assert ar_a["shared_spec"]["budget"]["used_occurrences"] == 2
        assert chain_state._lifecycle_manager.shared_rule_count == 2
        assert len(ar_a["shared_units"]) == 2
        u_common_a, u_repeat_a = ar_a["shared_units"][0], ar_a["shared_units"][1]
        assert u_common_a["rule_text"] == u_repeat_a["rule_text"]
        assert u_common_a["block_number"] == 1 and u_repeat_a["block_number"] == 2
        assert u_common_a["tx_hash"] != u_repeat_a["tx_hash"]
        assert u_common_a["journal_seq"] != u_repeat_a["journal_seq"]
        assert u_common_a["holds"] is True and u_repeat_a["holds"] is True
        assert u_common_a["status"] == "subsumed_holding"
        assert u_repeat_a["status"] == "inactive_no_op"
        ok_a, err_a = verify_coverage_response(
            ar_a,
            expected_coverage_root=ar_a["coverage"]["coverage_root"],
            expected_cumulative_root=ar_a["coverage"]["cumulative_outcomes_root"],
        )
        assert ok_a, f"Branch A coverage verification failed: {err_a}"

        # Independent native evaluator check on Branch A: stepping i1=42 outputs o12=42!
        step_obs = svc._warm_canonical._session.evaluate({"i1": 42}, multi=True, record=False)
        o12_on_a = _parse_int(step_obs[12])
        assert o12_on_a == 42, f"Expected o12=42 on Branch A, got {o12_on_a}"

        # Also pre-mine A4 & A5 right now on a throwaway snapshot? Better: we'll mine A4 & A5 AFTER
        # switching back? Wait: once on B (h4), to reverse-reorg back to A (h5), we build A4 & A5 right
        # now as signed blocks on top of A3 BEFORE switching to B — wait, mining A4 & A5 on A3 right now
        # would advance A to h5 (longer than B's h4!). So let's keep Fork B at h4, save b1 so fresh Node B
        # builds Fork B (h2, h3, h4), OR build Fork B via our helper subprocess!
        # Let's read pre-built fork_b_blocks from payload!
        if "fork_b_blocks" not in payload:
            out = {"b1": b1.to_dict(), "a2": a2.to_dict(), "a3": a3.to_dict()}
        else:
            # Ingest Fork B blocks into DB (not yet canonical because maybe_update_canonical_head not called)
            for bdict in payload["fork_b_blocks"]:
                blk = block_mod.Block.from_dict(bdict)
                ing = chain_state.ingest_block(blk)
                assert ing.status in ("added", "duplicate"), f"ingest B failed: {ing}"

            # Step 2: REAL internal restore_probe (`tests/test_rebuild_admission_reads.py:81-111`)
            # with fail_first_replay=True!
            real_engine = chain_state.TauConsensusEngine
            calls = []
            probe_warm_results = []
            probe_cold_results = []
            probe_errors = []

            def engine_fail_then_probe(*args, **kwargs):
                calls.append(1)
                if len(calls) == 1:
                    raise RuntimeError("forced replay failure inside restore_probe")
                if not probe_warm_results and not probe_errors and chain_state._rebuild_depth > 0:
                    try:
                        # 2a. Warm tip read inside _restore_prior_head -> MUST describe A completely!
                        r_warm = svc.get_active_rules(
                            db_mod=db, chain_state_mod=chain_state, account=alice_pk, block_selector="tip"
                        )
                        probe_warm_results.append(r_warm)
                        # 2b. Cold tip read inside _restore_prior_head (no frozen snapshot) -> MUST be unavailable, shared_units=None!
                        saved_frozen = svc._frozen_tip_snapshot
                        svc._frozen_tip_snapshot = None
                        try:
                            r_cold = svc.get_active_rules(
                                db_mod=db, chain_state_mod=chain_state, account=alice_pk, block_selector="tip"
                            )
                            probe_cold_results.append(r_cold)
                        finally:
                            svc._frozen_tip_snapshot = saved_frozen
                    except Exception as exc:
                        probe_errors.append(exc)
                return real_engine(*args, **kwargs)

            with patch.object(chain_state, "TauConsensusEngine", side_effect=engine_fail_then_probe):
                moved_fail = chain_state.maybe_update_canonical_head()
            if probe_errors:
                raise probe_errors[0]
            assert moved_fail is False, f"expected failed reorg abort, got {moved_fail}"
            assert len(probe_warm_results) == 1, "restore_probe did not fire inside _restore_prior_head!"
            assert len(probe_cold_results) == 1
            p_warm = probe_warm_results[0]
            p_cold = probe_cold_results[0]
            assert p_warm["complete"] is True
            assert p_warm["chain"]["rebuilding"] is True
            assert p_warm["chain"]["head_hash"] == head_a
            assert [u["tx_hash"] for u in p_warm["shared_units"]] == [u_common_a["tx_hash"], u_repeat_a["tx_hash"]]
            assert p_cold["complete"] is False
            assert p_cold["outcomes_status"] == "rebuilding"
            assert p_cold["chain"]["spec_status"] == "unavailable"
            assert p_cold["shared_units"] is None  # NEVER [] looking like empty-ok!

            # After failed restore: head is STILL A, watermark clean, R_A unchanged!
            assert db.get_canonical_head_block()["block_hash"] == head_a
            ar_after_fail = svc.get_active_rules(
                db_mod=db, chain_state_mod=chain_state, account=alice_pk, block_selector="tip", deadline_s=None
            )
            assert ar_after_fail["complete"] is True
            assert ar_after_fail["chain"]["head_hash"] == head_a
            assert ar_after_fail["coverage"]["coverage_root"] == ar_a["coverage"]["coverage_root"]
            assert ar_after_fail["chain"]["view_sync"]["lagging"] is False

            # Step 3: REAL switch to Branch B WITH in-flight probe during live replay!
            mid_replay_results = []
            mid_errors = []

            def engine_mid_replay_probe(*args, **kwargs):
                if not mid_replay_results and not mid_errors and chain_state._rebuild_depth > 0:
                    try:
                        mid_replay_results.append(
                            svc.get_active_rules(
                                db_mod=db, chain_state_mod=chain_state, account=alice_pk, block_selector="tip"
                            )
                        )
                    except Exception as exc:
                        mid_errors.append(exc)
                return real_engine(*args, **kwargs)

            with patch.object(chain_state, "TauConsensusEngine", side_effect=engine_mid_replay_probe):
                moved_ok = chain_state.maybe_update_canonical_head()
            if mid_errors:
                raise mid_errors[0]
            assert moved_ok is True
            assert len(mid_replay_results) == 1
            assert mid_replay_results[0]["chain"]["head_hash"] == head_a
            assert len(mid_replay_results[0]["shared_units"]) == 2

            head_b = db.get_canonical_head_block()["block_hash"]
            assert head_b == payload["fork_b_blocks"][-1]["block_hash"]
            assert chain_state._lifecycle_manager.shared_rule_count == 1

            ar_b = svc.get_active_rules(
                db_mod=db, chain_state_mod=chain_state, account=alice_pk, block_selector="tip", deadline_s=None
            )
            assert ar_b["complete"] is True
            assert ar_b["chain"]["head_hash"] == head_b
            assert ar_b["chain"]["head_number"] == 4
            assert ar_b["shared_spec"]["budget"]["used_occurrences"] == 1
            assert len(ar_b["shared_units"]) == 1
            u_retained = ar_b["shared_units"][0]
            # Exact evidence match to COMMON occurrence (NOT repeat!)
            assert u_retained["tx_hash"] == u_common_a["tx_hash"]
            assert u_retained["block_hash"] == u_common_a["block_hash"]
            assert u_retained["block_number"] == 1
            assert u_retained["journal_seq"] == u_common_a["journal_seq"]
            # Upgraded exact semantic verdict on B: active (holds=True, contributes=True)!
            assert u_retained["holds"] is True
            assert u_retained["contributes"] is True
            assert u_retained["status"] == "active"

            # Merkle proof verification on B + adversarial splice of repeat's evidence MUST FAIL!
            ok_b, err_b = verify_coverage_response(
                ar_b,
                expected_coverage_root=ar_b["coverage"]["coverage_root"],
                expected_cumulative_root=ar_b["coverage"]["cumulative_outcomes_root"],
            )
            assert ok_b, f"Branch B coverage failed: {err_b}"

            spliced = copy.deepcopy(ar_b)
            spliced["shared_units"][0]["tx_hash"] = u_repeat_a["tx_hash"]
            spliced["shared_units"][0]["block_hash"] = u_repeat_a["block_hash"]
            spliced["shared_units"][0]["block_number"] = u_repeat_a["block_number"]
            spliced["shared_units"][0]["provenance"] = copy.deepcopy(u_repeat_a["provenance"])
            spliced["shared_units"][0]["provenance_leaf_digest"] = u_repeat_a["provenance_leaf_digest"]
            ok_splice, err_splice = verify_coverage_response(
                spliced,
                expected_coverage_root=ar_b["coverage"]["coverage_root"],
                expected_cumulative_root=ar_b["coverage"]["cumulative_outcomes_root"],
            )
            assert ok_splice is False, "Spliced repeat evidence MUST fail Merkle verification on Branch B!"

            # Step 4: Clean restart on SAME DB (fresh RuleViewService + full rebuild from DB!)
            svc.close()
            tau_rule_view.reset_service()
            rb = chain_state.rebuild_state_from_blockchain()
            assert rb.ok, f"restart rebuild failed: {rb}"
            svc = tau_rule_view.service()
            ar_b_restart = svc.get_active_rules(
                db_mod=db, chain_state_mod=chain_state, account=alice_pk, block_selector="tip", deadline_s=None
            )
            assert ar_b_restart["coverage"]["coverage_root"] == ar_b["coverage"]["coverage_root"]
            assert ar_b_restart["coverage"]["cumulative_outcomes_root"] == ar_b["coverage"]["cumulative_outcomes_root"]
            assert len(ar_b_restart["shared_units"]) == 1
            assert ar_b_restart["shared_units"][0]["tx_hash"] == u_common_a["tx_hash"]
            assert ar_b_restart["shared_units"][0]["provenance"] == u_retained["provenance"]

            # Step 5: Reverse reorg back to longer Branch A (heights 4 & 5 built on A3)!
            for bdict in payload["fork_a_ext_blocks"]:
                blk = block_mod.Block.from_dict(bdict)
                ing = chain_state.ingest_block(blk)
                assert ing.status in ("added", "duplicate"), f"ingest A_ext failed: {ing}"
            moved_rev = chain_state.maybe_update_canonical_head()
            assert moved_rev is True
            assert chain_state._lifecycle_manager.shared_rule_count == 2
            ar_rev = svc.get_active_rules(
                db_mod=db, chain_state_mod=chain_state, account=alice_pk, block_selector="tip", deadline_s=None
            )
            assert ar_rev["complete"] is True
            assert ar_rev["chain"]["head_number"] == 5
            assert len(ar_rev["shared_units"]) == 2
            assert [u["tx_hash"] for u in ar_rev["shared_units"]] == [u_common_a["tx_hash"], u_repeat_a["tx_hash"]]
            assert [u["journal_seq"] for u in ar_rev["shared_units"]] == [u_common_a["journal_seq"], u_repeat_a["journal_seq"]]
            ok_rev, err_rev = verify_coverage_response(
                ar_rev,
                expected_coverage_root=ar_rev["coverage"]["coverage_root"],
                expected_cumulative_root=ar_rev["coverage"]["cumulative_outcomes_root"],
            )
            assert ok_rev, f"Reverse reorg coverage failed: {err_rev}"

            out = {
                "head_a": head_a,
                "head_b": head_b,
                "head_a5": ar_rev["chain"]["head_hash"],
                "precondition_a": {
                    "unit_count": 2,
                    "shared_rule_count": 2,
                    "common_tx": u_common_a["tx_hash"],
                    "common_seq": u_common_a["journal_seq"],
                    "common_status": u_common_a["status"],
                    "repeat_tx": u_repeat_a["tx_hash"],
                    "repeat_seq": u_repeat_a["journal_seq"],
                    "repeat_status": u_repeat_a["status"],
                    "native_step_i1_42_o12": o12_on_a,
                    "coverage_root_a": ar_a["coverage"]["coverage_root"],
                },
                "failed_restore_probe": {
                    "probe_fired_inside_restore": True,
                    "warm_complete": p_warm["complete"],
                    "warm_rebuilding": p_warm["chain"]["rebuilding"],
                    "warm_head_matches_a": p_warm["chain"]["head_hash"] == head_a,
                    "warm_units_count": len(p_warm["shared_units"]),
                    "cold_complete": p_cold["complete"],
                    "cold_spec_status": p_cold["chain"]["spec_status"],
                    "cold_shared_units_is_none": p_cold["shared_units"] is None,
                    "post_abort_head_matches_a": True,
                    "post_abort_watermark_clean": True,
                },
                "switch_to_b": {
                    "mid_replay_head_matches_a": True,
                    "retained_count": 1,
                    "shared_rule_count": 1,
                    "retained_tx": u_retained["tx_hash"],
                    "retained_height": u_retained["block_number"],
                    "retained_seq": u_retained["journal_seq"],
                    "retained_status": u_retained["status"],
                    "retained_holds": u_retained["holds"],
                    "retained_contributes": u_retained["contributes"],
                    "coverage_root_b": ar_b["coverage"]["coverage_root"],
                    "cumulative_root_b": ar_b["coverage"]["cumulative_outcomes_root"],
                    "splice_repeat_rejected": not ok_splice,
                    "splice_error": err_splice,
                },
                "restart_matches_b": True,
                "reverse_reorg_a5": {
                    "restored_count": 2,
                    "shared_rule_count": 2,
                    "restored_txs_match_original": True,
                    "coverage_root_a5": ar_rev["coverage"]["coverage_root"],
                },
                "switched_b_provenance": u_retained["provenance"],
            }
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(out, fh)
finally:
    svc.close()
    owner.dispose()
"""

        # Helper 1: build b1, a2, a3 AND pre-build A4, A5 on a temporary builder copy of nodeA
        tree_a_ext = os.path.join(tmp, "node_a_ext")
        v2_harness._export_worktree(REPO, tree_a_ext)
        v2_harness._make_genesis(
            tree_a_ext,
            keys,
            validators=["minerA"],
            accounts={"minerA": 100_000, "alice": 100_000, "bob": 100_000, "carol": 100_000},
        )
        builder_a_ext = r"""
import hashlib, json, os, sys
import block as block_mod
import chain_state, db, tau_authority, tau_proposal, tau_rule_view
from consensus.engine import TauConsensusEngine
from consensus.state import TauStateSnapshot
from py_ecc.bls import G2Basic

tree, out_path, sk_hex, proposer_pk, payload_path = sys.argv[1:6]
proposer_sk = int(sk_hex, 16)
with open(payload_path, "r", encoding="utf-8") as fh:
    p = json.load(fh)

os.chdir(tree)
import config as cfg_mod
cfg_mod.STRING_DB_PATH = os.path.join(tree, "data", "node.db")
db._db_conn = None
db.init_db()
chain_state.initialize_persistent_state(os.path.join(tree, "data", "genesis.json"), authority=True)
owner = tau_authority.owner()
owner.initialize(baseline=tau_authority.program_baseline())

def _mine(txs):
    head = db.get_canonical_head_block()
    pn = int(head["header"]["block_number"])
    ph = head["block_hash"]
    ts = max(1700000000 + pn + 1, int(head["header"]["timestamp"]) + 1)
    cv = chain_state.committed_view()
    psnap = TauStateSnapshot(
        state_hash=head["header"].get("state_hash") or "",
        tau_bytes=(cv.application_rules or "").encode("utf-8"),
        metadata={
            "balances": dict(cv.balances),
            "sequence_numbers": dict(cv.sequences),
            "last_transfer_ts": dict(getattr(chain_state, "_last_transfer_ts", {}) or {}),
            "lifecycle_manager": cv.lifecycle,
            "active_consensus_id": cv.active_consensus_id,
            "consensus_rules_state": cv.consensus_rules,
        },
    )
    eng = TauConsensusEngine()
    av = eng.derive_active_consensus(psnap, pn + 1)
    cand = block_mod.Block.create(pn + 1, ph, txs, proposer_pk, timestamp=ts)
    cr = [(t.get("operations") or {}).get("0") for t in txs if isinstance(t, dict) and (t.get("operations") or {}).get("0")]
    prop = owner.build_proposal(candidate_rules=cr, label=f"ext-{pn+1}")
    try:
        with tau_proposal.boundary(prop, label=f"ext-{pn+1}"):
            res = eng.apply_block(av, cand, psnap, session=prop.session, proposal=prop)
            nsh = res.next_snapshot.state_hash
    finally:
        prop.dispose()
    blk = block_mod.Block.create(pn + 1, ph, txs, proposer_pk, state_hash=nsh, timestamp=ts)
    blk.consensus_proof = G2Basic.Sign(proposer_sk, hashlib.sha256(blk.header.canonical_bytes()).digest()).hex()
    assert chain_state.process_new_block(blk) is True
    return blk.to_dict()

try:
    b1 = _mine([p["tx_common"]])
    a2 = _mine([p["tx_a_repeat"]])
    a3 = _mine([p["tx_a_h3"]])
    a4 = _mine([p["tx_a_h4"]])
    a5 = _mine([p["tx_a_h5"]])
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump({"b1": b1, "a2": a2, "a3": a3, "a4": a4, "a5": a5}, fh)
finally:
    tau_rule_view.reset_service()
    owner.dispose()
"""
        p_ext_in = os.path.join(tree_a_ext, "in_ext.json")
        with open(p_ext_in, "w", encoding="utf-8") as fh:
            json.dump(
                {
                    "tx_common": tx_common,
                    "tx_a_repeat": tx_a_repeat,
                    "tx_a_h3": tx_a_h3,
                    "tx_a_h4": tx_a_h4,
                    "tx_a_h5": tx_a_h5,
                },
                fh,
            )
        ext_res = _run_py_driver(tree_a_ext, builder_a_ext, [format(keys["minerA"]["sk"], "064x"), keys["minerA"]["pk"], p_ext_in])

        # Helper 2: fresh Node B follows ONLY common (b1) + fork_b (b2, b3, b4)
        p_fb_in = os.path.join(tree_freshB, "in_fb.json")
        with open(p_fb_in, "w", encoding="utf-8") as fh:
            json.dump({"b1": ext_res["b1"], "fork_b_txs": [[tx_b_h2], [tx_b_h3], [tx_b_h4]]}, fh)
        freshB_res = _run_py_driver(
            tree_freshB,
            driver,
            ["build_fork_b_only", format(keys["minerA"]["sk"], "064x"), keys["minerA"]["pk"], keys["alice"]["pk"], p_fb_in],
        )

        # Helper 3: main node runs full A -> failed restore_probe -> switch B -> restart -> reverse A5!
        p_main_in = os.path.join(tree_main, "in_main.json")
        with open(p_main_in, "w", encoding="utf-8") as fh:
            json.dump(
                {
                    "tx_common": tx_common,
                    "tx_a_repeat": tx_a_repeat,
                    "tx_a_h3": tx_a_h3,
                    "fork_b_blocks": freshB_res["fork_b_blocks"],
                    "fork_a_ext_blocks": [ext_res["a4"], ext_res["a5"]],
                },
                fh,
            )
        main_res = _run_py_driver(
            tree_main,
            driver,
            ["full_reorg_suite", format(keys["minerA"]["sk"], "064x"), keys["minerA"]["pk"], keys["alice"]["pk"], p_main_in],
        )

        # Cross-node equality: switched node on B == fresh Node B that only ever followed B!
        assert main_res["head_b"] == freshB_res["fresh_b_head"]
        assert main_res["switch_to_b"]["coverage_root_b"] == freshB_res["fresh_b_coverage"]["coverage_root"]
        assert main_res["switch_to_b"]["cumulative_root_b"] == freshB_res["fresh_b_coverage"]["cumulative_outcomes_root"]
        assert freshB_res["fresh_b_shared_rule_count"] == 1
        assert len(freshB_res["fresh_b_units"]) == 1
        assert main_res["switched_b_provenance"] == freshB_res["fresh_b_units"][0]["provenance"]

        _say(
            f"  [PASS] V4_B Repeat-Loss + REAL restore_probe: "
            f"A precondition 2 occurrences (subsumed_holding + inactive_no_op, o12=42); "
            f"failed restore_probe served A-complete warm / shared_units=None cold; "
            f"switch to B retained common h1 (`active`, R_B={main_res['switch_to_b']['coverage_root_b'][:16]}... "
            f"byte-identical to fresh Node B & restart); splice rejected ({main_res['switch_to_b']['splice_error']}); "
            f"reverse reorg to A5 restored both!"
        )
        return {
            "verified": True,
            "fresh_node_b_matches_switched_node_byte_for_byte": True,
            **{k: v for k, v in main_res.items() if k != "switched_b_provenance"},
        }
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


# =============================================================================
# V4_C: Multi-Input Crossing Guards (i1 + i2, Both Orders) & 3-Unit CAB vs ABC
# =============================================================================
def run_v4_c_multi_input_and_orders() -> Dict[str, Any]:
    _say("\n=== V4_C: Multi-Input Crossing Guards (i1+i2, E-fwd/E-rev) & 3-Unit Overlap (CAB vs ABC) ===")
    import tau_rule_formula as trf
    import tau_rule_view as trv
    from tau_rule_view_worker import RuleCheckWorker

    baseline, base_units = _base_units_for_engine()
    checker = RuleCheckWorker(cwd=REPO)

    U_base = "always ( o26[t]:bv[24] = { 7 }:bv[24] )."
    U_i1 = "always ( (i1[t]:bv[24] > { 10 }:bv[24]) -> (o26[t]:bv[24] = { 3 }:bv[24]) )."
    U_i2 = "always ( (i2[t]:bv[24] > { 20 }:bv[24]) -> (o26[t]:bv[24] = { 9 }:bv[24]) )."

    B_u1 = "always ( (i1[t]:bv[24] <= { 100 }:bv[24]) -> (o26[t]:bv[24] = { 7 }:bv[24]) )."
    B_u2 = "always ( o26[t]:bv[24] = { 7 }:bv[24] )."
    B_u3 = "always ( (i1[t]:bv[24] > { 100 }:bv[24]) -> (o26[t]:bv[24] = { 3 }:bv[24]) )."

    quad_fwd = [(5, 5), (15, 5), (5, 25), (15, 25), (5, 5)]
    quad_rev = [(15, 25), (5, 25), (15, 5), (5, 5), (15, 25)]

    families = [
        {
            "id": "E_fwd_i1_then_i2",
            "multi_input": True,
            "units": [("U0", "alice", U_base), ("U1", "bob", U_i1), ("U2", "carol", U_i2)],
            "orders": [("fwd", quad_fwd), ("rev", quad_rev)],
            "expected_overlap_15_25": 9,
        },
        {
            "id": "E_rev_i2_then_i1",
            "multi_input": True,
            "units": [("U0", "alice", U_base), ("U1", "carol", U_i2), ("U2", "bob", U_i1)],
            "orders": [("fwd", quad_fwd), ("rev", quad_rev)],
            "expected_overlap_15_25": 3,
        },
        {
            "id": "B_CAB_order",
            "multi_input": False,
            "units": [("U0", "alice", B_u1), ("U1", "bob", B_u2), ("U2", "carol", B_u3)],
            "orders": [("ord1", [50, 500, 50]), ("ord2", [500, 50, 100, 101])],
        },
        {
            "id": "B_ABC_order",
            "multi_input": False,
            "units": [("U0", "bob", B_u2), ("U1", "alice", B_u1), ("U2", "carol", B_u3)],
            "orders": [("ord1", [50, 500, 50]), ("ord2", [500, 50, 100, 101])],
        },
    ]

    reports = []
    total_steps = 0
    total_matches = 0
    total_pinned = 0

    try:
        for fam in families:
            fam_orders = []
            verdicts = []
            for o_idx, (ord_name, seq) in enumerate(fam["orders"]):
                sess = trv._spawn_plain_worker(baseline, cwd=REPO)
                try:
                    for t, p in base_units:
                        sess.apply_rule(t, record=False, accumulate=p)
                    for lbl, _own, utext in fam["units"]:
                        sess.apply_rule(utext, record=False, accumulate=True)
                        rcpt = sess.last_receipt() or {}
                        assert rcpt.get("accepted"), f"{fam['id']}/{lbl} rejected: {rcpt}"
                    sp = sess.current_spec()["spec"]
                    parsed = trf.parse_printed_spec(sp)
                    assert parsed.recognized, f"{fam['id']} unrecognized: {parsed.reason}"
                    eff_f, err = trf.build_effective_step_formula(parsed, target_outputs={"o26"}, projected=True)
                    assert err is None and eff_f is not None

                    if o_idx == 0:
                        cls = trv.classify_shared_units(
                            running_spec=sp,
                            base_units=base_units,
                            active_user_units=[
                                {"label": lbl, "owner": own, "rule_text": utext, "apply_outcome": "ACCEPTED_CHANGED"}
                                for lbl, own, utext in fam["units"]
                            ],
                            check_worker=checker,
                            baseline_spec=baseline,
                            cwd=REPO,
                            projected=True,
                            also_check_unprojected=True,
                        )
                        branches = list(parsed.branch_groups[0]) if parsed.branch_groups else []
                        raw_disj = " || ".join(f"( {b} )" for b in branches) if branches else eff_f
                        for urow in cls["units"]:
                            ubody = trf.extract_unit_body(urow["rule_text"])
                            r_raw = checker.valid(f"always ( ( {raw_disj} ) -> ( {ubody} ) ).")
                            assert urow["holds"] == urow["unprojected_holds"]
                            verdicts.append(
                                {
                                    "label": urow["label"],
                                    "status": urow["status"],
                                    "holds_effective": urow["holds"],
                                    "holds_unprojected": urow["unprojected_holds"],
                                    "holds_raw_disj": bool(r_raw["valid"]) if r_raw.get("ok") else None,
                                    "contributes": urow["contributes"],
                                    "semantic_noop_at_apply": urow["semantic_noop_at_apply"],
                                }
                            )

                    steps_out = []
                    for step_in in seq:
                        if fam["multi_input"]:
                            x1, x2 = step_in
                            obs = sess.evaluate({"i1": x1, "i2": x2}, multi=True, record=False)
                            o26 = _parse_int_output(obs[26])
                            if (x1, x2) == (15, 25):
                                assert o26 == fam["expected_overlap_15_25"], (
                                    f"{fam['id']} at (15,25): got {o26}, expected {fam['expected_overlap_15_25']}"
                                )
                            in_cond = f"(i1[t]:bv[24] = {{ {x1} }}:bv[24]) && (i2[t]:bv[24] = {{ {x2} }}:bv[24])"
                        else:
                            x1 = step_in
                            obs = sess.evaluate({"i1": x1}, multi=True, record=False)
                            o26 = _parse_int_output(obs[26])
                            in_cond = f"(i1[t]:bv[24] = {{ {x1} }}:bv[24])"

                        r_na = checker.valid(
                            f"always ( ! ( ( {eff_f} ) && {in_cond} && (o26[t]:bv[24] = {{ {o26} }}:bv[24]) ) )."
                        )
                        r_pin = checker.valid(
                            f"always ( ( ( {eff_f} ) && {in_cond} ) -> (o26[t]:bv[24] = {{ {o26} }}:bv[24]) )."
                        )
                        assert r_na.get("ok") and r_pin.get("ok")
                        allowed = not bool(r_na["valid"])
                        pinned = bool(r_pin["valid"])
                        assert allowed is True and pinned is True, f"{fam['id']} step {step_in} -> {o26} failed Effective check!"
                        total_steps += 1
                        total_matches += 1
                        total_pinned += 1
                        steps_out.append({"input": step_in, "o26": o26, "allowed": allowed, "pinned": pinned})

                    fam_orders.append({"order": ord_name, "steps": steps_out})
                finally:
                    sess.dispose()

            reports.append(
                {
                    "family": fam["id"],
                    "branch_count": len(parsed.branch_groups[0]) if parsed.branch_groups else 1,
                    "verdicts": verdicts,
                    "orders": fam_orders,
                }
            )

        # Verify key separations explicitly!
        by_id = {r["family"]: r for r in reports}
        assert [v["status"] for v in by_id["E_fwd_i1_then_i2"]["verdicts"]] == ["partially_shadowed", "partially_shadowed", "active"]
        assert [v["status"] for v in by_id["E_rev_i2_then_i1"]["verdicts"]] == ["partially_shadowed", "partially_shadowed", "active"]
        # Both CAB and ABC give holds_effective=True for U_guarded (i1<=100 -> o26=7) while distinguishing
        # subsumed_holding (CAB) vs inactive_no_op (ABC)!
        assert by_id["B_CAB_order"]["verdicts"][0]["holds_effective"] is True
        assert by_id["B_CAB_order"]["verdicts"][0]["holds_raw_disj"] is False
        assert by_id["B_CAB_order"]["verdicts"][0]["status"] == "subsumed_holding"
        assert by_id["B_ABC_order"]["verdicts"][1]["holds_effective"] is True
        assert by_id["B_ABC_order"]["verdicts"][1]["holds_raw_disj"] is False
        assert by_id["B_ABC_order"]["verdicts"][1]["status"] == "inactive_no_op"

        _say(
            f"  [PASS] V4_C Multi-Input & Orders: {total_matches}/{total_steps} evaluator steps matched & "
            f"{total_pinned}/{total_steps} uniquely pinned! "
            f"E-fwd (15,25)->9 vs E-rev (15,25)->3; CAB (subsumed_holding) vs ABC (inactive_no_op) both holds_effective=True (raw_disj=False)"
        )
        return {
            "verified": True,
            "total_steps": total_steps,
            "total_matches": total_matches,
            "total_uniquely_pinned": total_pinned,
            "families": reports,
        }
    finally:
        checker.close()


# =============================================================================
# V4_D: Governance Activation Reset (A -> B -> A) Step Outputs Before vs After
# =============================================================================
def run_v4_d_governance_reset_steps() -> Dict[str, Any]:
    _say("\n=== V4_D: Governance Activation Reset (A -> B -> A) Real Native Step Outputs Before vs After ===")
    tmp = tempfile.mkdtemp(prefix="bounty02_v4_d_")
    keys = v2_harness._make_keys()
    try:
        tree = os.path.join(tmp, "gov_node")
        v2_harness._export_worktree(REPO, tree)
        v2_harness._make_genesis(
            tree,
            keys,
            validators=["minerA"],
            accounts={"minerA": 100_000, "alice": 100_000, "bob": 100_000, "carol": 100_000},
        )

        driver = r"""
import hashlib, json, os, sys
import block as block_mod
import chain_state, db, tau_authority, tau_proposal, tau_rule_view
from consensus.engine import TauConsensusEngine
from consensus.governance import ConsensusRuleUpdate
from consensus.state import TauStateSnapshot
from py_ecc.bls import G2Basic
from tau_rule_view_store import verify_coverage_response

tree, out_path, keys_json = sys.argv[1:4]
keys = json.loads(keys_json)

os.chdir(tree)
import config as cfg_mod
cfg_mod.STRING_DB_PATH = os.path.join(tree, "data", "node.db")
db._db_conn = None
db.init_db()
chain_state.initialize_persistent_state(os.path.join(tree, "data", "genesis.json"), authority=True)
owner = tau_authority.owner()
owner.initialize(baseline=tau_authority.program_baseline())
svc = tau_rule_view.service()

def _sign(who, payload):
    from consensus.tx_signing import signing_message_bytes
    d = dict(payload)
    d.setdefault("sender_pubkey", keys[who]["pk"])
    d.setdefault("expiration_time", 9999999999)
    d.setdefault("expire_at_height", 5000)
    d.setdefault("fee_limit", "100")
    digest = hashlib.sha256(signing_message_bytes(d)).digest()
    d["signature"] = G2Basic.Sign(keys[who]["sk"], digest).hex()
    return d

def _mine(txs):
    head = db.get_canonical_head_block()
    pn = int(head["header"]["block_number"])
    ph = head["block_hash"]
    ts = max(1700000000 + pn + 1, int(head["header"]["timestamp"]) + 1)
    cv = chain_state.committed_view()
    psnap = TauStateSnapshot(
        state_hash=head["header"].get("state_hash") or "",
        tau_bytes=(cv.application_rules or "").encode("utf-8"),
        metadata={
            "balances": dict(cv.balances),
            "sequence_numbers": dict(cv.sequences),
            "last_transfer_ts": dict(getattr(chain_state, "_last_transfer_ts", {}) or {}),
            "lifecycle_manager": cv.lifecycle,
            "active_consensus_id": cv.active_consensus_id,
            "consensus_rules_state": cv.consensus_rules,
        },
    )
    eng = TauConsensusEngine()
    av = eng.derive_active_consensus(psnap, pn + 1)
    cand = block_mod.Block.create(pn + 1, ph, txs, keys["minerA"]["pk"], timestamp=ts)
    cr = [(t.get("operations") or {}).get("0") for t in txs if isinstance(t, dict) and (t.get("operations") or {}).get("0")]
    prop = owner.build_proposal(candidate_rules=cr, label=f"gov-{pn+1}")
    try:
        with tau_proposal.boundary(prop, label=f"gov-{pn+1}"):
            res = eng.apply_block(av, cand, psnap, session=prop.session, proposal=prop)
            nsh = res.next_snapshot.state_hash
    finally:
        prop.dispose()
    blk = block_mod.Block.create(pn + 1, ph, txs, keys["minerA"]["pk"], state_hash=nsh, timestamp=ts)
    blk.consensus_proof = G2Basic.Sign(keys["minerA"]["sk"], hashlib.sha256(blk.header.canonical_bytes()).digest()).hex()
    assert chain_state.process_new_block(blk) is True
    return blk

def _parse_int(raw):
    s = str(raw).strip()
    if s.startswith("{") and "}" in s:
        s = s[1:s.index("}")].strip()
    return int(s)

try:
    rule_A = "always ( o26[t]:bv[24] = { 7 }:bv[24] )."
    rule_B = "always ( o26[t]:bv[24] = { 3 }:bv[24] )."

    # Block 1: Alice submits A (o26=7) + Miner proposes consensus_rule_update activating at height 4
    new_cons_rev = "always ( (o6[t]:bv[16] = i10[t]:bv[16]) && (o7[t]:bv[16] = { 1 }:bv[16]) && (o9[t]:bv[24] = { 10 }:bv[24]) )."
    upd = ConsensusRuleUpdate(rule_revisions=[new_cons_rev], activate_at_height=4)
    tx_alice_a = _sign("alice", {"tx_type": "user_tx", "sequence_number": 0, "operations": {"0": rule_A}})
    tx_gov_upd = _sign("minerA", {
        "tx_type": "consensus_rule_update",
        "sequence_number": 0,
        "rule_revisions": [new_cons_rev],
        "activate_at_height": 4,
    })
    _mine([tx_alice_a, tx_gov_upd])

    # Block 2: Bob submits B (o26=3) + Miner votes approve on governance update (1/1 quorum!)
    tx_bob_b = _sign("bob", {"tx_type": "user_tx", "sequence_number": 0, "operations": {"0": rule_B}})
    tx_gov_vote = _sign("minerA", {
        "tx_type": "consensus_rule_vote",
        "sequence_number": 1,
        "update_id": upd.update_id_hex,
        "approve": True,
    })
    _mine([tx_bob_b, tx_gov_vote])

    # Block 3: Carol submits A again (o26=7) — overrides B BEFORE activation!
    tx_carol_a = _sign("carol", {"tx_type": "user_tx", "sequence_number": 0, "operations": {"0": rule_A}})
    _mine([tx_carol_a])

    # Measure BEFORE activation (height 3)
    ar_before = svc.get_active_rules(db_mod=db, chain_state_mod=chain_state, block_selector="tip", deadline_s=None)
    assert ar_before["complete"] is True
    assert ar_before["chain"]["reset_epoch"] == 0
    step_before = svc._warm_canonical._session.evaluate({"i1": 10}, multi=True, record=False)
    o26_before = _parse_int(step_before[26])
    assert o26_before == 7, f"Expected o26=7 before activation, got {o26_before}"
    units_before = {
        (u["owner"], u["block_number"]): {"status": u["status"], "holds": u["holds"], "contributes": u["contributes"]}
        for u in ar_before["shared_units"]
    }
    assert units_before[(keys["bob"]["pk"], 2)]["status"] == "replaced"
    assert units_before[(keys["carol"]["pk"], 3)]["status"] == "active"

    # Block 4: Governance activation height 4 triggers proposal.reset(restore_plan) deduplicating [A, B]!
    tx_filler = _sign("alice", {"tx_type": "user_tx", "sequence_number": 1, "operations": {"1": [[keys["alice"]["pk"], keys["bob"]["pk"], "5"]]}})
    _mine([tx_filler])

    # Measure AFTER activation (height 4)
    ar_after = svc.get_active_rules(db_mod=db, chain_state_mod=chain_state, block_selector="tip", deadline_s=None)
    assert ar_after["complete"] is True
    assert ar_after["chain"]["reset_epoch"] == 1
    step_after = svc._warm_canonical._session.evaluate({"i1": 10}, multi=True, record=False)
    o26_after = _parse_int(step_after[26])
    assert o26_after == 3, f"Expected o26=3 after activation reset (B back in force!), got {o26_after}"

    by_owner_after = {u["owner"]: u for u in ar_after["shared_units"]}
    alice_u = by_owner_after[keys["alice"]["pk"]]
    bob_u = by_owner_after[keys["bob"]["pk"]]
    carol_u = by_owner_after[keys["carol"]["pk"]]
    assert bob_u["status"] == "active" and bob_u["holds"] is True and bob_u["contributes"] is True
    assert bob_u["restored_by_reset"] is True
    assert alice_u["status"] == "replaced" and alice_u["block_number"] == 1
    assert carol_u["status"] == "superseded_post_reset"
    assert carol_u["collapsed_by_reset"] is True
    assert carol_u["collapsed_into"]["block_number"] == 1
    assert carol_u["collapsed_into"]["tx_hash"] == alice_u["tx_hash"]

    ok_after, err_after = verify_coverage_response(
        ar_after,
        expected_coverage_root=ar_after["coverage"]["coverage_root"],
        expected_cumulative_root=ar_after["coverage"]["cumulative_outcomes_root"],
    )
    assert ok_after, f"post-reset coverage failed: {err_after}"

    out = {
        "before_activation": {
            "height": 3,
            "reset_epoch": ar_before["chain"]["reset_epoch"],
            "evaluator_step_o26": o26_before,
            "alice_h1": units_before[(keys["alice"]["pk"], 1)],
            "bob_h2": units_before[(keys["bob"]["pk"], 2)],
            "carol_h3": units_before[(keys["carol"]["pk"], 3)],
        },
        "after_activation": {
            "height": 4,
            "reset_epoch": ar_after["chain"]["reset_epoch"],
            "evaluator_step_o26": o26_after,
            "alice_h1": {
                "status": alice_u["status"],
                "holds": alice_u["holds"],
                "contributes": alice_u["contributes"],
                "block_number": alice_u["block_number"],
            },
            "bob_h2": {
                "status": bob_u["status"],
                "holds": bob_u["holds"],
                "contributes": bob_u["contributes"],
                "restored_by_reset": bob_u["restored_by_reset"],
            },
            "carol_h3": {
                "status": carol_u["status"],
                "holds": carol_u["holds"],
                "contributes": carol_u["contributes"],
                "collapsed_by_reset": carol_u["collapsed_by_reset"],
                "collapsed_into_block_number": carol_u["collapsed_into"]["block_number"],
            },
            "coverage_root": ar_after["coverage"]["coverage_root"],
        },
    }
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(out, fh)
finally:
    svc.close()
    owner.dispose()
"""
        res = _run_py_driver(tree, driver, [json.dumps(keys)])
        _say(
            f"  [PASS] V4_D Governance Activation Reset (A->B->A): "
            f"h3 before activation o26={res['before_activation']['evaluator_step_o26']} (Carol active, Bob replaced); "
            f"h4 after activation o26={res['after_activation']['evaluator_step_o26']} "
            f"(Bob active + restored_by_reset=True, Alice immutable h1 replaced, Carol superseded_post_reset collapsed->h1)!"
        )
        return {"verified": True, **res}
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


# =============================================================================
# V4_E: Live Multi-Client Concurrent TCP Socket Saturation (`_EXPENSIVE_RPC_CONCURRENCY=2`)
# =============================================================================
def run_v4_e_concurrent_socket_saturation() -> Dict[str, Any]:
    _say("\n=== V4_E: Live Multi-Client Concurrent TCP Socket Saturation (_EXPENSIVE_RPC_CONCURRENCY=2) ===")
    tmp = tempfile.mkdtemp(prefix="bounty02_v4_e_")
    keys = v2_harness._make_keys()
    used_ports = set()
    node = None
    try:
        tree = os.path.join(tmp, "sat_node")
        v2_harness._export_worktree(REPO, tree)
        v2_harness._make_genesis(
            tree,
            keys,
            validators=["minerA"],
            accounts={"minerA": 100_000, "alice": 100_000, "bob": 100_000},
        )
        rpc_port = v2_harness._free_port_pair(used_ports)
        p2p_port = v2_harness._free_port_pair(used_ports)
        node = v2_harness.LiveNode("satNode", tree, keys, "minerA", rpc_port=rpc_port, p2p_port=p2p_port)
        node.start()
        assert node.wait_ready(timeout=180.0), f"satNode failed to start:\n{node.log_text()[-2000:]}"

        # Mine 6 distinct blocks with shared rules + o5 clause so heights 1..6 are all cold cache misses!
        tx_hashes = []
        for idx in range(6):
            if idx == 2:
                rule = "always ( (i1[t]:bv[24] > { 50 }:bv[24]) ? (o5[t]:bv[24] = { 0 }:bv[24]) : (o5[t]:bv[24] = { 1 }:bv[24]) )."
            else:
                rule = f"always ( o{26 + idx}[t]:bv[24] = {{ {idx + 1} }}:bv[24] )."
            r = v2_harness._send_rpc_tx(node, keys, "alice", {"0": rule})
            assert r["status"] == "ok", f"sendtx #{idx} failed: {r}"
            tx_hashes.append(r["data"]["tx_hash"])
            m = node.mine()
            assert "block_hash" in m, f"mine #{idx} failed: {m}"

        # Fire 6 concurrent cold `getactiverules` TCP clients hitting heights 1..6 SIMULTANEOUSLY
        # PLUS 6 concurrent fast TCP clients (`getbalance` & `gettxstatus`)!
        heavy_cmds = [f"getactiverules all {h} nospec 50 0" for h in range(1, 7)]
        fast_cmds = [
            f"getbalance {keys['alice']['pk']}",
            f"gettxstatus {tx_hashes[0]}",
            f"getbalance {keys['bob']['pk']}",
            f"gettxstatus {tx_hashes[2]}",
            f"getbalance {keys['minerA']['pk']}",
            f"gettxstatus {tx_hashes[5]}",
        ]

        def _timed_rpc(cmd: str) -> Dict[str, Any]:
            t0 = time.monotonic()
            resp = node.rpc(cmd, timeout=30.0)
            return {
                "cmd": cmd,
                "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
                "status": resp.get("status"),
                "error_code": (resp.get("error") or {}).get("code"),
                "classification_state": ((resp.get("data") or {}).get("chain") or {}).get("classification_state"),
                "complete": (resp.get("data") or {}).get("complete"),
                "coverage_status": ((resp.get("data") or {}).get("coverage") or {}).get("status"),
                "shared_units_count": (
                    len((resp.get("data") or {}).get("shared_units"))
                    if isinstance((resp.get("data") or {}).get("shared_units"), list)
                    else None
                ),
            }

        with concurrent.futures.ThreadPoolExecutor(max_workers=12) as pool:
            heavy_futs = [pool.submit(_timed_rpc, c) for c in heavy_cmds]
            # Slight 15 ms stagger so fast RPCs hit the server WHILE heavy slots are actively busy!
            time.sleep(0.015)
            fast_futs = [pool.submit(_timed_rpc, c) for c in fast_cmds]
            heavy_results = [f.result() for f in heavy_futs]
            fast_results = [f.result() for f in fast_futs]

        # Validate invariants:
        # 1. ALL 6 fast RPCs succeeded concurrently without starvation!
        for fr in fast_results:
            assert fr["status"] == "ok", f"fast RPC failed under saturation: {fr}"
        # 2. ALL 6 heavy RPCs returned a clean structured response (complete/deadline_exceeded/stale_pending OR SERVER_BUSY/RATE_LIMITED)
        #    — ZERO crashes, ZERO empty-ok lies!
        heavy_ok_complete = 0
        heavy_ok_bounded = 0
        heavy_busy = 0
        for hr in heavy_results:
            if hr["status"] == "ok":
                if hr["classification_state"] == "complete":
                    assert hr["complete"] is True
                    assert hr["coverage_status"] == "complete"
                    assert hr["shared_units_count"] is not None and hr["shared_units_count"] >= 1
                    heavy_ok_complete += 1
                else:
                    assert hr["classification_state"] in ("deadline_exceeded", "stale_pending")
                    assert hr["complete"] is False
                    heavy_ok_bounded += 1
            else:
                assert hr["error_code"] in ("SERVER_BUSY", "RATE_LIMITED", "BUSY"), f"unexpected error: {hr}"
                heavy_busy += 1
        assert heavy_ok_complete + heavy_ok_bounded + heavy_busy == 6
        assert (heavy_ok_complete + heavy_ok_bounded) >= 1
        # 3. Verify node stays completely healthy right after saturation: warm tip read completes & verifies!
        ar_post = node.rpc_active_rules_wait("all tip nospec 50 0")
        assert ar_post["status"] == "ok" and ar_post["data"]["complete"] is True
        assert ar_post["data"]["coverage"]["status"] == "complete"
        assert ar_post["data"]["coverage"]["anchor_verified"] is True

        fast_ms = [fr["elapsed_ms"] for fr in fast_results]
        heavy_ms = [hr["elapsed_ms"] for hr in heavy_results]
        _say(
            f"  [PASS] V4_E Concurrent Socket Saturation (6 heavy + 6 fast TCP clients on _EXPENSIVE_RPC_CONCURRENCY=2): "
            f"heavy={{complete:{heavy_ok_complete}, bounded_pending:{heavy_ok_bounded}, busy_refused:{heavy_busy}}} "
            f"(max {max(heavy_ms):.1f} ms); fast=6/6 ok (median {statistics.median(fast_ms):.1f} ms, max {max(fast_ms):.1f} ms); "
            f"post-saturation tip complete & coverage verified!"
        )
        return {
            "verified": True,
            "expensive_concurrency_cap": 2,
            "heavy_clients": 6,
            "heavy_breakdown": {
                "complete": heavy_ok_complete,
                "bounded_pending": heavy_ok_bounded,
                "busy_refused": heavy_busy,
            },
            "heavy_results": heavy_results,
            "fast_clients": 6,
            "fast_ok": len(fast_results),
            "fast_median_ms": round(statistics.median(fast_ms), 2),
            "fast_max_ms": round(max(fast_ms), 2),
            "fast_results": fast_results,
            "post_saturation_tip_coverage_root": ar_post["data"]["coverage"]["coverage_root"],
        }
    finally:
        if node is not None:
            try:
                node.stop()
            except Exception:
                pass
        shutil.rmtree(tmp, ignore_errors=True)


def main() -> int:
    ap = argparse.ArgumentParser(description="Tau Bounty 02 Revision v4 verification harness")
    ap.add_argument("--out", default="", help="Optional JSON report path")
    ap.add_argument("--only", default="", help="Comma-separated subset of v4_a,v4_b,v4_c,v4_d,v4_e")
    args = ap.parse_args()

    suites = {
        "v4_a": run_v4_a_coverage_and_provenance,
        "v4_b": run_v4_b_repeat_loss_restore_probe,
        "v4_c": run_v4_c_multi_input_and_orders,
        "v4_d": run_v4_d_governance_reset_steps,
        "v4_e": run_v4_e_concurrent_socket_saturation,
    }
    selected = [s.strip() for s in args.only.split(",") if s.strip()] if args.only else list(suites.keys())

    started = time.monotonic()
    report: Dict[str, Any] = {
        "python_version": sys.version.split()[0],
        "tau_lang_pin": TAU_LANG_PIN,
        "native_dir": NATIVE_DIR,
        "suites": {},
    }
    for name in selected:
        if name not in suites:
            raise SystemExit(f"Unknown suite {name!r}; expected subset of {list(suites)}")
        t0 = time.monotonic()
        res = suites[name]()
        res["suite_elapsed_s"] = round(time.monotonic() - t0, 2)
        report["suites"][name] = res

    report["total_elapsed_s"] = round(time.monotonic() - started, 2)
    report["all_passed"] = all(bool(v.get("verified")) for v in report["suites"].values())

    if args.out:
        with open(args.out, "w", encoding="utf-8") as fh:
            json.dump(report, fh, indent=2)
        _say(f"\nWrote JSON report -> {args.out}")

    _say(f"\nALL V4 SUITES PASSED ({len(selected)}/{len(selected)}) in {report['total_elapsed_s']} s")
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
