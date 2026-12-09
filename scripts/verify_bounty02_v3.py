#!/usr/bin/env python3
"""Public reproducible verification harness for Tau Bounty 02 (IDNI/tau-testnet#42) Revision v3.

Closes ALL 5 remaining review points from `@andrei-idni` (`issuecomment-7564957818`)
on Python 3.15.2 + pinned native `IDNI/tau-lang v0.8.5 @ 6ea436e8d3113a7d90635b9d06113e5bc506176c`:

  p1  Empirical validation of `Effective(S)` vs. real native evaluator outputs across
      all 4 overlap families (2-unit guarded, 3-unit @andrei-idni `7564968740` case,
      3-unit nested thresholds, 3-unit crossing guards) in 9 distinct step orders (56 steps).
  p2  Provably sound syntactic projection gate: adversarial input-only & non-total cases
      (naive=False vs unprojected=True vs gated=True with `projection_used=False`),
      19/19 matrix agreement, and warm classification latencies (gated-projected vs
      pure-unprojected) at 1, 3, 5, and 10 units.
  p3  Elimination of Tier-1 step-skipping: real mixed-journal probe (18 entries),
      warm incremental single-block latency (0/5/10 steps), and full step-faithful
      cold replay scaling at N = 0, 10, 50, 100, 200 interleaved STEP entries.
  p4  Deterministic sidecar fault recovery on twin consensus nodes (Node A clean vs
      Node B fault-injected at Block 2 carrying BOTH a foreign-proposer `rejected_at_apply`
      rule tx AND an `o5` clause replacement): identical `state_hash`/`block_hash`,
      fail-closed `sidecar_catching_up` reads before recovery, isolated shadow
      block-replay recovery verified against `state_hash` and tip `ClauseRegistry.root()`,
      and byte-for-byte row match with Node A after recovery.
  p5  Backpressure & scaling: (5A) 5-block fast rule-changing burst proving capacity-1
      coalescing (`max_queue_depth == 1`, `< 10 ms` `stale_pending` tip reads during lag,
      1 coalesced pass instead of 5x) and (5B) clause-history scaling benchmark at
      N = 100, 1,000, 10,000, 50,000 changes comparing legacy genesis-to-tip linear fold
      vs O(log N) indexed per-account seek vs `K = 256` checkpointed full-registry fold.

Usage:
    python scripts/verify_bounty02_v3.py [--out verify_bounty02_v3.json] [--only p1,p2,p3,p4,p5]
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import sqlite3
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


# =============================================================================
# POINT 1: Empirical Validation of `Effective(S)` vs. REAL Native Evaluator
# =============================================================================
def run_p1_effective_vs_evaluator() -> Dict[str, Any]:
    _say("\n=== P1: Effective(S) vs. Real Native Evaluator (4 Families, 9 Step Orders, 56 Steps) ===")
    import tau_rule_formula as trf
    import tau_rule_view as trv
    from tau_rule_view_worker import RuleCheckWorker

    baseline, base_units = _base_units_for_engine()
    checker = RuleCheckWorker(cwd=REPO)

    families = [
        {
            "id": "FamilyA_2unit_guarded",
            "title": "2-unit guarded overlap",
            "units": [
                ("U1", "alice", "always ( o26[t]:bv[24] = { 7 }:bv[24] )."),
                ("U2", "bob", "always ( (i1[t]:bv[24] > { 100 }:bv[24]) -> (o26[t]:bv[24] = { 3 }:bv[24]) )."),
            ],
            "orders": [
                ("A1", [50, 500, 150, 50, 500]),
                ("A2", [500, 50, 500, 100, 101]),
                ("A3", [101, 100, 500, 50]),
            ],
        },
        {
            "id": "FamilyB_3unit_andrei_7564968740",
            "title": "3-unit overlap (@andrei-idni 7564968740)",
            "units": [
                ("U1", "alice", "always ( (i1[t]:bv[24] <= { 100 }:bv[24]) -> (o26[t]:bv[24] = { 7 }:bv[24]) )."),
                ("U2", "bob", "always ( o26[t]:bv[24] = { 7 }:bv[24] )."),
                ("U3", "carol", "always ( (i1[t]:bv[24] > { 100 }:bv[24]) -> (o26[t]:bv[24] = { 3 }:bv[24]) )."),
            ],
            "orders": [
                ("B1", [50, 500, 150, 50, 100, 101]),
                ("B2", [500, 100, 50, 500, 101, 50]),
            ],
        },
        {
            "id": "FamilyC_3unit_nested",
            "title": "3-unit nested thresholds",
            "units": [
                ("U1", "alice", "always ( (i1[t]:bv[24] > { 5 }:bv[24]) -> (o26[t]:bv[24] = { 7 }:bv[24]) )."),
                ("U2", "bob", "always ( (i1[t]:bv[24] > { 10 }:bv[24]) -> (o26[t]:bv[24] = { 3 }:bv[24]) )."),
                ("U3", "carol", "always ( (i1[t]:bv[24] > { 20 }:bv[24]) -> (o26[t]:bv[24] = { 9 }:bv[24]) )."),
            ],
            "orders": [
                ("C1", [3, 7, 15, 25, 15, 7, 3]),
                ("C2", [25, 15, 7, 3, 21, 11, 6, 5]),
            ],
        },
        {
            "id": "FamilyD_3unit_crossing",
            "title": "3-unit non-nested crossing guards",
            "units": [
                ("U1", "alice", "always ( (i1[t]:bv[24] > { 10 }:bv[24]) -> (o26[t]:bv[24] = { 7 }:bv[24]) )."),
                ("U2", "bob", "always ( (i1[t]:bv[24] < { 50 }:bv[24]) -> (o26[t]:bv[24] = { 3 }:bv[24]) )."),
                ("U3", "carol", "always ( (i1[t]:bv[24] > { 30 }:bv[24] && i1[t]:bv[24] < { 80 }:bv[24]) -> (o26[t]:bv[24] = { 9 }:bv[24]) )."),
            ],
            "orders": [
                ("D1", [5, 20, 40, 60, 90, 40, 20, 5]),
                ("D2", [90, 60, 40, 20, 5, 60, 40]),
            ],
        },
    ]

    total_steps = 0
    total_matches = 0
    total_pinned = 0
    family_reports: List[Dict[str, Any]] = []

    try:
        for fam in families:
            fam_id = fam["id"]
            units = fam["units"]
            spec_text = ""
            branches: List[str] = []
            eff_o26 = ""
            unit_verdicts: List[Dict[str, Any]] = []
            orders_out: List[Dict[str, Any]] = []

            for ord_idx, (order_name, inputs_seq) in enumerate(fam["orders"]):
                sess = trv._spawn_plain_worker(baseline, cwd=REPO)
                try:
                    for t, p in base_units:
                        sess.apply_rule(t, record=False, accumulate=p)
                    for lbl, _owner, utext in units:
                        sess.apply_rule(utext, record=False, accumulate=True)
                        rcpt = sess.last_receipt() or {}
                        assert rcpt.get("accepted"), f"{fam_id}/{lbl} rejected: {rcpt}"
                    sp = sess.current_spec()["spec"]
                    parsed = trf.parse_printed_spec(sp)
                    assert parsed.recognized, f"{fam_id} spec not recognized: {parsed.reason}"
                    eff_f, err = trf.build_effective_step_formula(
                        parsed, target_outputs={"o26"}, projected=True
                    )
                    assert err is None and eff_f is not None

                    if ord_idx == 0:
                        spec_text = sp
                        branches = list(parsed.branch_groups[0]) if parsed.branch_groups else []
                        eff_o26 = eff_f
                        # Run full classifier + raw disjunction comparison for every unit in this family!
                        cls = trv.classify_shared_units(
                            running_spec=sp,
                            base_units=base_units,
                            active_user_units=[
                                {"label": lbl, "owner": own, "rule_text": utext, "apply_outcome": "ACCEPTED_CHANGED"}
                                for lbl, own, utext in units
                            ],
                            check_worker=checker,
                            baseline_spec=baseline,
                            cwd=REPO,
                            projected=True,
                            also_check_unprojected=True,
                        )
                        raw_disj = " || ".join(f"( {b} )" for b in branches) if branches else eff_f
                        for urow in cls["units"]:
                            ubody = trf.extract_unit_body(urow["rule_text"])
                            r_raw = checker.valid(f"always ( ( {raw_disj} ) -> ( {ubody} ) ).")
                            unit_verdicts.append(
                                {
                                    "label": urow["label"],
                                    "rule_text": urow["rule_text"],
                                    "holds_effective": urow["holds"],
                                    "holds_unprojected": urow["unprojected_holds"],
                                    "holds_raw_disj": bool(r_raw["valid"]) if r_raw.get("ok") else None,
                                    "contributes": urow["contributes"],
                                    "status": urow["status"],
                                }
                            )

                    steps_out = []
                    for step_idx, i1_val in enumerate(inputs_seq):
                        obs = sess.evaluate({"i1": i1_val}, multi=True, record=False)
                        o26_val = _parse_int_output(obs[26])
                        # Check Effective(S) allows (i1=i1_val, o26=o26_val)
                        not_allows_f = (
                            f"always ( ! ( ( {eff_f} ) "
                            f"&& (i1[t]:bv[24] = {{ {i1_val} }}:bv[24]) "
                            f"&& (o26[t]:bv[24] = {{ {o26_val} }}:bv[24]) ) )."
                        )
                        r_na = checker.valid(not_allows_f)
                        assert r_na.get("ok"), f"allows check failed: {r_na}"
                        allowed = not bool(r_na["valid"])

                        # Check Effective(S) uniquely pins o26=o26_val at i1=i1_val
                        pins_f = (
                            f"always ( ( ( {eff_f} ) && (i1[t]:bv[24] = {{ {i1_val} }}:bv[24]) ) "
                            f"-> (o26[t]:bv[24] = {{ {o26_val} }}:bv[24]) )."
                        )
                        r_p = checker.valid(pins_f)
                        assert r_p.get("ok"), f"pins check failed: {r_p}"
                        pinned = bool(r_p["valid"])

                        total_steps += 1
                        if allowed:
                            total_matches += 1
                        if pinned:
                            total_pinned += 1
                        assert allowed, f"MISMATCH in {fam_id}/{order_name} step {step_idx}: i1={i1_val} -> o26={o26_val}"
                        steps_out.append(
                            {
                                "step": step_idx,
                                "i1": i1_val,
                                "o26": o26_val,
                                "effective_allows": allowed,
                                "effective_pins_uniquely": pinned,
                            }
                        )
                    orders_out.append(
                        {
                            "order": order_name,
                            "inputs": inputs_seq,
                            "outputs": [s["o26"] for s in steps_out],
                            "steps": steps_out,
                        }
                    )
                    _say(
                        f"  [PASS] {fam_id} {order_name}: i1={inputs_seq} -> o26={[s['o26'] for s in steps_out]} "
                        f"({len(steps_out)}/{len(steps_out)} allowed by Effective)"
                    )
                finally:
                    sess.dispose()

            family_reports.append(
                {
                    "id": fam_id,
                    "title": fam["title"],
                    "pwr_branch_count": len(branches),
                    "branches": branches,
                    "effective_o26": eff_o26,
                    "spec_sha256": trv._sha256_text(spec_text),
                    "unit_verdicts": unit_verdicts,
                    "orders": orders_out,
                }
            )
    finally:
        checker.close()

    assert total_matches == total_steps and total_steps == 56
    _say(f"  [PASS] P1 TOTAL: {total_matches}/{total_steps} steps exact match ({total_pinned} uniquely pinned, {total_steps - total_pinned} unconstrained default-0)")
    return {
        "steps_tested": total_steps,
        "exact_matches": total_matches,
        "uniquely_pinned_steps": total_pinned,
        "unconstrained_steps": total_steps - total_pinned,
        "families": family_reports,
    }


# =============================================================================
# POINT 2: Soundness-Gated Projection + Adversarial Cases + 19/19 + Warm Costs
# =============================================================================
def run_p2_projection_soundness_and_latency() -> Dict[str, Any]:
    _say("\n=== P2: Provably Sound Syntactic Projection Gate, Adversarial Cases, 19/19 Matrix & Warm Latency ===")
    import tau_rule_formula as trf
    import tau_rule_view as trv
    from tau_rule_view_worker import RuleCheckWorker

    baseline, base_units = _base_units_for_engine()
    checker = RuleCheckWorker(cwd=REPO)

    adv_defs = [
        (
            "Adv_2A_input_only",
            "always ( (i1[t]:bv[24] < { 50 }:bv[24]) && ((i1[t]:bv[24] < { 100 }:bv[24]) -> (o26[t]:bv[24] = { 7 }:bv[24])) ).",
            "always ( o26[t]:bv[24] = { 7 }:bv[24] ).",
            "always ( i1[t]:bv[24] < { 50 }:bv[24] ).",
        ),
        (
            "Adv_2B_non_total_shared_input",
            "always ( ((i1[t]:bv[24] < { 50 }:bv[24]) && (o27[t]:bv[24] = { 9 }:bv[24])) && ((i1[t]:bv[24] < { 100 }:bv[24]) -> (o26[t]:bv[24] = { 7 }:bv[24])) ).",
            "always ( o26[t]:bv[24] = { 7 }:bv[24] ).",
            "always ( (i1[t]:bv[24] < { 50 }:bv[24]) && (o27[t]:bv[24] = { 9 }:bv[24]) ).",
        ),
        (
            "Adv_2C_non_complementary_2arm",
            "always ( ((i1[t]:bv[24] < { 50 }:bv[24] && o27[t]:bv[24] = { 9 }:bv[24]) || (i1[t]:bv[24] = { 60 }:bv[24] && o27[t]:bv[24] = { 8 }:bv[24])) && ((i1[t]:bv[24] < { 100 }:bv[24]) -> (o26[t]:bv[24] = { 7 }:bv[24])) ).",
            "always ( o26[t]:bv[24] = { 7 }:bv[24] ).",
            "always ( (i1[t]:bv[24] < { 50 }:bv[24] && o27[t]:bv[24] = { 9 }:bv[24]) || (i1[t]:bv[24] = { 60 }:bv[24] && o27[t]:bv[24] = { 8 }:bv[24]) ).",
        ),
        (
            "Adv_2D_unsigned_underflow_non_total",
            "always ( (o27[t]:bv[24] < i1[t]:bv[24]) && ((i1[t]:bv[24] != { 0 }:bv[24]) -> (o26[t]:bv[24] = { 7 }:bv[24])) ).",
            "always ( o26[t]:bv[24] = { 7 }:bv[24] ).",
            "always ( o27[t]:bv[24] < i1[t]:bv[24] ).",
        ),
    ]

    adversarial_rows = []
    try:
        for name, spec_str, target_u, live_rev_u in adv_defs:
            # 1. Check naive vs unprojected vs soundness-gated on pinned tau.valid()
            req_naive = trf.build_holds_formula(
                spec_str, target_u, projected=True, unsafe_force_naive_projection=True
            )
            req_unproj = trf.build_holds_formula(spec_str, target_u, projected=False)
            req_gated = trf.build_holds_formula(spec_str, target_u, projected=True)

            res_naive = checker.valid(str(req_naive["formula"]))
            res_unproj = checker.valid(str(req_unproj["formula"]))
            res_gated = checker.valid(str(req_gated["formula"]))
            assert res_naive["ok"] and res_unproj["ok"] and res_gated["ok"]
            assert res_naive["valid"] is False, f"expected naive projection to fail on {name}"
            assert res_unproj["valid"] is True
            assert res_gated["valid"] is True
            assert req_gated["projection_used"] is False
            assert req_gated["projection_skip_reason"] is not None

            # 2. Also probe whether live tau-lang revision accepts the non-total rule
            sess = trv._spawn_plain_worker(baseline, cwd=REPO)
            try:
                for t, p in base_units:
                    sess.apply_rule(t, record=False, accumulate=p)
                sess.apply_rule(live_rev_u, record=False, accumulate=True)
                rcpt = sess.last_receipt() or {}
                live_outcome = rcpt.get("outcome")
                live_accepted = bool(rcpt.get("accepted"))
            finally:
                sess.dispose()

            row = {
                "case": name,
                "naive_projected_holds": bool(res_naive["valid"]),
                "unprojected_holds": bool(res_unproj["valid"]),
                "soundness_gated_holds": bool(res_gated["valid"]),
                "projection_used": bool(req_gated["projection_used"]),
                "projection_skip_reason": req_gated["projection_skip_reason"],
                "live_apply_accepted": live_accepted,
                "live_apply_outcome": live_outcome,
            }
            adversarial_rows.append(row)
            _say(
                f"  [PASS] {name}: naive={row['naive_projected_holds']} (unsound), "
                f"unproj={row['unprojected_holds']}, gated={row['soundness_gated_holds']} "
                f"(proj_used={row['projection_used']}, skip={row['projection_skip_reason']}, "
                f"live_apply={live_outcome})"
            )

        # Run full 19-row v2 semantic matrix under the upgraded soundness-gated projector!
        exp1_res = v2_harness.run_exp1_semantic_matrix()
        assert exp1_res["unprojected_vs_projected_all_match"] is True
        assert exp1_res["unprojected_vs_projected_rows"] == 19

        # Measure BOTH gated-projected AND pure-unprojected warm classification latencies at 1, 3, 5, 10 units!
        base_pool = trv._WarmBasePool(cwd=REPO, pool_size=4)
        all_10 = [
            {"label": "U1", "owner": "alice", "rule_text": "always ( (i1[t]:bv[24] > { 5 }:bv[24]) -> (o26[t]:bv[24] = { 7 }:bv[24]) ).", "apply_outcome": "ACCEPTED_CHANGED"},
            {"label": "U2", "owner": "bob", "rule_text": "always ( (i1[t]:bv[24] > { 10 }:bv[24]) -> (o26[t]:bv[24] = { 3 }:bv[24]) ).", "apply_outcome": "ACCEPTED_CHANGED"},
            {"label": "U3", "owner": "alice", "rule_text": "always ( o28[t]:bv[24] = { 1 }:bv[24] || o28[t]:bv[24] = { 2 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
            {"label": "U4", "owner": "bob", "rule_text": "always ( o28[t]:bv[24] = { 1 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
            {"label": "U5", "owner": "alice", "rule_text": "always ( o29[t]:bv[24] = { 1 }:bv[24] || o30[t]:bv[24] = { 1 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
            {"label": "U6", "owner": "bob", "rule_text": "always ( o29[t]:bv[24] = { 2 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
            {"label": "U7", "owner": "alice", "rule_text": "always ( o31[t]:bv[24] = { 7 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
            {"label": "U8", "owner": "bob", "rule_text": "always ( o31[t]:bv[24] = { 3 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
            {"label": "U9", "owner": "alice", "rule_text": "always ( o32[t]:bv[24] = { 7 }:bv[24] && o33[t]:bv[24] = { 9 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
            {"label": "U10", "owner": "bob", "rule_text": "always ( o32[t]:bv[24] = { 3 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
        ]

        def _top_up_pool():
            for _ in range(4):
                with base_pool._lock:
                    if len(base_pool._idle) >= 4:
                        break
                s = base_pool._build_one(baseline, base_units)
                with base_pool._lock:
                    base_pool._key = base_pool._make_key(baseline, base_units)
                    base_pool._idle.append(s)

        checker.valid("always ( T -> T ).")
        warm_scaling = []
        try:
            for k in (1, 3, 5, 10):
                sub = all_10[:k]
                spec_k = v2_harness._run_plain_units(baseline, base_units, [u["rule_text"] for u in sub])

                _top_up_pool()
                t0 = time.monotonic()
                cls_gated = trv.classify_shared_units(
                    running_spec=spec_k,
                    base_units=base_units,
                    active_user_units=sub,
                    check_worker=checker,
                    baseline_spec=baseline,
                    cwd=REPO,
                    base_pool=base_pool,
                    projected=True,
                )
                gated_total_ms = (time.monotonic() - t0) * 1000.0
                gated_holds_ms = sum(u["timings_ms"]["holds_ms"] for u in cls_gated["units"])
                gated_equiv_ms = sum(u["timings_ms"]["equiv_ms"] for u in cls_gated["units"])

                _top_up_pool()
                t1 = time.monotonic()
                cls_unproj = trv.classify_shared_units(
                    running_spec=spec_k,
                    base_units=base_units,
                    active_user_units=sub,
                    check_worker=checker,
                    baseline_spec=baseline,
                    cwd=REPO,
                    base_pool=base_pool,
                    projected=False,
                )
                unproj_total_ms = (time.monotonic() - t1) * 1000.0
                unproj_holds_ms = sum(u["timings_ms"]["holds_ms"] for u in cls_unproj["units"])
                unproj_equiv_ms = sum(u["timings_ms"]["equiv_ms"] for u in cls_unproj["units"])

                # Exact verdict agreement between gated-projected and pure-unprojected!
                assert [
                    (u["status"], u["holds"], u["contributes"]) for u in cls_gated["units"]
                ] == [
                    (u["status"], u["holds"], u["contributes"]) for u in cls_unproj["units"]
                ]

                row = {
                    "units": k,
                    "gated_projected_total_ms": round(gated_total_ms, 2),
                    "gated_projected_holds_ms": round(gated_holds_ms, 2),
                    "gated_projected_equiv_ms": round(gated_equiv_ms, 2),
                    "pure_unprojected_total_ms": round(unproj_total_ms, 2),
                    "pure_unprojected_holds_ms": round(unproj_holds_ms, 2),
                    "pure_unprojected_equiv_ms": round(unproj_equiv_ms, 2),
                    "all_verdicts_identical": True,
                    "all_units_projected": all(u["projection_used"] for u in cls_gated["units"]),
                }
                warm_scaling.append(row)
                _say(
                    f"  [PASS] k={k:2d} units: gated_proj={gated_total_ms:7.1f} ms "
                    f"(holds={gated_holds_ms:6.1f} ms), pure_unproj={unproj_total_ms:7.1f} ms "
                    f"(holds={unproj_holds_ms:6.1f} ms), verdicts_identical=True"
                )
        finally:
            base_pool.clear()
    finally:
        checker.close()

    return {
        "adversarial_closed": True,
        "adversarial_cases": adversarial_rows,
        "matrix_19_rows_verified": exp1_res["unprojected_vs_projected_rows"],
        "matrix_19_all_agree": exp1_res["unprojected_vs_projected_all_match"],
        "warm_scaling_gated_vs_unprojected": warm_scaling,
    }


# =============================================================================
# POINT 3: Eliminate Tier-1 Step-Skipping — Step-Faithful + Warm Incremental
# =============================================================================
def run_p3_step_faithful_replay() -> Dict[str, Any]:
    _say("\n=== P3: Step-Faithful Replay (Tier-1 Eliminated), Mixed-Journal Probe & Scaling (0..200 Steps) ===")
    import tau_journal
    import tau_rule_view as trv

    baseline, base_units = _base_units_for_engine()

    # 1. Mixed-journal probe (18 entries: 5 base + 5 guarded/disjunctive revisions + 8 interleaved concrete steps!)
    mixed_rules = [
        "always ( (i1[t]:bv[24] > { 5 }:bv[24]) -> (o26[t]:bv[24] = { 7 }:bv[24]) ).",
        "always ( (i1[t]:bv[24] > { 10 }:bv[24]) -> (o26[t]:bv[24] = { 3 }:bv[24]) ).",
        "always ( (i1[t]:bv[24] > { 20 }:bv[24]) -> (o26[t]:bv[24] = { 9 }:bv[24]) ).",
        "always ( o28[t]:bv[24] = { 1 }:bv[24] || o28[t]:bv[24] = { 2 }:bv[24] ).",
        "always ( (i1[t]:bv[24] <= { 10 }:bv[24]) -> (o28[t]:bv[24] = { 1 }:bv[24]) ).",
    ]
    step_inputs_between = [
        [{1: "3"}, {1: "7"}],
        [{1: "15"}, {1: "7"}],
        [{1: "25"}, {1: "15"}],
        [{1: "5"}],
        [{1: "50"}],
    ]

    live_sess = trv._spawn_plain_worker(baseline, cwd=REPO)
    j_mixed = tau_journal.Journal(authoritative=True)
    block_slices: List[List[tau_journal.JournalEntry]] = []
    try:
        for t, p in base_units:
            live_sess.apply_rule(t, record=False, accumulate=p)
            rc = live_sess.last_receipt() or {}
            j_mixed.record(
                tau_journal.REVISION,
                phase=tau_journal.PHASE_APPLY,
                rule_text=t,
                target=0,
                outcome=rc.get("outcome"),
                result=rc.get("outputs"),
                accumulate=p,
            )
        block_slices.append(list(j_mixed.entries()))
        for r_text, steps_list in zip(mixed_rules, step_inputs_between):
            live_sess.apply_rule(r_text, record=False, accumulate=True)
            rc = live_sess.last_receipt() or {}
            assert rc.get("accepted"), f"mixed rule rejected: {rc}"
            j_mixed.record(
                tau_journal.REVISION,
                phase=tau_journal.PHASE_APPLY,
                rule_text=r_text,
                target=0,
                outcome=rc.get("outcome"),
                result=rc.get("outputs"),
                accumulate=True,
            )
            for inp in steps_list:
                obs = live_sess.evaluate(inp, multi=True, record=False)
                j_mixed.record(
                    tau_journal.STEP,
                    phase=tau_journal.PHASE_APPLY,
                    inputs=inp,
                    result=obs,
                )
            block_slices.append(list(j_mixed.entries()))
        live_spec = live_sess.current_spec()["spec"]
        live_sha = trv._sha256_text(live_spec)
    finally:
        live_sess.dispose()

    entries_mixed = j_mixed.entries()

    # 1a. Full step-faithful replay
    sf = trv.replay_canonical_step_faithful(
        entries_mixed, baseline_spec=baseline, cwd=REPO, keep_session=False
    )
    assert sf["ok"] is True
    assert sf["skipped_steps"] == 0
    assert sf["spec_sha256"] == live_sha

    # 1b. Warm incremental worker block-by-block stepping across all 5 rule blocks
    warm = trv._WarmCanonicalWorker(cwd=REPO)
    inc_latencies = []
    try:
        for idx, sl in enumerate(block_slices):
            r = warm.sync_and_read_spec(sl, block_hash=f"{idx:064x}", baseline_spec=baseline)
            assert r["ok"] is True
            assert r["skipped_steps"] == 0
            if idx > 0:
                assert r["replay_mode_used"] == "warm_incremental"
                inc_latencies.append(
                    {
                        "block_index": idx,
                        "delta_entries": r["replayed_entries"],
                        "elapsed_ms": r["elapsed_ms"],
                    }
                )
        assert r["spec_sha256"] == live_sha
    finally:
        warm.replace("done")

    # 1c. Diagnostic step-skipped replay (harness-only probe, NOT in production code!)
    # Check honestly whether our synthetic 18-entry mixed journal diverged under step-skipping
    # AND whether the final printed spec happened to match even after the revision-pick divergence!
    diag_sess = trv._spawn_plain_worker(baseline, cwd=REPO)
    skipped_fp_mismatch = False
    skipped_fp_error = None
    skipped_spec_equal = False
    try:
        for e in entries_mixed:
            if e.kind == tau_journal.STEP:
                continue
            try:
                trv._apply_and_verify_entry(diag_sess, e)
            except tau_journal.DivergenceError as exc:
                if not skipped_fp_mismatch:
                    skipped_fp_mismatch = True
                    skipped_fp_error = str(exc)
        sp_skip = diag_sess.current_spec()["spec"]
        skipped_spec_equal = trv._sha256_text(sp_skip) == live_sha
    finally:
        diag_sess.dispose()

    _say(
        f"  [PASS] Mixed 18-entry journal: full_step_faithful matches live 100% ({sf['elapsed_ms']} ms, "
        f"replayed={sf['replayed_entries']}, skipped=0); warm_incremental matches live 100% "
        f"(per-block={[x['elapsed_ms'] for x in inc_latencies]} ms); "
        f"diagnostic step-skipped fp_mismatch={skipped_fp_mismatch} ({skipped_fp_error}), spec_equal={skipped_spec_equal}"
    )

    # 2. Measure warm incremental single-block latency with 1 revision + (0, 5, 10) steps
    warm_block_scaling = []
    for k_steps in (0, 5, 10):
        s_live = trv._spawn_plain_worker(baseline, cwd=REPO)
        j_b = tau_journal.Journal(authoritative=True)
        try:
            for t, p in base_units:
                s_live.apply_rule(t, record=False, accumulate=p)
                rc = s_live.last_receipt() or {}
                j_b.record(
                    tau_journal.REVISION, phase=tau_journal.PHASE_APPLY,
                    rule_text=t, target=0, outcome=rc.get("outcome"),
                    result=rc.get("outputs"), accumulate=p,
                )
            prefix_entries = list(j_b.entries())
            r_new = "always ( (i1[t]:bv[24] > { 5 }:bv[24]) -> (o26[t]:bv[24] = { 7 }:bv[24]) )."
            s_live.apply_rule(r_new, record=False, accumulate=True)
            rc = s_live.last_receipt() or {}
            j_b.record(
                tau_journal.REVISION, phase=tau_journal.PHASE_APPLY,
                rule_text=r_new, target=0, outcome=rc.get("outcome"),
                result=rc.get("outputs"), accumulate=True,
            )
            for si in range(k_steps):
                inp = {1: str((si % 12) + 1)}
                obs = s_live.evaluate(inp, multi=True, record=False)
                j_b.record(tau_journal.STEP, phase=tau_journal.PHASE_APPLY, inputs=inp, result=obs)
            after_entries = list(j_b.entries())
            expected_sha = trv._sha256_text(s_live.current_spec()["spec"])
        finally:
            s_live.dispose()

        w = trv._WarmCanonicalWorker(cwd=REPO)
        try:
            r0 = w.sync_and_read_spec(prefix_entries, block_hash="a" * 64, baseline_spec=baseline)
            assert r0["ok"]
            r1 = w.sync_and_read_spec(after_entries, block_hash="b" * 64, baseline_spec=baseline)
            assert r1["ok"] and r1["replay_mode_used"] == "warm_incremental"
            assert r1["spec_sha256"] == expected_sha
            warm_block_scaling.append(
                {
                    "block_steps": k_steps,
                    "delta_entries": r1["replayed_entries"],
                    "warm_incremental_ms": r1["elapsed_ms"],
                }
            )
            _say(f"  [PASS] Warm incremental single block (1 rev + {k_steps:2d} steps): {r1['elapsed_ms']:6.2f} ms")
        finally:
            w.replace("done")

    # 3. Cold full step-faithful replay scaling at N = 0, 10, 50, 100, 200 steps
    cold_rules = [
        "always ( (i1[t]:bv[24] > { 5 }:bv[24]) -> (o26[t]:bv[24] = { 7 }:bv[24]) ).",
        "always ( (i1[t]:bv[24] > { 10 }:bv[24]) -> (o26[t]:bv[24] = { 3 }:bv[24]) ).",
        "always ( o27[t]:bv[24] = { 9 }:bv[24] ).",
    ]
    cold_scaling = []
    for n_steps in (0, 10, 50, 100, 200):
        s_live = trv._spawn_plain_worker(baseline, cwd=REPO)
        j_c = tau_journal.Journal(authoritative=True)
        try:
            for t, p in base_units:
                s_live.apply_rule(t, record=False, accumulate=p)
                rc = s_live.last_receipt() or {}
                j_c.record(
                    tau_journal.REVISION, phase=tau_journal.PHASE_APPLY,
                    rule_text=t, target=0, outcome=rc.get("outcome"),
                    result=rc.get("outputs"), accumulate=p,
                )
            for ri, rt in enumerate(cold_rules):
                s_live.apply_rule(rt, record=False, accumulate=True)
                rc = s_live.last_receipt() or {}
                j_c.record(
                    tau_journal.REVISION, phase=tau_journal.PHASE_APPLY,
                    rule_text=rt, target=0, outcome=rc.get("outcome"),
                    result=rc.get("outputs"), accumulate=True,
                )
                here = n_steps // len(cold_rules) + (1 if ri < (n_steps % len(cold_rules)) else 0)
                for si in range(here):
                    inp = {1: str((si % 15) + 1)}
                    obs = s_live.evaluate(inp, multi=True, record=False)
                    j_c.record(tau_journal.STEP, phase=tau_journal.PHASE_APPLY, inputs=inp, result=obs)
            exp_sha = trv._sha256_text(s_live.current_spec()["spec"])
            ents = j_c.entries()
        finally:
            s_live.dispose()

        res = trv.replay_canonical_step_faithful(
            ents, baseline_spec=baseline, cwd=REPO, keep_session=False
        )
        assert res["ok"] and res["skipped_steps"] == 0 and res["spec_sha256"] == exp_sha
        cold_scaling.append(
            {
                "interleaved_steps": n_steps,
                "replayed_entries": res["replayed_entries"],
                "replayed_steps": res["replayed_steps"],
                "skipped_steps": res["skipped_steps"],
                "cold_step_faithful_ms": res["elapsed_ms"],
                "spec_matches_live": True,
            }
        )
        _say(f"  [PASS] Cold step-faithful replay N={n_steps:3d} steps: {res['elapsed_ms']:7.1f} ms (skipped=0, exact match)")

    return {
        "tier1_step_skipping_eliminated": True,
        "mixed_journal_entries": len(entries_mixed),
        "mixed_journal_step_faithful_matches_live": True,
        "mixed_journal_warm_incremental_matches_live": True,
        "mixed_journal_warm_incremental_blocks": inc_latencies,
        "diagnostic_step_skipped_fp_mismatch": skipped_fp_mismatch,
        "diagnostic_step_skipped_fp_error": skipped_fp_error,
        "diagnostic_step_skipped_spec_equal": skipped_spec_equal,
        "warm_incremental_single_block_scaling": warm_block_scaling,
        "cold_step_faithful_scaling": cold_scaling,
    }


# =============================================================================
# POINT 4: Deterministic Sidecar Fault Recovery on Twin Consensus Nodes
# =============================================================================
def run_p4_sidecar_fault_recovery() -> Dict[str, Any]:
    _say("\n=== P4: Twin-Node Sidecar Fault Injection -> Fail-Closed Reads -> Shadow Block-Replay Recovery ===")
    tmp = tempfile.mkdtemp(prefix="bounty02_v3_p4_")
    keys = v2_harness._make_keys()
    try:
        treeA = os.path.join(tmp, "nodeA_clean")
        treeB = os.path.join(tmp, "nodeB_fault")
        v2_harness._export_worktree(REPO, treeA)
        v2_harness._export_worktree(REPO, treeB)
        for tr in (treeA, treeB):
            v2_harness._make_genesis(
                tr,
                keys,
                validators=["minerA", "minerB"],
                accounts={"minerA": 100_000, "minerB": 100_000, "alice": 100_000, "bob": 100_000},
            )

        # Build 3 signed canonical blocks once on a clean proposer helper, then import the EXACT SAME
        # 3 signed blocks on BOTH clean Node A AND fault-injected Node B (where Node B injects a
        # sidecar write fault strictly during Block #2!).
        # Block 1: Alice registers o5 clause #1 + valid shared rule o25 = 1
        # Block 2 (FAULT ON NODE B!):
        #   tx0: Foreign-proposer (minerA) included Bob's UNSAT rule tx -> `rejected_at_apply`!
        #   tx1: Alice replaces her o5 clause (clause update #2)!
        # Block 3 (fault cleared BEFORE recovery!): Bob submits valid shared rule o26 = 7
        tx_b1_clause = v2_harness._sign_tx(
            keys, "alice", seq=0,
            ops={"0": "always ( (i1[t]:bv[24] > { 500 }:bv[24]) ? (o5[t]:bv[24] = { 0 }:bv[24]) : (o5[t]:bv[24] = { 1 }:bv[24]) )."},
            tip_height=0,
        )
        tx_b1_rule = v2_harness._sign_tx(
            keys, "alice", seq=1,
            ops={"0": "always ( o25[t]:bv[24] = { 1 }:bv[24] )."},
            tip_height=0,
        )
        tx_b2_rejected = v2_harness._sign_tx(
            keys, "bob", seq=0,
            ops={"0": "always ( o35[t]:bv[24] = { 1 }:bv[24] && o35[t]:bv[24] = { 2 }:bv[24] )."},
            tip_height=1,
        )
        tx_b2_clause_replace = v2_harness._sign_tx(
            keys, "alice", seq=2,
            ops={"0": "always ( (i1[t]:bv[24] > { 200 }:bv[24]) ? (o5[t]:bv[24] = { 0 }:bv[24]) : (o5[t]:bv[24] = { 1 }:bv[24]) )."},
            tip_height=1,
        )
        tx_b3_rule = v2_harness._sign_tx(
            keys, "bob", seq=0,  # bob's seq stayed 0 because tx_b2_rejected was rejected_at_apply!
            ops={"0": "always ( o26[t]:bv[24] = { 7 }:bv[24] )."},
            tip_height=2,
        )

        # Helper script executed in isolated subprocess per node (clean process-global state!).
        node_driver = r"""
import hashlib, json, os, sqlite3, sys, time
import block as block_mod
import chain_state, db, tau_authority, tau_proposal, tau_rule_view
from commands import gettxstatus
from consensus.engine import TauConsensusEngine
from consensus.state import TauStateSnapshot
from py_ecc.bls import G2Basic
from types import SimpleNamespace

mode = sys.argv[1]  # "build_and_apply_clean" | "import_fault_and_recover"
tree = sys.argv[2]
proposer_sk = int(sys.argv[3], 16)
proposer_pk = sys.argv[4]
payload_path = sys.argv[5]
out_path = sys.argv[6]

os.chdir(tree)
import config as cfg_mod
cfg_mod.STRING_DB_PATH = os.path.join(tree, "data", "node.db")
db._db_conn = None
db.init_db()
chain_state.initialize_persistent_state(os.path.join(tree, "data", "genesis.json"), authority=True)
owner = tau_authority.owner()
owner.initialize(baseline=tau_authority.program_baseline())

svc = tau_rule_view.service()
container = SimpleNamespace(db=db, chain_state=chain_state, rule_view=svc)

def _build_signed_block(txs):
    head = db.get_canonical_head_block()
    parent_num = int(head["header"]["block_number"])
    parent_hash = head["block_hash"]
    ts = max(int(time.time()), int(head["header"]["timestamp"]) + 1)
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
    cand_rules = [
        (t.get("operations") or {}).get("0")
        for t in txs
        if isinstance(t, dict) and isinstance((t.get("operations") or {}).get("0"), str)
    ]
    prop = owner.build_proposal(candidate_rules=cand_rules, label=f"p4-build-{parent_num+1}")
    try:
        with tau_proposal.boundary(prop, label=f"p4-build-{parent_num+1}"):
            res = engine.apply_block(active_view, cand, parent_snap, session=prop.session, proposal=prop)
            next_sh = res.next_snapshot.state_hash
    finally:
        prop.dispose()

    final_blk = block_mod.Block.create(
        block_number=parent_num + 1,
        previous_hash=parent_hash,
        transactions=txs,
        proposer_pubkey=proposer_pk,
        state_hash=next_sh,
        timestamp=ts,
    )
    digest = hashlib.sha256(final_blk.header.canonical_bytes()).digest()
    final_blk.consensus_proof = G2Basic.Sign(proposer_sk, digest).hex()
    return final_blk

def _dump_sidecar_tables():
    conn = sqlite3.connect(svc.store.path)
    try:
        outcomes = conn.execute(
            "SELECT tx_hash, block_hash, block_number, tx_index, sender_pubkey, tx_type, rule_text, apply_outcome, rule_outcome, reject_reason "
            "FROM rule_view_outcomes_v1 ORDER BY block_number ASC, tx_index ASC"
        ).fetchall()
        clauses = conn.execute(
            "SELECT block_hash, block_number, tx_hash, acceptor_pubkey, target_stream, action, prev_body, new_body "
            "FROM clause_history_v1 ORDER BY block_number ASC, id ASC"
        ).fetchall()
        cps = conn.execute(
            "SELECT block_hash, block_number, parent_hash, prev_clause_root, post_clause_root "
            "FROM clause_checkpoints_v1 ORDER BY block_number ASC"
        ).fetchall()
        return {"outcomes": outcomes, "clause_history": clauses, "clause_checkpoints": cps}
    finally:
        conn.close()

try:
    with open(payload_path, "r", encoding="utf-8") as fh:
        payload = json.load(fh)

    if mode == "build_and_apply_clean":
        blocks_serialized = []
        hashes = []
        for txs in payload["block_txs"]:
            blk = _build_signed_block(txs)
            assert chain_state.process_new_block(blk) is True
            blocks_serialized.append(blk.to_dict())
            hashes.append({"height": blk.header.block_number, "block_hash": blk.block_hash, "state_hash": blk.header.state_hash})
        svc.wait_tip_worker_idle(timeout=30.0)
        rej_tx_hash = block_mod.compute_tx_hash(payload["block_txs"][1][0]).lower()
        ar_h2 = svc.get_active_rules(db_mod=db, chain_state_mod=chain_state, block_selector="2", deadline_s=None)
        ar_tip = svc.get_active_rules(db_mod=db, chain_state_mod=chain_state, block_selector="tip", deadline_s=None)
        ts_rej = json.loads(gettxstatus.execute(f"gettxstatus {rej_tx_hash}", container))["data"]
        result = {
            "blocks": blocks_serialized,
            "hashes": hashes,
            "rej_tx_hash": rej_tx_hash,
            "tables": _dump_sidecar_tables(),
            "ar_h2_clause_status": ar_h2["account_clauses"]["clauses_status"],
            "ar_tip_complete": ar_tip["complete"],
            "ts_rej": ts_rej,
        }
    else:
        # Node B: import exact same 3 blocks, injecting a sidecar write fault ONLY at Block #2!
        blocks_in = payload["blocks"]
        rej_tx_hash = payload["rej_tx_hash"]
        hashes = []
        for idx, bdict in enumerate(blocks_in):
            blk = block_mod.Block.from_dict(bdict)
            if blk.header.block_number == 2:
                svc.store.set_fault_hook(
                    lambda _op: (_ for _ in ()).throw(sqlite3.OperationalError("injected_disk_full_block_2"))
                )
            else:
                svc.store.set_fault_hook(None)
            ok = chain_state.process_new_block(blk)
            assert ok is True, f"Node B failed to commit block #{blk.header.block_number}"
            hashes.append({"height": blk.header.block_number, "block_hash": blk.block_hash, "state_hash": blk.header.state_hash})
        svc.store.set_fault_hook(None)
        svc.wait_tip_worker_idle(timeout=30.0)

        # BEFORE RECOVERY: verify fail-closed reads!
        sync_before = svc.store.get_sync_status(canonical_head_height=3)
        ar_tip_before = svc.get_active_rules(db_mod=db, chain_state_mod=chain_state, block_selector="tip", deadline_s=None)
        ar_h2_before = svc.get_active_rules(db_mod=db, chain_state_mod=chain_state, block_selector="2", deadline_s=None)
        ts_rej_before = json.loads(gettxstatus.execute(f"gettxstatus {rej_tx_hash}", container))["data"]

        # TRIGGER SHADOW BLOCK-REPLAY RECOVERY!
        rec_report = svc.recover_sidecar_gap(db_mod=db, chain_state_mod=chain_state)
        assert rec_report["ok"] and rec_report["recovered"], f"recovery failed: {rec_report}"

        # AFTER RECOVERY: verify complete authoritative reads + exact tables!
        sync_after = svc.store.get_sync_status(canonical_head_height=3)
        ar_tip_after = svc.get_active_rules(db_mod=db, chain_state_mod=chain_state, block_selector="tip", deadline_s=None)
        ar_h2_after = svc.get_active_rules(db_mod=db, chain_state_mod=chain_state, block_selector="2", deadline_s=None)
        ts_rej_after = json.loads(gettxstatus.execute(f"gettxstatus {rej_tx_hash}", container))["data"]

        result = {
            "hashes": hashes,
            "sync_before": sync_before,
            "ar_tip_before": {
                "complete": ar_tip_before["complete"],
                "outcomes_status": ar_tip_before["outcomes_status"],
                "sidecar_synced_height": ar_tip_before["sidecar_synced_height"],
                "canonical_head_height": ar_tip_before["canonical_head_height"],
                "missing_height_range": ar_tip_before["missing_height_range"],
                "rejected_at_apply": ar_tip_before["rejected_at_apply"],
                "clauses_status": ar_tip_before["account_clauses"]["clauses_status"],
            },
            "ar_h2_before": {
                "complete": ar_h2_before["complete"],
                "outcomes_status": ar_h2_before["outcomes_status"],
                "clauses_status": ar_h2_before["account_clauses"]["clauses_status"],
                "o5": ar_h2_before["account_clauses"]["o5"],
                "rejected_at_apply": ar_h2_before["rejected_at_apply"],
            },
            "ts_rej_before": ts_rej_before,
            "recovery_report": rec_report,
            "sync_after": sync_after,
            "ar_tip_after": {
                "complete": ar_tip_after["complete"],
                "outcomes_status": ar_tip_after["outcomes_status"],
                "rejected_at_apply_count": len(ar_tip_after["rejected_at_apply"] or []),
                "rejected_tx_hashes": [r["tx_hash"] for r in (ar_tip_after["rejected_at_apply"] or [])],
            },
            "ar_h2_after": {
                "complete": ar_h2_after["complete"],
                "outcomes_status": ar_h2_after["outcomes_status"],
                "clauses_status": ar_h2_after["account_clauses"]["clauses_status"],
                "o5": ar_h2_after["account_clauses"]["o5"],
                "rejected_tx_hashes": [r["tx_hash"] for r in (ar_h2_after["rejected_at_apply"] or [])],
            },
            "ts_rej_after": ts_rej_after,
            "tables": _dump_sidecar_tables(),
        }

    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(result, fh)
finally:
    svc.close()
    owner.dispose()
"""

        def _run_node(mode: str, tree: str, payload: dict) -> dict:
            in_p = os.path.join(tree, "p4_in.json")
            out_p = os.path.join(tree, "p4_out.json")
            with open(in_p, "w", encoding="utf-8") as fh:
                json.dump(payload, fh)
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
            proc = subprocess.run(
                [
                    PYTHON,
                    "-c",
                    node_driver,
                    mode,
                    tree,
                    format(keys["minerA"]["sk"], "064x"),
                    keys["minerA"]["pk"],
                    in_p,
                    out_p,
                ],
                cwd=tree,
                env=env,
                capture_output=True,
                text=True,
                timeout=180,
            )
            if proc.returncode != 0:
                raise RuntimeError(
                    f"P4 node driver ({mode}) failed rc={proc.returncode}:\nSTDOUT:\n{proc.stdout[-2000:]}\nSTDERR:\n{proc.stderr[-2000:]}"
                )
            with open(out_p, "r", encoding="utf-8") as fh:
                return json.load(fh)

        # Run Node A (clean reference)
        resA = _run_node(
            "build_and_apply_clean",
            treeA,
            {
                "block_txs": [
                    [tx_b1_clause, tx_b1_rule],
                    [tx_b2_rejected, tx_b2_clause_replace],
                    [tx_b3_rule],
                ]
            },
        )
        # Run Node B (sidecar write fault injected on Block #2, then shadow recovery!)
        resB = _run_node(
            "import_fault_and_recover",
            treeB,
            {"blocks": resA["blocks"], "rej_tx_hash": resA["rej_tx_hash"]},
        )

        # 1. Consensus identity across ALL 3 blocks despite Block #2 sidecar fault on Node B!
        assert resA["hashes"] == resB["hashes"], f"Consensus hash divergence: A={resA['hashes']} B={resB['hashes']}"

        # 2. Fail-closed reads BEFORE recovery on Node B!
        assert resB["sync_before"]["synced_height"] == 1
        assert resB["sync_before"]["lagging"] is True
        assert resB["sync_before"]["missing_height_range"] == [2, 3]
        assert resB["ar_tip_before"]["complete"] is False
        assert resB["ar_tip_before"]["outcomes_status"] == "sidecar_catching_up"
        assert resB["ar_tip_before"]["rejected_at_apply"] is None
        assert resB["ar_tip_before"]["clauses_status"] == "authoritative_live_registry"
        assert resB["ar_h2_before"]["complete"] is False
        assert resB["ar_h2_before"]["clauses_status"] == "sidecar_catching_up"
        assert resB["ar_h2_before"]["o5"] is None
        assert resB["ar_h2_before"]["rejected_at_apply"] is None
        assert resB["ts_rej_before"]["complete"] is False
        assert resB["ts_rej_before"]["apply_outcome"] == "sidecar_catching_up"

        # 3. Byte-for-byte identical recovered tables between Node B and clean Node A!
        assert resB["tables"]["outcomes"] == resA["tables"]["outcomes"], (
            f"Recovered outcomes mismatch:\nA={resA['tables']['outcomes']}\nB={resB['tables']['outcomes']}"
        )
        assert resB["tables"]["clause_history"] == resA["tables"]["clause_history"], (
            f"Recovered clause_history mismatch:\nA={resA['tables']['clause_history']}\nB={resB['tables']['clause_history']}"
        )
        # Checkpoints for blocks 1..3 match byte-for-byte (genesis 0 may also be written by recovery)
        cps_a_13 = [c for c in resA["tables"]["clause_checkpoints"] if c[1] >= 1]
        cps_b_13 = [c for c in resB["tables"]["clause_checkpoints"] if c[1] >= 1]
        assert cps_b_13 == cps_a_13

        # 4. Complete authoritative reads AFTER recovery on Node B!
        assert resB["sync_after"]["synced_height"] == 3
        assert resB["sync_after"]["lagging"] is False
        assert resB["ar_tip_after"]["complete"] is True
        assert resA["rej_tx_hash"] in resB["ar_tip_after"]["rejected_tx_hashes"]
        assert resB["ar_h2_after"]["complete"] is True
        assert resB["ar_h2_after"]["clauses_status"] == "verified_against_tip_root"
        assert resB["ts_rej_after"]["complete"] is True
        assert resB["ts_rej_after"]["apply_outcome"] == "rejected_at_apply"

        _say(
            f"  [PASS] P4 Twin-Node Sidecar Recovery: consensus hashes identical across all 3 blocks; "
            f"before recovery tip/h2/gettxstatus failed closed (`sidecar_catching_up`, rejected_at_apply=None); "
            f"shadow recovery ({resB['recovery_report']['elapsed_ms']} ms) restored ALL outcomes & clause_history "
            f"byte-for-byte matching Node A (tip root {resB['recovery_report']['verified_tip_clause_root'][:16]}... verified)!"
        )
        return {
            "verified": True,
            "consensus_hashes_identical": True,
            "block_hashes": resA["hashes"],
            "rejected_tx_hash": resA["rej_tx_hash"],
            "before_recovery": {
                "sync": resB["sync_before"],
                "tip_read": resB["ar_tip_before"],
                "height2_read": resB["ar_h2_before"],
                "gettxstatus": resB["ts_rej_before"],
            },
            "recovery_report": resB["recovery_report"],
            "after_recovery": {
                "sync": resB["sync_after"],
                "tip_read": resB["ar_tip_after"],
                "height2_read": resB["ar_h2_after"],
                "gettxstatus": resB["ts_rej_after"],
                "outcomes_byte_identical_to_clean_node": True,
                "clause_history_byte_identical_to_clean_node": True,
                "checkpoints_byte_identical_to_clean_node": True,
            },
        }
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


# =============================================================================
# POINT 5: Burst Coalescing (5A) + Clause History Scaling Benchmark (5B)
# =============================================================================
def run_p5_backpressure_and_clause_scaling() -> Dict[str, Any]:
    _say("\n=== P5A: Fast 5-Block Rule-Changing Burst Coalescing (Capacity-1 Queue + <10ms Stale Tip Read) ===")
    tmp = tempfile.mkdtemp(prefix="bounty02_v3_p5_")
    keys = v2_harness._make_keys()
    try:
        tree = os.path.join(tmp, "burst_node")
        v2_harness._export_worktree(REPO, tree)
        v2_harness._make_genesis(
            tree,
            keys,
            validators=["minerA"],
            accounts={"minerA": 100_000, "alice": 100_000, "bob": 100_000},
        )

        # Build 6 signed rule-changing blocks in an isolated subprocess, commit block 1, wait for
        # tip classification to complete, then burst Blocks 2..6 in < 1s and verify:
        #   - consensus commit / on_block_committed never blocks,
        #   - max_queue_depth == 1,
        #   - tip RPC during lag returns in < 10 ms with `classification_state == "stale_pending"`,
        #   - background worker completes tip height #6 in 1 coalesced pass (not 5x)!
        burst_txs = [
            v2_harness._sign_tx(
                keys, "alice", seq=i,
                ops={"0": f"always ( o{26 + i}[t]:bv[24] = {{ {i + 1} }}:bv[24] )."},
                tip_height=i,
            )
            for i in range(6)
        ]

        burst_driver = r"""
import hashlib, json, os, sys, time
import block as block_mod
import chain_state, db, tau_authority, tau_proposal, tau_rule_view
from consensus.engine import TauConsensusEngine
from consensus.state import TauStateSnapshot
from py_ecc.bls import G2Basic

tree = sys.argv[1]
proposer_sk = int(sys.argv[2], 16)
proposer_pk = sys.argv[3]
txs = json.loads(sys.argv[4])
out_path = sys.argv[5]

os.chdir(tree)
import config as cfg_mod
cfg_mod.STRING_DB_PATH = os.path.join(tree, "data", "node.db")
db._db_conn = None
db.init_db()
chain_state.initialize_persistent_state(os.path.join(tree, "data", "genesis.json"), authority=True)
owner = tau_authority.owner()
owner.initialize(baseline=tau_authority.program_baseline())

svc = tau_rule_view.service()

def _mine_one(tx, *, schedule_bg=True):
    head = db.get_canonical_head_block()
    parent_num = int(head["header"]["block_number"])
    parent_hash = head["block_hash"]
    ts = max(int(time.time()), int(head["header"]["timestamp"]) + 1)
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
        transactions=[tx],
        proposer_pubkey=proposer_pk,
        timestamp=ts,
    )
    prop = owner.build_proposal(candidate_rules=[(tx.get("operations") or {}).get("0")], label=f"b-{parent_num+1}")
    try:
        with tau_proposal.boundary(prop, label=f"b-{parent_num+1}"):
            res = engine.apply_block(active_view, cand, parent_snap, session=prop.session, proposal=prop)
            next_sh = res.next_snapshot.state_hash
    finally:
        prop.dispose()

    blk = block_mod.Block.create(
        block_number=parent_num + 1,
        previous_hash=parent_hash,
        transactions=[tx],
        proposer_pubkey=proposer_pk,
        state_hash=next_sh,
        timestamp=ts,
    )
    digest = hashlib.sha256(blk.header.canonical_bytes()).digest()
    blk.consensus_proof = G2Basic.Sign(proposer_sk, digest).hex()
    assert chain_state.process_new_block(blk) is True
    return blk

try:
    # 1. Commit Block #1 and let tip classification complete cleanly!
    b1 = _mine_one(txs[0])
    assert svc.wait_tip_worker_idle(timeout=30.0)
    ar1 = svc.get_active_rules(db_mod=db, chain_state_mod=chain_state, block_selector="tip")
    assert ar1["chain"]["classification_state"] == "complete"
    assert ar1["chain"]["classified_at_height"] == 1
    passes_before_burst = svc.coalescing_stats()["completed_tip_passes"]

    # 2. Pre-build 5 signed rule-changing blocks (Blocks 2..6) on a separate clean
    # builder pass? Simpler: build each signed block's payload once and measure BOTH
    # total block-apply arrival time AND pure `on_block_committed` enqueue time!
    # Wait: even better, we can pre-build Blocks 2..6 in-memory using a single
    # isolated shadow proposer snapshot so importing all 5 signed blocks into
    # `chain_state.process_new_block` runs in ONE tight burst (< 1s)!
    head1 = db.get_canonical_head_block()
    cview1 = chain_state.committed_view()
    sim_bals = dict(cview1.balances)
    sim_seqs = dict(cview1.sequences)
    sim_lts = dict(getattr(chain_state, "_last_transfer_ts", {}) or {})
    sim_lm = cview1.lifecycle
    sim_app = cview1.application_rules or ""
    sim_cons = cview1.consensus_rules or ""
    sim_cid = cview1.active_consensus_id
    sim_prev_hash = head1["block_hash"]
    sim_prev_sh = head1["header"].get("state_hash") or ""
    sim_ts = int(head1["header"]["timestamp"])
    presigned_burst_blocks = []
    engine_sim = TauConsensusEngine()

    for idx in range(1, 6):
        tx = txs[idx]
        h_num = idx + 1
        sim_ts = max(int(time.time()), sim_ts + 1)
        p_snap = TauStateSnapshot(
            state_hash=sim_prev_sh,
            tau_bytes=sim_app.encode("utf-8"),
            metadata={
                "balances": dict(sim_bals),
                "sequence_numbers": dict(sim_seqs),
                "last_transfer_ts": dict(sim_lts),
                "lifecycle_manager": sim_lm,
                "active_consensus_id": sim_cid,
                "consensus_rules_state": sim_cons,
            },
        )
        av = engine_sim.derive_active_consensus(p_snap, h_num)
        cand = block_mod.Block.create(
            block_number=h_num,
            previous_hash=sim_prev_hash,
            transactions=[tx],
            proposer_pubkey=proposer_pk,
            timestamp=sim_ts,
        )
        # Apply on a disposable proposal rooted at current committed state? No, each block
        # adds a disjoint output stream o27..o31, so a single proposal chain computes exact state_hash!
        prop = owner.build_proposal(candidate_rules=[(tx.get("operations") or {}).get("0")], label=f"pre-{h_num}")
        try:
            with tau_proposal.boundary(prop, label=f"pre-{h_num}"):
                res = engine_sim.apply_block(av, cand, p_snap, session=prop.session, proposal=prop)
                next_snap = res.next_snapshot
        finally:
            prop.dispose()
        blk = block_mod.Block.create(
            block_number=h_num,
            previous_hash=sim_prev_hash,
            transactions=[tx],
            proposer_pubkey=proposer_pk,
            state_hash=next_snap.state_hash,
            timestamp=sim_ts,
        )
        digest = hashlib.sha256(blk.header.canonical_bytes()).digest()
        blk.consensus_proof = G2Basic.Sign(proposer_sk, digest).hex()
        presigned_burst_blocks.append(blk)
        sim_bals = dict(next_snap.metadata["balances"])
        sim_seqs = dict(next_snap.metadata["sequence_numbers"])
        sim_lts = dict(next_snap.metadata.get("last_transfer_ts") or {})
        sim_lm = next_snap.metadata["lifecycle_manager"]
        sim_app = next_snap.tau_bytes.decode("utf-8", errors="ignore")
        sim_cons = next_snap.metadata["consensus_rules_state"]
        sim_cid = next_snap.metadata.get("active_consensus_id", sim_cid)
        sim_prev_hash = blk.block_hash
        sim_prev_sh = next_snap.state_hash

    # Now burst-import ALL 5 pre-signed rule-changing blocks (Blocks 2..6) back-to-back
    # while the background tip worker is paused (simulating 5 rule blocks arriving faster
    # than the 10-unit 4.2s background worker)!
    svc.set_tip_worker_paused(True)
    t_burst0 = time.monotonic()
    for blk in presigned_burst_blocks:
        assert chain_state.process_new_block(blk) is True
    burst_commit_ms = (time.monotonic() - t_burst0) * 1000.0

    stats_mid = svc.coalescing_stats()
    assert stats_mid["max_queue_depth"] == 1
    assert stats_mid["current_queue_depth"] == 1
    assert stats_mid["coalesced_superseded_count"] == 4

    # 3. Immediate tip read DURING lag MUST return in < 10 ms with `stale_pending`!
    t_rpc0 = time.monotonic()
    ar_stale = svc.get_active_rules(db_mod=db, chain_state_mod=chain_state, block_selector="tip")
    stale_rpc_ms = (time.monotonic() - t_rpc0) * 1000.0
    assert ar_stale["chain"]["classification_state"] == "stale_pending"
    assert ar_stale["chain"]["classified_at_height"] == 1
    assert ar_stale["chain"]["canonical_head_height"] == 6
    assert ar_stale["chain"]["classification_lag_blocks"] == 5

    # 4. Release background tip worker -> completes tip #6 in EXACTLY 1 coalesced pass!
    t_pass0 = time.monotonic()
    svc.set_tip_worker_paused(False)
    assert svc.wait_tip_worker_idle(timeout=60.0)
    coalesced_pass_ms = (time.monotonic() - t_pass0) * 1000.0

    stats_after = svc.coalescing_stats()
    passes_for_5_block_burst = stats_after["completed_tip_passes"] - passes_before_burst
    assert passes_for_5_block_burst == 1, f"Expected 1 coalesced pass for 5-block burst, got {passes_for_5_block_burst}"
    assert stats_after["max_queue_depth"] == 1
    assert stats_after["last_classified_height"] == 6

    ar_final = svc.get_active_rules(db_mod=db, chain_state_mod=chain_state, block_selector="tip")
    assert ar_final["chain"]["classification_state"] == "complete"
    assert ar_final["chain"]["cache_hit"] is True
    assert len(ar_final["shared_units"]) == 6

    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(
            {
                "burst_blocks": 5,
                "burst_commit_ms": round(burst_commit_ms, 2),
                "max_queue_depth": stats_after["max_queue_depth"],
                "coalesced_superseded_count": stats_after["coalesced_superseded_count"],
                "passes_for_5_block_burst": passes_for_5_block_burst,
                "stale_tip_read_ms": round(stale_rpc_ms, 2),
                "stale_tip_classification_state": ar_stale["chain"]["classification_state"],
                "stale_tip_classified_at_height": ar_stale["chain"]["classified_at_height"],
                "stale_tip_canonical_head_height": ar_stale["chain"]["canonical_head_height"],
                "stale_tip_lag_blocks": ar_stale["chain"]["classification_lag_blocks"],
                "coalesced_tip_pass_ms": round(coalesced_pass_ms, 2),
                "final_tip_units_classified": len(ar_final["shared_units"]),
                "final_tip_cache_hit": ar_final["chain"]["cache_hit"],
            },
            fh,
        )
finally:
    svc.close()
    owner.dispose()
"""
        out_p5a = os.path.join(tree, "p5a_out.json")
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
        proc = subprocess.run(
            [
                PYTHON,
                "-c",
                burst_driver,
                tree,
                format(keys["minerA"]["sk"], "064x"),
                keys["minerA"]["pk"],
                json.dumps(burst_txs),
                out_p5a,
            ],
            cwd=tree,
            env=env,
            capture_output=True,
            text=True,
            timeout=180,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"P5A burst driver failed rc={proc.returncode}:\nSTDOUT:\n{proc.stdout[-2000:]}\nSTDERR:\n{proc.stderr[-2000:]}"
            )
        with open(out_p5a, "r", encoding="utf-8") as fh:
            p5a_res = json.load(fh)
        _say(
            f"  [PASS] P5A 5-block burst: max_queue_depth={p5a_res['max_queue_depth']}, "
            f"superseded={p5a_res['coalesced_superseded_count']}, passes={p5a_res['passes_for_5_block_burst']}, "
            f"stale_tip_read={p5a_res['stale_tip_read_ms']:.2f} ms ({p5a_res['stale_tip_classification_state']}), "
            f"coalesced_tip_pass={p5a_res['coalesced_tip_pass_ms']:.1f} ms"
        )

        # =====================================================================
        # P5B: Clause History Scaling Benchmark (N = 100, 1,000, 10,000, 50,000)
        # =====================================================================
        _say("\n=== P5B: Clause History Scaling Benchmark (N = 100, 1,000, 10,000, 50,000, K = 256) ===")
        from consensus.clause_registry import ClauseRegistry
        from tau_rule_view_store import RuleViewStore, SNAPSHOT_STRIDE

        n_accounts = 500
        accounts = [f"{a:096x}" for a in range(n_accounts)]
        target_acc = accounts[42]
        scaling_rows = []

        for N in (100, 1_000, 10_000, 50_000):
            db_path = os.path.join(tmp, f"clause_bench_{N}.db")
            store = RuleViewStore(db_path, snapshot_stride=SNAPSHOT_STRIDE)
            conn = store._connect()
            reg = ClauseRegistry()
            canon: Dict[int, str] = {0: "0" * 64}
            deltas_batch = []
            cps_batch = []
            snaps_batch = []

            for h in range(1, N + 1):
                bh = f"{h:064x}"
                canon[h] = bh
                acc = accounts[h % n_accounts]
                body = f"o5[t]:bv[24] = {{ {h % 1000} }}:bv[24]"
                prev_root = reg.root().hex()
                prev_body = reg.get((acc, 5))
                reg[(acc, 5)] = body
                post_root = reg.root().hex()
                deltas_batch.append(
                    (
                        bh,
                        h,
                        f"aa{h:062x}",
                        acc,
                        5,
                        "set" if prev_body is None else "updated",
                        prev_body,
                        body,
                    )
                )
                cps_batch.append((bh, h, canon[h - 1], prev_root, post_root))
                if h % SNAPSHOT_STRIDE == 0:
                    encoded = json.dumps(
                        [[a, int(st), bd] for (a, st), bd in sorted(reg.items())]
                    )
                    snaps_batch.append((h, bh, post_root, h, encoded))

            with conn:
                conn.executemany(
                    """
                    INSERT INTO clause_history_v1 (
                        block_hash, block_number, tx_hash, acceptor_pubkey,
                        target_stream, action, prev_body, new_body
                    ) VALUES (?, ?, ?, ?, ?, ?, ?, ?)
                    """,
                    deltas_batch,
                )
                conn.executemany(
                    """
                    INSERT INTO clause_checkpoints_v1 (
                        block_hash, block_number, parent_hash, prev_clause_root, post_clause_root
                    ) VALUES (?, ?, ?, ?, ?)
                    """,
                    cps_batch,
                )
                conn.executemany(
                    """
                    INSERT INTO clause_snapshot_v1 (
                        snapshot_height, block_hash, registry_root, mutation_seq, snapshot_json
                    ) VALUES (?, ?, ?, ?, ?)
                    """,
                    snaps_batch,
                )
                store._set_meta(conn, "synced_height", N)
                store._set_meta(conn, "synced_block_hash", canon[N])
                store._set_meta(conn, "min_clause_height", 0)
                store._set_meta(conn, "clause_mutating_blocks", N)
            conn.execute("PRAGMA wal_checkpoint(TRUNCATE);")

            db_size_mb = os.path.getsize(db_path) / (1024.0 * 1024.0)
            live_rows = [
                {"acceptor_pubkey": a, "target_stream": st, "clause_body": bd}
                for (a, st), bd in reg.items()
            ]
            # Query at midpoint height H = N // 2 + 123 (maximizes distance ~123 from nearest K=256 snapshot!)
            query_h = min(N - 1, (N // 2) + (123 if N >= 500 else 17))

            # (a) Legacy genesis-to-tip linear fold (median of 3 runs at 50k, 5 runs otherwise)
            lin_iters = 3 if N >= 50_000 else 5
            lin_times = []
            lin_out = None
            for _ in range(lin_iters):
                t0 = time.monotonic()
                lin_out = store.fold_linear_genesis_to_tip(
                    target_height=query_h,
                    tip_height=N,
                    canonical_hashes_by_height=canon,
                    live_tip_clause_rows=live_rows,
                )
                lin_times.append((time.monotonic() - t0) * 1000.0)

            # (b) v3 O(log N) indexed per-account seek (median of 9 runs)
            idx_times = []
            idx_out = None
            for _ in range(9):
                t0 = time.monotonic()
                idx_out = store.lookup_account_clauses_indexed(
                    account=target_acc,
                    target_height=query_h,
                    canonical_hashes_by_height=canon,
                )
                idx_times.append((time.monotonic() - t0) * 1000.0)

            # (c) v3 K = 256 checkpointed root-verified full-registry fold (median of 5 runs)
            snap_times = []
            snap_out = None
            for _ in range(5):
                t0 = time.monotonic()
                snap_out = store.fold_verified_clauses_at_height(
                    target_height=query_h,
                    tip_height=N,
                    canonical_hashes_by_height=canon,
                    live_tip_clause_rows=live_rows,
                )
                snap_times.append((time.monotonic() - t0) * 1000.0)

            # Exact equivalence verification across ALL THREE lookup methods!
            assert lin_out["verified_against_consensus_root"] is True
            assert snap_out["clauses_status"] == "verified_against_tip_root"
            assert snap_out["verified_against_consensus_root"] is True
            assert snap_out["clause_root_at_height"] == lin_out["clause_root_at_height"]
            assert snap_out["clauses"] == lin_out["clauses"]
            expected_acc_map = {
                k: v for k, v in snap_out["clauses"].items() if k[0] == target_acc
            }
            assert idx_out == expected_acc_map

            lin_ms = round(statistics.median(lin_times), 3)
            idx_ms = round(statistics.median(idx_times), 3)
            snap_ms = round(statistics.median(snap_times), 3)
            row = {
                "N_clause_changes": N,
                "active_accounts": len(reg),
                "query_height": query_h,
                "snapshots_stored": len(snaps_batch),
                "sqlite_size_mb": round(db_size_mb, 2),
                "linear_genesis_to_tip_ms": lin_ms,
                "indexed_account_seek_ms": idx_ms,
                "checkpointed_k256_fold_ms": snap_ms,
                "checkpointed_deltas_folded": snap_out["deltas_folded"],
                "speedup_k256_vs_linear": round(lin_ms / max(snap_ms, 0.001), 2),
                "speedup_indexed_vs_linear": round(lin_ms / max(idx_ms, 0.001), 1),
                "all_three_exact_match": True,
            }
            scaling_rows.append(row)
            _say(
                f"  [PASS] N={N:6d}: linear={lin_ms:8.2f} ms | K=256 fold={snap_ms:6.2f} ms "
                f"({row['speedup_k256_vs_linear']}x, deltas={snap_out['deltas_folded']}) | "
                f"indexed_seek={idx_ms:5.3f} ms ({row['speedup_indexed_vs_linear']}x) | "
                f"db={db_size_mb:.2f} MB"
            )
            store.close()

        return {
            "burst_coalescing": p5a_res,
            "clause_history_scaling": scaling_rows,
        }
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Tau Bounty 02 Revision v3 on Python 3.15.2")
    parser.add_argument("--out", default="", help="Optional path to write JSON report")
    parser.add_argument("--only", default="", help="Comma-separated subset: p1,p2,p3,p4,p5")
    args = parser.parse_args()

    import tau_native
    tau_mod = tau_native.load_tau_module()
    _say(f"Python: {sys.version.split()[0]} ({sys.executable})")
    _say(f"Native tau module: {getattr(tau_mod, '__file__', 'unknown')}")

    selected = set(x.strip() for x in args.only.split(",") if x.strip()) if args.only else {
        "p1", "p2", "p3", "p4", "p5"
    }

    report: Dict[str, Any] = {
        "python_version": sys.version.split()[0],
        "tau_module_file": getattr(tau_mod, "__file__", "unknown"),
        "tau_lang_pin": TAU_LANG_PIN,
        "suites": {},
    }

    runners = [
        ("p1", run_p1_effective_vs_evaluator),
        ("p2", run_p2_projection_soundness_and_latency),
        ("p3", run_p3_step_faithful_replay),
        ("p4", run_p4_sidecar_fault_recovery),
        ("p5", run_p5_backpressure_and_clause_scaling),
    ]

    t_all = time.monotonic()
    for name, fn in runners:
        if name not in selected:
            continue
        t0 = time.monotonic()
        res = fn()
        res["_elapsed_s"] = round(time.monotonic() - t0, 2)
        report["suites"][name] = res

    report["total_elapsed_s"] = round(time.monotonic() - t_all, 2)
    _say(f"\nALL SELECTED V3 SUITES PASSED in {report['total_elapsed_s']}s!")
    if args.out:
        with open(args.out, "w", encoding="utf-8") as fh:
            json.dump(report, fh, indent=2)
        _say(f"Wrote JSON report to {args.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
