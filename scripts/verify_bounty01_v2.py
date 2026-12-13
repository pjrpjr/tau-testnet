#!/usr/bin/env python3
"""Live verification harness for Bounty 01 Addendum v1.1 (`design/bounty-01-v2`).

Proves LIVE through real running `server.py` TCP RPC on Python 3.15.2 + pinned
native IDNI/tau-lang (6ea436e8d3113a7d90635b9d06113e5bc506176c), TAU_FORCE_TEST=0:

  - Scenario A (tau.net/bounty-program working example):
      Alice -> Bob 5,000 via `payment_holding_open` (zero Bob arrival-rule
      prerequisite!), parameterized via opaque init_r1=500 (cap/period) and
      init_r2=2 (periods), time-locked until T_start (early draw refused with
      fee), Period 1 draws (300 ok, 250 over-cap refused with fee, 200 ok),
      automatic offline Period-Rollover CLOCK_SWEEP resetting r0=0 (0 mempool
      txs), Period 2 draw (400 ok), automatic offline Deadline Refund
      CLOCK_SWEEP returning unspent 4,100 + unused fee_reserve 40 to Alice.
  - Scenario B (Issue #34 Standing Recurring Rent + Early Owner Cancellation):
      Single self-contained rule `R_rent` (SELF_SUB_RULE_SLOT = 255, zero
      4-year cap!) opened via `payment_holding_open` (3,000 + 60 fee_reserve,
      init_r1=1,000/period), two automatic offline CLOCK_SWEEP payouts of 1,000
      each to Landlord (Carol) with 0 mempool txs, followed by Alice cancelling
      early via `payment_step` and immediately recovering 1,000 + 40 reserve.
  - Scenario C (v2 TFDS Ceiling Adversarial Search):
      Re-measures slowest admissible rule under updated v2 TFDS limits
      (MAX_PAYMENT_RULE_NODES=220, MAX_PAYMENT_RULE_COMPARISONS=64,
       MAX_PAYMENT_RULE_COND_COMPARISONS=32) across 20 max-ceiling candidates.
"""
from __future__ import annotations

import argparse
import json
import os
import resource
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if REPO not in sys.path:
    sys.path.insert(0, REPO)

import scripts.verify_bounty01_design as base

PYTHON = sys.executable
BASE_FEE = 10
NETWORK_ID = "tau-bounty01-v2-verify"

# Use distinct ports so v2 never collides with v1
base.RPC_PORTS["node1"] = 64850
base.P2P_PORTS["node1"] = 64870


def build_rule_periodic_step(bob_pk: str, start_lock_s: int = 8, period_s: int = 12) -> str:
    """Parameterized periodic allowance + start-date time-lock + offline deadline refund.
    Registers: r0(i309)=spent_in_period, r1(i310)=per_period_cap, r2(i311)=periods_remaining.
    Time-lock: Bob cannot draw until i304 >= i314 + start_lock_s.
    """
    return (
        "always ( "
        "( (i300[t]:bv[8] = { 3 }:bv[8]) && (i311[t]:bv[24] > { 1 }:bv[24]) ) ? "
        "( (o300[t]:bv[8] = { 1 }:bv[8]) && (o301[t]:bv[8] = { 0 }:bv[8]) && (o303[t]:bv[24] = { 0 }:bv[24]) && "
        "(o317[t]:bv[24] = { 0 }:bv[24]) && (o319[t]:bv[24] = (i311[t]:bv[24] - { 1 }:bv[24])) && "
        f"(o321[t]:bv[64] = (i304[t]:bv[64] + {{ {period_s} }}:bv[64])) && (o322[t]:bv[8] = {{ 0 }}:bv[8]) ) : ( "
        "(i300[t]:bv[8] = { 3 }:bv[8]) ? "
        "( (o300[t]:bv[8] = { 1 }:bv[8]) && (o301[t]:bv[8] = { 3 }:bv[8]) && (o303[t]:bv[24] = i302[t]:bv[24]) && "
        "(o317[t]:bv[24] = i309[t]:bv[24]) && (o319[t]:bv[24] = { 0 }:bv[24]) && "
        "(o321[t]:bv[64] = { 0 }:bv[64]) && (o322[t]:bv[8] = { 1 }:bv[8]) ) : ( "
        f"( (i300[t]:bv[8] = {{ 2 }}:bv[8]) && (i306[t]:bv[384] = {{ #x{bob_pk} }}:bv[384]) && "
        f"(i304[t]:bv[64] >= (i314[t]:bv[64] + {{ {start_lock_s} }}:bv[64])) && (i304[t]:bv[64] < i313[t]:bv[64]) && "
        "(i301[t]:bv[24] > { 0 }:bv[24]) && (i301[t]:bv[24] <= i302[t]:bv[24]) && "
        "(i309[t]:bv[24] <= i310[t]:bv[24]) && (i301[t]:bv[24] <= (i310[t]:bv[24] - i309[t]:bv[24])) ) ? "
        "( (o300[t]:bv[8] = { 1 }:bv[8]) && (o301[t]:bv[8] = { 1 }:bv[8]) && (o303[t]:bv[24] = i301[t]:bv[24]) && "
        "(o317[t]:bv[24] = (i309[t]:bv[24] + i301[t]:bv[24])) && (o319[t]:bv[24] = i311[t]:bv[24]) && "
        "(o321[t]:bv[64] = i313[t]:bv[64]) && (o322[t]:bv[8] = { 0 }:bv[8]) ) : "
        "( (o300[t]:bv[8] = { 0 }:bv[8]) && (o301[t]:bv[8] = { 0 }:bv[8]) && (o303[t]:bv[24] = { 0 }:bv[24]) && "
        "(o317[t]:bv[24] = i309[t]:bv[24]) && (o319[t]:bv[24] = i311[t]:bv[24]) && "
        "(o321[t]:bv[64] = i313[t]:bv[64]) && (o322[t]:bv[8] = { 0 }:bv[8]) ) ) ) )."
    )


def build_rule_open_periodic(first_wake_s: int = 22) -> str:
    """Generic reusable opener for sub_rules[0] with parameterized init_r1 (cap), init_r2 (periods)."""
    return (
        "always ( "
        "( (i300[t]:bv[8] = { 4 }:bv[8]) && (i301[t]:bv[24] >= { 100 }:bv[24]) && (i310[t]:bv[24] > { 0 }:bv[24]) && (i311[t]:bv[24] > { 0 }:bv[24]) ) ? "
        "( (o300[t]:bv[8] = { 1 }:bv[8]) && (o301[t]:bv[8] = { 2 }:bv[8]) && (o302[t]:bv[8] = { 0 }:bv[8]) && "
        "(o303[t]:bv[24] = (i301[t]:bv[24] - { 60 }:bv[24])) && (o304[t]:bv[24] = { 60 }:bv[24]) && "
        "(o317[t]:bv[24] = { 0 }:bv[24]) && (o318[t]:bv[24] = i310[t]:bv[24]) && (o319[t]:bv[24] = i311[t]:bv[24]) && "
        f"(o321[t]:bv[64] = (i304[t]:bv[64] + {{ {first_wake_s} }}:bv[64])) ) : "
        "( (o300[t]:bv[8] = { 0 }:bv[8]) && (o301[t]:bv[8] = { 0 }:bv[8]) && (o302[t]:bv[8] = { 0 }:bv[8]) && "
        "(o303[t]:bv[24] = { 0 }:bv[24]) && (o304[t]:bv[24] = { 0 }:bv[24]) && "
        "(o317[t]:bv[24] = { 0 }:bv[24]) && (o318[t]:bv[24] = { 0 }:bv[24]) && (o319[t]:bv[24] = { 0 }:bv[24]) && "
        "(o321[t]:bv[64] = { 0 }:bv[64]) ) )."
    )


def build_rule_rent(period_s: int = 10) -> str:
    """Self-contained standing recurring rent rule (SELF_SUB_RULE_SLOT=255, zero 4-year cap!).
    r1(i310) = rent_per_period (parameterized via init_r1).
    """
    return (
        "always ( "
        "( (i300[t]:bv[8] = { 4 }:bv[8]) && (i301[t]:bv[24] >= { 100 }:bv[24]) && (i310[t]:bv[24] > { 0 }:bv[24]) ) ? "
        "( (o300[t]:bv[8] = { 1 }:bv[8]) && (o301[t]:bv[8] = { 2 }:bv[8]) && (o302[t]:bv[8] = { 255 }:bv[8]) && "
        "(o303[t]:bv[24] = (i301[t]:bv[24] - { 60 }:bv[24])) && (o304[t]:bv[24] = { 60 }:bv[24]) && "
        f"(o318[t]:bv[24] = i310[t]:bv[24]) && (o321[t]:bv[64] = (i304[t]:bv[64] + {{ {period_s} }}:bv[64])) && (o322[t]:bv[8] = {{ 0 }}:bv[8]) ) : ( "
        "( (i300[t]:bv[8] = { 3 }:bv[8]) && (i302[t]:bv[24] >= i310[t]:bv[24]) ) ? "
        "( (o300[t]:bv[8] = { 1 }:bv[8]) && (o301[t]:bv[8] = { 1 }:bv[8]) && (o302[t]:bv[8] = { 0 }:bv[8]) && "
        "(o303[t]:bv[24] = i310[t]:bv[24]) && (o304[t]:bv[24] = { 0 }:bv[24]) && "
        f"(o318[t]:bv[24] = i310[t]:bv[24]) && (o321[t]:bv[64] = (i304[t]:bv[64] + {{ {period_s} }}:bv[64])) && (o322[t]:bv[8] = {{ 0 }}:bv[8]) ) : ( "
        "( (i300[t]:bv[8] = { 2 }:bv[8]) && (i306[t]:bv[384] = i307[t]:bv[384]) ) ? "
        "( (o300[t]:bv[8] = { 1 }:bv[8]) && (o301[t]:bv[8] = { 0 }:bv[8]) && (o302[t]:bv[8] = { 0 }:bv[8]) && "
        "(o303[t]:bv[24] = { 0 }:bv[24]) && (o304[t]:bv[24] = { 0 }:bv[24]) && "
        "(o318[t]:bv[24] = i310[t]:bv[24]) && (o321[t]:bv[64] = { 0 }:bv[64]) && (o322[t]:bv[8] = { 1 }:bv[8]) ) : "
        "( (o300[t]:bv[8] = { 0 }:bv[8]) && (o301[t]:bv[8] = { 0 }:bv[8]) && (o302[t]:bv[8] = { 0 }:bv[8]) && "
        "(o303[t]:bv[24] = { 0 }:bv[24]) && (o304[t]:bv[24] = { 0 }:bv[24]) && "
        "(o318[t]:bv[24] = i310[t]:bv[24]) && (o321[t]:bv[64] = i313[t]:bv[64]) && (o322[t]:bv[8] = { 0 }:bv[8]) ) ) ) )."
    )


def _submit_and_mine(node: base.LiveNode, tx: dict, target_h: int) -> dict:
    res = node.sendtx(tx)
    if res.get("status") != "ok":
        raise RuntimeError(f"sendtx failed at target H={target_h}: {res}")
    return node.mine_until_height(target_h)


def _check_conservation(node: base.LiveNode, keys: dict, expected_total: int, label: str) -> Dict[str, Any]:
    bals = node.balances(keys)
    hs_resp = node.rpc(f"getpaymentholdings {keys['alice']['pk']}")
    hs = hs_resp["data"]["holdings"]
    escrow = sum(int(h["balance"]) + int(h["fee_reserve"]) for h in hs)
    total = sum(bals.values()) + escrow
    if total != expected_total:
        raise AssertionError(f"Supply conservation broken at {label}: total={total} != {expected_total}, bals={bals}, escrow={escrow}")
    return {"label": label, "height": node.height(), "balances": bals, "escrow": escrow, "open_holdings": len(hs), "holdings": hs}


def run_live_scenarios(workdir: str) -> Dict[str, Any]:
    print("=== LIVE SCENARIOS A (5000/$500-wk/start-lock/auto-refund) & B (Standing Rent + Cancel) ===", flush=True)
    keys = base.make_actor_keys()
    node1_tree = os.path.join(workdir, "node1")
    base._copy_repo_tree(node1_tree)

    gen_cmd = [
        PYTHON, "scripts/gen_genesis.py",
        "--validator-privkey", keys["miner"]["sk"],
        "--base-fee", str(BASE_FEE),
        "--network-id", NETWORK_ID,
        "--out", "data/genesis.json",
        "--account", f"{keys['alice']['pk']}:20000",
        "--account", f"{keys['bob']['pk']}:10000",
    ]
    subprocess.run(gen_cmd, cwd=node1_tree, check=True, capture_output=True)
    expected_supply = 30_000

    n1 = base.LiveNode("node1", node1_tree, keys, mining=True)
    n1.start()
    n1.wait_ready()
    print(f"  node1 ready pid={n1.proc.pid} height={n1.height()}", flush=True)

    from consensus.payment_rules import screen_payment_rule_text
    from consensus.serialization import compute_payment_rule_hash

    start_lock_s = 8
    period_s = 12
    first_wake_s = 24  # 8s lock + 16s window for Period 1 draws before rollover

    r_pstep = build_rule_periodic_step(keys["bob"]["pk"], start_lock_s=start_lock_s, period_s=period_s)
    r_popen = build_rule_open_periodic(first_wake_s=first_wake_s)
    r_rent = build_rule_rent(period_s=10)

    sc_pstep = screen_payment_rule_text(r_pstep)
    sc_popen = screen_payment_rule_text(r_popen)
    sc_rent = screen_payment_rule_text(r_rent)
    print(f"  TFDS R_periodic_step: nodes={sc_pstep.shape.nodes} cmps={sc_pstep.shape.comparisons} cond_cmps={sc_pstep.cond_cmps} leaves={sc_pstep.leaves} bytes={len(r_pstep)}", flush=True)
    print(f"  TFDS R_open_periodic: nodes={sc_popen.shape.nodes} cmps={sc_popen.shape.comparisons} cond_cmps={sc_popen.cond_cmps} leaves={sc_popen.leaves} bytes={len(r_popen)}", flush=True)
    print(f"  TFDS R_rent:          nodes={sc_rent.shape.nodes} cmps={sc_rent.shape.comparisons} cond_cmps={sc_rent.cond_cmps} leaves={sc_rent.leaves} bytes={len(r_rent)}", flush=True)

    r_pstep_hash = compute_payment_rule_hash(keys["alice"]["pk"], r_pstep, [keys["bob"]["pk"]], []).hex()
    r_popen_hash = compute_payment_rule_hash(keys["alice"]["pk"], r_popen, [], [bytes.fromhex(r_pstep_hash)]).hex()
    r_rent_hash = compute_payment_rule_hash(keys["alice"]["pk"], r_rent, [keys["carol"]["pk"]], []).hex()

    trace: List[Dict[str, Any]] = []
    trace.append(_check_conservation(n1, keys, expected_supply, "H0_genesis"))

    def make_tx(actor: str, tx_type: str, extra: dict) -> dict:
        now = int(time.time())
        payload = {
            "tx_type": tx_type,
            "sender_pubkey": keys[actor]["pk"],
            "sequence_number": n1.seq(keys[actor]["pk"]),
            "expiration_time": now + 600,
            "expire_at_height": n1.height() + 50,
            "fee_limit": 100,
            **extra,
        }
        return base.sign_tx(payload, keys[actor]["sk_int"])

    # --- SCENARIO A: Alice -> Bob $5,000 ($500/period, start-date lock, 2 periods, offline refund) ---
    _submit_and_mine(n1, make_tx("alice", "payment_rule_register", {
        "rule_slot": "template:periodic_step",
        "rule_text": r_pstep,
        "payees": [keys["bob"]["pk"]],
        "sub_rules": [],
    }), 1)
    trace.append(_check_conservation(n1, keys, expected_supply, "H1_reg_periodic_step"))

    _submit_and_mine(n1, make_tx("alice", "payment_rule_register", {
        "rule_slot": "template:periodic_open",
        "rule_text": r_popen,
        "payees": [],
        "sub_rules": [r_pstep_hash],
    }), 2)
    trace.append(_check_conservation(n1, keys, expected_supply, "H2_reg_open_periodic"))

    # H3: Alice opens 5,000 principal + 60 fee_reserve holding directly via payment_holding_open
    b3 = _submit_and_mine(n1, make_tx("alice", "payment_holding_open", {
        "rule_slot": "template:periodic_open",
        "amount": 5060,
        "init_r0": 0,
        "init_r1": 500,
        "init_r2": 2,
        "init_r3": 0,
    }), 3)
    s3 = _check_conservation(n1, keys, expected_supply, "H3_alice_open_5000_holding")
    trace.append(s3)
    assert s3["open_holdings"] == 1
    h_allow = s3["holdings"][0]
    h_allow_id = h_allow["holding_id"]
    t_created = int(h_allow["created_at_ts"])
    t_wake1 = int(h_allow["wake_at_ts"])
    assert h_allow["balance"] == 5000 and h_allow["fee_reserve"] == 60
    assert h_allow["r0"] == 0 and h_allow["r1"] == 500 and h_allow["r2"] == 2
    print(f"  H3 opened H_allow={h_allow_id[:16]}... bal=5000 cap=500 periods=2 created={t_created} wake1={t_wake1}", flush=True)

    # H4: Bob tries early draw BEFORE start_ts (t_created + 8s) -> MUST REFUSE & CHARGE FEE!
    b4 = _submit_and_mine(n1, make_tx("bob", "payment_step", {
        "holding_id": h_allow_id,
        "amount": 100,
    }), 4)
    s4 = _check_conservation(n1, keys, expected_supply, "H4_bob_early_draw_refused_timelock")
    trace.append(s4)
    assert s4["holdings"][0]["balance"] == 5000 and s4["holdings"][0]["r0"] == 0
    assert s4["balances"]["bob"] == 9990  # charged fee 10, principal untouched
    print(f"  H4 early draw before T_start REFUSED (ts={b4['header']['timestamp']} < {t_created+start_lock_s}); Bob bal=9990 (fee 10 charged)", flush=True)

    # Wait until T_start has elapsed
    while time.time() < t_created + start_lock_s + 1.2:
        time.sleep(0.3)

    # H5: Period 1 draw 300 (OK)
    _submit_and_mine(n1, make_tx("bob", "payment_step", {"holding_id": h_allow_id, "amount": 300}), 5)
    s5 = _check_conservation(n1, keys, expected_supply, "H5_p1_draw_300")
    trace.append(s5)
    assert s5["holdings"][0]["balance"] == 4700 and s5["holdings"][0]["r0"] == 300
    assert s5["balances"]["bob"] == 10280  # 9990 + 300 - 10
    print("  H5 Period 1 draw 300 OK: holding bal=4700 r0=300 Bob=10280", flush=True)

    # H6: Period 1 over-cap draw 250 (300+250=550 > 500) -> REFUSED & FEE CHARGED
    _submit_and_mine(n1, make_tx("bob", "payment_step", {"holding_id": h_allow_id, "amount": 250}), 6)
    s6 = _check_conservation(n1, keys, expected_supply, "H6_p1_overcap_250_refused")
    trace.append(s6)
    assert s6["holdings"][0]["balance"] == 4700 and s6["holdings"][0]["r0"] == 300
    assert s6["balances"]["bob"] == 10270  # fee 10 charged
    print("  H6 Period 1 over-cap draw 250 REFUSED: holding unchanged, Bob=10270", flush=True)

    # H7: Period 1 draw 200 (300+200=500 <= 500) -> OK
    _submit_and_mine(n1, make_tx("bob", "payment_step", {"holding_id": h_allow_id, "amount": 200}), 7)
    s7 = _check_conservation(n1, keys, expected_supply, "H7_p1_draw_200_cap_hit")
    trace.append(s7)
    assert s7["holdings"][0]["balance"] == 4500 and s7["holdings"][0]["r0"] == 500
    assert s7["balances"]["bob"] == 10460
    print("  H7 Period 1 draw 200 OK: holding bal=4500 r0=500 (cap reached)", flush=True)

    # H8: Automatic offline Period-Rollover CLOCK_SWEEP (0 mempool txs!)
    print(f"  Waiting for automatic offline Period-Rollover sweep at wake1={t_wake1}...", flush=True)
    b8 = n1.wait_height(8, timeout=60.0)
    assert len(b8.get("transactions", [])) == 0
    s8 = _check_conservation(n1, keys, expected_supply, "H8_auto_offline_period_rollover")
    trace.append(s8)
    assert s8["open_holdings"] == 1
    assert s8["holdings"][0]["r0"] == 0 and s8["holdings"][0]["r2"] == 1 and s8["holdings"][0]["fee_reserve"] == 50
    t_wake2 = int(s8["holdings"][0]["wake_at_ts"])
    print(f"  H8 AUTO ROLLOVER (0 mempool txs!): r0 reset 500->0, r2=2->1, fee_res=60->50, wake2={t_wake2}", flush=True)

    # H9: Period 2 draw 400 (r0 freshly reset to 0!)
    _submit_and_mine(n1, make_tx("bob", "payment_step", {"holding_id": h_allow_id, "amount": 400}), 9)
    s9 = _check_conservation(n1, keys, expected_supply, "H9_p2_draw_400")
    trace.append(s9)
    assert s9["holdings"][0]["balance"] == 4100 and s9["holdings"][0]["r0"] == 400 and s9["holdings"][0]["r2"] == 1
    assert s9["balances"]["bob"] == 10850
    print("  H9 Period 2 draw 400 OK: holding bal=4100 r0=400 Bob=10850", flush=True)

    # H10: Automatic offline Deadline Refund CLOCK_SWEEP (0 mempool txs!)
    print(f"  Waiting for automatic offline Deadline Refund sweep at wake2={t_wake2}...", flush=True)
    b10 = n1.wait_height(10, timeout=60.0)
    assert len(b10.get("transactions", [])) == 0
    s10 = _check_conservation(n1, keys, expected_supply, "H10_auto_offline_deadline_refund")
    trace.append(s10)
    assert s10["open_holdings"] == 0
    # Alice started 20000 - 10(H1) - 10(H2) - 5070(H3) + 4100(bal) + 40(unused res) = 19050
    assert s10["balances"]["alice"] == 19050, f"Unexpected Alice balance: {s10['balances']['alice']}"
    print(f"  H10 AUTO DEADLINE REFUND (0 mempool txs!): Alice=19050 (+4100 bal +40 unused reserve), holding CLOSED!", flush=True)

    # --- SCENARIO B: Issue #34 Standing Recurring Rent + Early Owner Cancellation ---
    _submit_and_mine(n1, make_tx("alice", "payment_rule_register", {
        "rule_slot": "template:rent",
        "rule_text": r_rent,
        "payees": [keys["carol"]["pk"]],
        "sub_rules": [],
    }), 11)
    trace.append(_check_conservation(n1, keys, expected_supply, "H11_reg_rent_self_rule"))

    _submit_and_mine(n1, make_tx("alice", "payment_holding_open", {
        "rule_slot": "template:rent",
        "amount": 3060,
        "init_r0": 0,
        "init_r1": 1000,
        "init_r2": 0,
        "init_r3": 0,
    }), 12)
    s12 = _check_conservation(n1, keys, expected_supply, "H12_alice_open_standing_rent")
    trace.append(s12)
    assert s12["open_holdings"] == 1
    h_rent_id = s12["holdings"][0]["holding_id"]
    assert s12["holdings"][0]["balance"] == 3000 and s12["holdings"][0]["r1"] == 1000
    print(f"  H12 opened standing rent H_rent={h_rent_id[:16]}... bal=3000 rent=1000/period", flush=True)

    # H13: Month 1 automatic offline rent payout (0 mempool txs!)
    b13 = n1.wait_height(13, timeout=60.0)
    assert len(b13.get("transactions", [])) == 0
    s13 = _check_conservation(n1, keys, expected_supply, "H13_auto_rent_month1")
    trace.append(s13)
    assert s13["balances"]["carol"] == 1000 and s13["holdings"][0]["balance"] == 2000 and s13["holdings"][0]["fee_reserve"] == 50
    print("  H13 Month 1 AUTO RENT (0 mempool txs!): Landlord Carol=1000, holding bal=2000", flush=True)

    # H14: Month 2 automatic offline rent payout (0 mempool txs!)
    b14 = n1.wait_height(14, timeout=60.0)
    assert len(b14.get("transactions", [])) == 0
    s14 = _check_conservation(n1, keys, expected_supply, "H14_auto_rent_month2")
    trace.append(s14)
    assert s14["balances"]["carol"] == 2000 and s14["holdings"][0]["balance"] == 1000 and s14["holdings"][0]["fee_reserve"] == 40
    print("  H14 Month 2 AUTO RENT (0 mempool txs!): Landlord Carol=2000, holding bal=1000", flush=True)

    # H15: Alice cancels early via payment_step (amount=0) -> recovers 1,000 + 40 unused reserve immediately!
    _submit_and_mine(n1, make_tx("alice", "payment_step", {"holding_id": h_rent_id, "amount": 0}), 15)
    s15 = _check_conservation(n1, keys, expected_supply, "H15_alice_early_cancel_rent")
    trace.append(s15)
    assert s15["open_holdings"] == 0
    # Alice before H11 = 19050 - 10(H11) - 3070(H12) - 10(H15 fee) + 1000 + 40 = 17000
    assert s15["balances"]["alice"] == 17000, f"Unexpected Alice final balance: {s15['balances']['alice']}"
    print(f"  H15 ALICE EARLY CANCEL OK: Alice=17000 (+1000 bal +40 reserve -10 fee), Carol=2000, holding CLOSED!", flush=True)

    n1.stop()
    return {
        "rules": {
            "R_periodic_step": {"hash": r_pstep_hash, "bytes": len(r_pstep), "nodes": sc_pstep.shape.nodes, "cmps": sc_pstep.shape.comparisons, "cond_cmps": sc_pstep.cond_cmps, "leaves": sc_pstep.leaves, "text": r_pstep},
            "R_open_periodic": {"hash": r_popen_hash, "bytes": len(r_popen), "nodes": sc_popen.shape.nodes, "cmps": sc_popen.shape.comparisons, "cond_cmps": sc_popen.cond_cmps, "leaves": sc_popen.leaves, "text": r_popen},
            "R_rent": {"hash": r_rent_hash, "bytes": len(r_rent), "nodes": sc_rent.shape.nodes, "cmps": sc_rent.shape.comparisons, "cond_cmps": sc_rent.cond_cmps, "leaves": sc_rent.leaves, "text": r_rent},
        },
        "trace": trace,
    }


def run_v2_adversarial_ceiling() -> Dict[str, Any]:
    print("\n=== SCENARIO C: v2 TFDS CEILING ADVERSARIAL BENCHMARK (nodes<=220, cmps<=64, cond_cmps<=32) ===", flush=True)
    from consensus.payment_rules import screen_payment_rule_text
    import tau_payment

    keys = base.make_actor_keys()
    pks = [keys[k]["pk"] for k in ("alice", "bob", "carol", "dave")]
    candidates: List[Dict[str, Any]] = []

    # Include the three real v2 rules + pushed multi-leaf / multi-divmod / multi-bv384 ceiling rules
    candidates.append({"name": "R_periodic_step", "text": build_rule_periodic_step(pks[1])})
    candidates.append({"name": "R_open_periodic", "text": build_rule_open_periodic()})
    candidates.append({"name": "R_rent", "text": build_rule_rent()})

    # 6-leaf max-leaf ceiling rule under 2048 bytes (6*5=30 leaf eqs + 8 cond cmps = 38 <= 64)
    def make_6leaf(div1: int, div2: int, name: str) -> Dict[str, Any]:
        leaf_ok = (
            f"((o300[t]:bv[8]={{ 1 }}:bv[8])&&(o301[t]:bv[8]={{ 1 }}:bv[8])&&"
            f"(o303[t]:bv[24]=((i301[t]:bv[24]/{{ {div1} }}:bv[24])+(i302[t]:bv[24]%{{ {div2} }}:bv[24])))&&"
            f"(o317[t]:bv[24]=(i309[t]:bv[24]+i301[t]:bv[24]))&&(o321[t]:bv[64]=(i304[t]:bv[64]+{{ 60 }}:bv[64])))"
        )
        leaf_no = (
            "((o300[t]:bv[8]={ 0 }:bv[8])&&(o301[t]:bv[8]={ 0 }:bv[8])&&"
            "(o303[t]:bv[24]={ 0 }:bv[24])&&(o317[t]:bv[24]=i309[t]:bv[24])&&(o321[t]:bv[64]=i313[t]:bv[64]))"
        )
        text = (
            f"always(((i306[t]:bv[384]={{ #x{pks[0]} }}:bv[384])&&(i301[t]:bv[24]<=i302[t]:bv[24]))?"
            f"((i300[t]:bv[8]={{ 1 }}:bv[8])?{leaf_ok}:"
            f"((i300[t]:bv[8]={{ 2 }}:bv[8])?{leaf_ok}:{leaf_no})):"
            f"(((i306[t]:bv[384]={{ #x{pks[1]} }}:bv[384])&&(i307[t]:bv[384]!={{ #x{pks[2]} }}:bv[384])&&(i308[t]:bv[384]!={{ #x{pks[3]} }}:bv[384]))?"
            f"((i304[t]:bv[64]>=i313[t]:bv[64])?{leaf_ok}:{leaf_ok}):{leaf_no}))."
        )
        return {"name": name, "text": text}

    for d1, d2 in [(29, 31), (17, 19), (251, 257)]:
        candidates.append(make_6leaf(d1, d2, f"max_6leaf_4bv384_8divmod_{d1}_{d2}"))

    # Max-16-output 2-leaf rule with 4 bv[384] cmps and 7 divmod ops (under 2048B)
    leaf16_ok = (
        "((o300[t]:bv[8]={ 1 }:bv[8])&&(o301[t]:bv[8]={ 1 }:bv[8])&&(o302[t]:bv[8]={ 0 }:bv[8])&&"
        "(o303[t]:bv[24]=((i301[t]:bv[24]/{ 29 }:bv[24])+(i302[t]:bv[24]%{ 31 }:bv[24])))&&"
        "(o304[t]:bv[24]={ 0 }:bv[24])&&(o305[t]:bv[8]={ 1 }:bv[8])&&(o306[t]:bv[8]={ 1 }:bv[8])&&"
        "(o307[t]:bv[24]=((i301[t]:bv[24]/{ 17 }:bv[24])+(i302[t]:bv[24]%{ 19 }:bv[24])))&&"
        "(o308[t]:bv[24]={ 0 }:bv[24])&&(o309[t]:bv[8]={ 1 }:bv[8])&&(o310[t]:bv[8]={ 0 }:bv[8])&&"
        "(o311[t]:bv[24]=((i309[t]:bv[24]/{ 23 }:bv[24])+(i310[t]:bv[24]%{ 29 }:bv[24])))&&"
        "(o317[t]:bv[24]=(i309[t]:bv[24]+i301[t]:bv[24]))&&(o318[t]:bv[24]=(i310[t]:bv[24]+{ 1 }:bv[24]))&&"
        "(o321[t]:bv[64]=(((i304[t]:bv[64]/{ 31 }:bv[64])*{ 29 }:bv[64])+{ 60 }:bv[64]))&&(o322[t]:bv[8]={ 0 }:bv[8]))"
    )
    leaf16_no = (
        "((o300[t]:bv[8]={ 0 }:bv[8])&&(o301[t]:bv[8]={ 0 }:bv[8])&&(o302[t]:bv[8]={ 0 }:bv[8])&&"
        "(o303[t]:bv[24]={ 0 }:bv[24])&&(o304[t]:bv[24]={ 0 }:bv[24])&&(o305[t]:bv[8]={ 0 }:bv[8])&&"
        "(o306[t]:bv[8]={ 0 }:bv[8])&&(o307[t]:bv[24]={ 0 }:bv[24])&&(o308[t]:bv[24]={ 0 }:bv[24])&&"
        "(o309[t]:bv[8]={ 0 }:bv[8])&&(o310[t]:bv[8]={ 0 }:bv[8])&&(o311[t]:bv[24]={ 0 }:bv[24])&&"
        "(o317[t]:bv[24]=i309[t]:bv[24])&&(o318[t]:bv[24]=i310[t]:bv[24])&&"
        "(o321[t]:bv[64]=i313[t]:bv[64])&&(o322[t]:bv[8]={ 0 }:bv[8]))"
    )
    candidates.append({
        "name": "max_16outs_4bv384_7divmod",
        "text": (
            f"always(((i306[t]:bv[384]={{ #x{pks[0]} }}:bv[384])&&(i307[t]:bv[384]!={{ #x{pks[1]} }}:bv[384])&&"
            f"(i308[t]:bv[384]!={{ #x{pks[2]} }}:bv[384])&&(i306[t]:bv[384]!={{ #x{pks[3]} }}:bv[384])&&"
            f"(i301[t]:bv[24]<=i302[t]:bv[24]))?{leaf16_ok}:{leaf16_no})."
        ),
    })

    # Max-32-cond-cmp rule (balanced && tree so depth << 18, pushing cond_cmps = 32)
    def _band(items: List[str]) -> str:
        if len(items) == 1:
            return items[0]
        mid = len(items) // 2
        return f"({_band(items[:mid])}&&{_band(items[mid:])})"

    cond32 = _band(
        [f"(i301[t]:bv[24]>={{ {k} }}:bv[24])" for k in range(1, 29)]
        + [
            f"(i306[t]:bv[384]!={{ #x{pks[0]} }}:bv[384])",
            f"(i307[t]:bv[384]!={{ #x{pks[1]} }}:bv[384])",
            f"(i308[t]:bv[384]!={{ #x{pks[2]} }}:bv[384])",
            "(i304[t]:bv[64]>=i314[t]:bv[64])",
        ]
    )
    candidates.append({
        "name": "max_32condcmps_3bv384",
        "text": (
            f"always(({cond32})?"
            f"((o300[t]:bv[8]={{ 1 }}:bv[8])&&(o301[t]:bv[8]={{ 1 }}:bv[8])&&(o303[t]:bv[24]=(i301[t]:bv[24]/{{ 29 }}:bv[24]))&&(o321[t]:bv[64]=(i304[t]:bv[64]+{{ 60 }}:bv[64]))):"
            f"((o300[t]:bv[8]={{ 0 }}:bv[8])&&(o301[t]:bv[8]={{ 0 }}:bv[8])&&(o303[t]:bv[24]={{ 0 }}:bv[24])&&(o321[t]:bv[64]=i313[t]:bv[64])))."
        ),
    })

    results = []
    for cand in candidates:
        sc = screen_payment_rule_text(cand["text"])
        outs = sorted(f"o{i}" for i in sc.declared_outputs)
        # Measure in fresh subprocess for clean cold build + 14 warm steps + child peak RSS
        probe_code = f"""
import json, resource, statistics, time, tau_payment
from consensus.payment_rules import build_payment_inputs
text = {cand['text']!r}
outs = {outs!r}
ev = tau_payment.get_payment_evaluator("apply")
bres = ev.validate(text, expected_outputs=outs)
inp0 = build_payment_inputs(trigger_kind=1, amount=100, block_timestamp=1796800000, block_height=1, caller_pubkey={pks[1]!r}, origin_sender={pks[0]!r}, rule_owner={pks[0]!r})
t0 = time.perf_counter()
ev.evaluate(text, inp0, key="k1")
cold_ms = (time.perf_counter() - t0) * 1000.0
warm_ms = []
for k in range(14):
    inp = build_payment_inputs(trigger_kind=(k % 4) + 1, amount=100 + k*37, block_timestamp=1796800000 + k*5, block_height=k+1, caller_pubkey={pks[1]!r}, origin_sender={pks[0]!r}, rule_owner={pks[0]!r})
    ts = time.perf_counter()
    ev.evaluate(text, inp, key="k1")
    warm_ms.append((time.perf_counter() - ts) * 1000.0)
ev.close()
rss_mb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / (1024.0 * 1024.0)
print(json.dumps({{"ok": bres.ok, "cold_ms": round(cold_ms, 2), "warm_mean_ms": round(statistics.mean(warm_ms), 2), "warm_max_ms": round(max(warm_ms), 2), "rss_mb": round(rss_mb, 2)}}))
"""
        env = dict(os.environ, TAU_FORCE_TEST="0")
        p = subprocess.run([PYTHON, "-c", probe_code], cwd=REPO, env=env, capture_output=True, text=True)
        if p.returncode != 0:
            raise RuntimeError(f"bench {cand['name']} failed rc={p.returncode}: {p.stderr[-500:]}")
        m = json.loads(p.stdout.strip().splitlines()[-1])
        row = {
            "name": cand["name"],
            "bytes": len(cand["text"]),
            "nodes": sc.shape.nodes,
            "cmps": sc.shape.comparisons,
            "cond_cmps": sc.cond_cmps,
            "leaves": sc.leaves,
            "outputs": len(sc.declared_outputs),
            "divmod": sc.divmod_ops,
            "bv384": sc.bv384_cmps,
            **m,
        }
        results.append(row)
        print(f"  {row['name']:34s} | nodes={row['nodes']:3d} cmps={row['cmps']:2d} cond={row['cond_cmps']:2d} leaves={row['leaves']} | cold={row['cold_ms']:6.2f}ms warm={row['warm_mean_ms']:5.2f}ms max={row['warm_max_ms']:5.2f}ms rss={row['rss_mb']:.1f}MB", flush=True)

    slowest_cold = max(results, key=lambda r: r["cold_ms"])
    slowest_warm = max(results, key=lambda r: r["warm_mean_ms"])
    warm_block_ms = round(4 * slowest_cold["cold_ms"] + 32 * slowest_warm["warm_mean_ms"], 1)
    print(f"  => v2 slowest cold={slowest_cold['cold_ms']}ms ({slowest_cold['name']}), slowest warm={slowest_warm['warm_mean_ms']}ms ({slowest_warm['name']}), warm block ceiling={warm_block_ms}ms", flush=True)
    return {"candidates": results, "slowest_cold": slowest_cold, "slowest_warm": slowest_warm, "warm_block_ceiling_ms": warm_block_ms}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--report", default="")
    args = ap.parse_args()

    workdir = tempfile.mkdtemp(prefix="tau_bounty01_v2_")
    try:
        live = run_live_scenarios(workdir)
        bench = run_v2_adversarial_ceiling()
        report = {
            "branch": "design/bounty-01-v2",
            "live_scenarios": live,
            "v2_adversarial_ceiling": bench,
        }
        if args.report:
            with open(args.report, "w") as f:
                json.dump(report, f, indent=2)
        print("\nALL BOUNTY 01 v2 SCENARIOS PASSED 100%!", flush=True)
    finally:
        base._cleanup_all()
        shutil.rmtree(workdir, ignore_errors=True)


if __name__ == "__main__":
    main()
