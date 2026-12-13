"""Unit, adversarial, and completeness tests for Bounty 01 Programmable Payments (TFDS-v3)."""
from __future__ import annotations

import hashlib
import pytest
from py_ecc.bls import G2Basic as bls

import tau_defs
import tau_payment
from consensus.admission import screen_reserved_rule_outputs
from consensus.payment_rules import (
    LEG_MODE_CLOSE_REFUND,
    LEG_MODE_DIRECT_PAY,
    LEG_MODE_OPEN_HOLDING,
    LEG_MODE_PAY_TO_OWNER,
    LEG_MODE_REFUND_TO_ORIGIN,
    MIN_SWEEP_STEP_FEE,
    OUTCOME_CLOSED_RULE,
    PaymentBook,
    PaymentHolding,
    PaymentRuleError,
    PaymentRuleRegisterTx,
    SELF_SUB_RULE_SLOT,
    TRIGGER_ARRIVAL,
    TRIGGER_CLAIM_DRAW,
    TRIGGER_CLOCK_SWEEP,
    TRIGGER_DIRECT_OPEN,
    TX_TYPE_PAYMENT_HOLDING_OPEN,
    TX_TYPE_PAYMENT_HOLDING_TOPUP,
    ZERO_ACC,
    build_payment_inputs,
    decode_step_outputs,
    parse_payment_holding_open,
    parse_payment_holding_topup,
    screen_payment_rule_text,
    verify_payee_receipts_completeness,
)
from consensus.serialization import (
    compute_payment_holding_id,
    compute_payment_merkle_proof,
    compute_payment_merkle_root,
    verify_payment_merkle_proof,
)
from consensus.tx_signing import signing_message_bytes


def _pk(label: str) -> str:
    sk = bls.KeyGen(hashlib.sha256(f"b01-unit-{label}".encode()).digest())
    return bls.SkToPk(sk).hex()


ALICE = _pk("alice")
MERCHANT = _pk("merchant")
BOB = _pk("bob")
CAROL = _pk("carol")
DAVE = _pk("dave")

RULE_ALLOW = (
    "always ( "
    "( (i300[t]:bv[8] = { 3 }:bv[8]) && (i304[t]:bv[64] >= i313[t]:bv[64]) ) ? ("
    " (o300[t]:bv[8] = { 1 }:bv[8]) &&"
    " (o301[t]:bv[8] = { 3 }:bv[8]) && (o303[t]:bv[24] = i302[t]:bv[24]) &&"
    " (o317[t]:bv[24] = i309[t]:bv[24]) && (o321[t]:bv[64] = { 0 }:bv[64]) && (o322[t]:bv[8] = { 1 }:bv[8])"
    ") : ("
    " ( (i300[t]:bv[8] = { 2 }:bv[8]) && (i306[t]:bv[384] = { #x" + BOB + " }:bv[384]) &&"
    "   (i304[t]:bv[64] < i313[t]:bv[64]) && (i301[t]:bv[24] > { 0 }:bv[24]) &&"
    "   (i301[t]:bv[24] <= i302[t]:bv[24]) && (i309[t]:bv[24] <= { 250 }:bv[24]) &&"
    "   (i301[t]:bv[24] <= ({ 250 }:bv[24] - i309[t]:bv[24])) ) ? ("
    "  (o300[t]:bv[8] = { 1 }:bv[8]) &&"
    "  (o301[t]:bv[8] = { 1 }:bv[8]) && (o303[t]:bv[24] = i301[t]:bv[24]) &&"
    "  (o317[t]:bv[24] = (i309[t]:bv[24] + i301[t]:bv[24])) && (o321[t]:bv[64] = i313[t]:bv[64]) && (o322[t]:bv[8] = { 0 }:bv[8])"
    " ) : ("
    "  (o300[t]:bv[8] = { 0 }:bv[8]) &&"
    "  (o301[t]:bv[8] = { 0 }:bv[8]) && (o303[t]:bv[24] = { 0 }:bv[24]) &&"
    "  (o317[t]:bv[24] = i309[t]:bv[24]) && (o321[t]:bv[64] = i313[t]:bv[64]) && (o322[t]:bv[8] = { 0 }:bv[8])"
    " )"
    ") )."
)

RULE_SPLIT = (
    "always ( "
    "( (i300[t]:bv[8] = { 1 }:bv[8]) && (i301[t]:bv[24] >= { 100 }:bv[24]) ) ? ("
    " (o300[t]:bv[8] = { 1 }:bv[8]) &&"
    " (o301[t]:bv[8] = { 1 }:bv[8]) && (o302[t]:bv[8] = { 0 }:bv[8]) && (o303[t]:bv[24] = (i301[t]:bv[24] / { 5 }:bv[24])) &&"
    " (o305[t]:bv[8] = { 1 }:bv[8]) && (o306[t]:bv[8] = { 1 }:bv[8]) && (o307[t]:bv[24] = (i301[t]:bv[24] / { 10 }:bv[24])) &&"
    " (o309[t]:bv[8] = { 2 }:bv[8]) && (o310[t]:bv[8] = { 0 }:bv[8]) &&"
    " (o311[t]:bv[24] = ((i301[t]:bv[24] - (i301[t]:bv[24] / { 5 }:bv[24])) - ((i301[t]:bv[24] / { 10 }:bv[24]) + { 20 }:bv[24]))) &&"
    " (o312[t]:bv[24] = { 20 }:bv[24]) &&"
    " (o321[t]:bv[64] = (i304[t]:bv[64] + { 300 }:bv[64]))"
    ") : ("
    " (o300[t]:bv[8] = { 0 }:bv[8]) &&"
    " (o301[t]:bv[8] = { 0 }:bv[8]) && (o302[t]:bv[8] = { 0 }:bv[8]) && (o303[t]:bv[24] = { 0 }:bv[24]) &&"
    " (o305[t]:bv[8] = { 0 }:bv[8]) && (o306[t]:bv[8] = { 0 }:bv[8]) && (o307[t]:bv[24] = { 0 }:bv[24]) &&"
    " (o309[t]:bv[8] = { 0 }:bv[8]) && (o310[t]:bv[8] = { 0 }:bv[8]) &&"
    " (o311[t]:bv[24] = { 0 }:bv[24]) && (o312[t]:bv[24] = { 0 }:bv[24]) &&"
    " (o321[t]:bv[64] = { 0 }:bv[64])"
    ") )."
)

D28, D30, D31 = 28 * 86400, 30 * 86400, 31 * 86400
RULE_RENT_31ST = (
    "always ( "
    f"((i300[t]:bv[8] = {{ 3 }}:bv[8]) && (i302[t]:bv[24] >= i310[t]:bv[24]) && (i309[t]:bv[24] = {{ 1 }}:bv[24])) ? "
    f"  ((o300[t]:bv[8] = {{ 1 }}:bv[8]) && (o301[t]:bv[8] = {{ 1 }}:bv[8]) && (o302[t]:bv[8] = {{ 0 }}:bv[8]) && (o303[t]:bv[24] = i310[t]:bv[24]) && (o317[t]:bv[24] = {{ 2 }}:bv[24]) && (o321[t]:bv[64] = (i304[t]:bv[64] + {{ {D28} }}:bv[64])) && (o322[t]:bv[8] = {{ 0 }}:bv[8])) : ( "
    "(((i300[t]:bv[8] = { 3 }:bv[8]) && (i302[t]:bv[24] >= i310[t]:bv[24]) && (i309[t]:bv[24] = { 3 }:bv[24])) || "
    " ((i300[t]:bv[8] = { 3 }:bv[8]) && (i302[t]:bv[24] >= i310[t]:bv[24]) && (i309[t]:bv[24] = { 5 }:bv[24])) || "
    " ((i300[t]:bv[8] = { 3 }:bv[8]) && (i302[t]:bv[24] >= i310[t]:bv[24]) && (i309[t]:bv[24] = { 8 }:bv[24])) || "
    " ((i300[t]:bv[8] = { 3 }:bv[8]) && (i302[t]:bv[24] >= i310[t]:bv[24]) && (i309[t]:bv[24] = { 10 }:bv[24]))) ? "
    f"  ((o300[t]:bv[8] = {{ 1 }}:bv[8]) && (o301[t]:bv[8] = {{ 1 }}:bv[8]) && (o302[t]:bv[8] = {{ 0 }}:bv[8]) && (o303[t]:bv[24] = i310[t]:bv[24]) && (o317[t]:bv[24] = (i309[t]:bv[24] + {{ 1 }}:bv[24])) && (o321[t]:bv[64] = (i304[t]:bv[64] + {{ {D30} }}:bv[64])) && (o322[t]:bv[8] = {{ 0 }}:bv[8])) : ( "
    "((i300[t]:bv[8] = { 3 }:bv[8]) && (i302[t]:bv[24] >= i310[t]:bv[24])) ? "
    f"  ((o300[t]:bv[8] = {{ 1 }}:bv[8]) && (o301[t]:bv[8] = {{ 1 }}:bv[8]) && (o302[t]:bv[8] = {{ 0 }}:bv[8]) && (o303[t]:bv[24] = i310[t]:bv[24]) && (o317[t]:bv[24] = ((i309[t]:bv[24] % {{ 12 }}:bv[24]) + {{ 1 }}:bv[24])) && (o321[t]:bv[64] = (i304[t]:bv[64] + {{ {D31} }}:bv[64])) && (o322[t]:bv[8] = {{ 0 }}:bv[8])) : "
    "  ((o300[t]:bv[8] = { 0 }:bv[8]) && (o301[t]:bv[8] = { 0 }:bv[8]) && (o302[t]:bv[8] = { 0 }:bv[8]) && (o303[t]:bv[24] = { 0 }:bv[24]) && (o317[t]:bv[24] = i309[t]:bv[24]) && (o321[t]:bv[64] = i313[t]:bv[64]) && (o322[t]:bv[8] = { 0 }:bv[8])) "
    ") ) )."
)


def test_stream_band_and_rule_change_kinds_non_colliding():
    assert tau_defs.RULE_CHANGE_KIND_SET_PAYMENT_RULE == 12
    assert tau_defs.RULE_CHANGE_KIND_REVOKE_PAYMENT_RULE == 13
    assert tau_defs.RULE_CHANGE_KIND_SET_PAYMENT_RULE > tau_defs.RULE_CHANGE_KIND_MAX
    reserved = set(tau_defs.reserved_operation_keys(""))
    for k in range(300, 323):
        assert k in reserved
    assert 200 not in reserved
    assert screen_reserved_rule_outputs("always ( o300[t]:bv[8] = { 1 }:bv[8] ).") is not None


def test_tfds_v3_admits_real_rules_and_rejects_nondeterministic_forms():
    s1 = screen_payment_rule_text(RULE_SPLIT)
    s2 = screen_payment_rule_text(RULE_ALLOW)
    s3 = screen_payment_rule_text(RULE_RENT_31ST)
    assert 300 in s1.declared_outputs and 300 in s2.declared_outputs and 300 in s3.declared_outputs
    assert s3.leaves == 4 and s3.decision_depth == 3 and s3.cond_or_ops == 3

    bad_cases = [
        "always ( (i300[t]:bv[8] = { 1 }:bv[8]) -> (o300[t]:bv[8] = { 1 }:bv[8]) ).",
        "always ( (i300[t]:bv[8] = { 1 }:bv[8]) ? (o300[t]:bv[8] = { 1 }:bv[8] && o303[t]:bv[24] >= { 50 }:bv[24]) : (o300[t]:bv[8] = { 0 }:bv[8] && o303[t]:bv[24] = { 0 }:bv[24]) ).",
        "always ( (i300[t]:bv[8] = { 1 }:bv[8]) ? (o300[t]:bv[8] = { 1 }:bv[8] && o303[t]:bv[24] = { 1 }:bv[24]) : (o300[t]:bv[8] = { 0 }:bv[8]) ).",
        "always ( (i300[t]:bv[8] = { 1 }:bv[8]) ? (o300[t]:bv[8] = { 1 }:bv[8] && o303[t]:bv[24] = (i301[t]:bv[24] / { 0 }:bv[24])) : (o300[t]:bv[8] = { 0 }:bv[8] && o303[t]:bv[24] = { 0 }:bv[24]) ).",
        "always ( ((i306[t]:bv[384] + { 1 }:bv[384]) = i307[t]:bv[384]) ? (o300[t]:bv[8] = { 1 }:bv[8]) : (o300[t]:bv[8] = { 0 }:bv[8]) ).",
        "always ( (i1[t]:bv[24] > { 0 }:bv[24]) ? (o300[t]:bv[8] = { 1 }:bv[8]) : (o300[t]:bv[8] = { 0 }:bv[8]) ).",
    ]
    for bad in bad_cases:
        with pytest.raises(PaymentRuleError):
            screen_payment_rule_text(bad)


def test_tfds_v3_rejects_all_measured_build_explosion_counterexamples():
    # 1. bv[64] division inside guard (251 B rule that took 3.55 s on real tau.get_interpreter!)
    bv64_guard_div = (
        "always ( ((i304[t]:bv[64] / { 86400 }:bv[64]) >= (i313[t]:bv[64] / { 86400 }:bv[64])) ? "
        "((o300[t]:bv[8] = { 1 }:bv[8]) && (o321[t]:bv[64] = (i304[t]:bv[64] + { 86400 }:bv[64]))) : "
        "((o300[t]:bv[8] = { 0 }:bv[8]) && (o321[t]:bv[64] = i313[t]:bv[64])) )."
    )
    with pytest.raises(PaymentRuleError, match="forbidden inside guard"):
        screen_payment_rule_text(bv64_guard_div)

    # 2. bv[64] mul/div in leaf RHS (non-linear bv[64] forbidden everywhere)
    bv64_leaf_div = (
        "always ( (i300[t]:bv[8] = { 1 }:bv[8]) ? "
        "((o300[t]:bv[8] = { 1 }:bv[8]) && (o321[t]:bv[64] = (i304[t]:bv[64] / { 86400 }:bv[64]))) : "
        "((o300[t]:bv[8] = { 0 }:bv[8]) && (o321[t]:bv[64] = { 0 }:bv[64])) )."
    )
    with pytest.raises(PaymentRuleError, match="on bv\\[64\\] is forbidden"):
        screen_payment_rule_text(bv64_leaf_div)

    # 3. bv[24] div/mod inside guard (forbidden inside guard; allowed only in leaf RHS)
    bv24_guard_div = (
        "always ( ((i301[t]:bv[24] / { 5 }:bv[24]) >= { 10 }:bv[24]) ? "
        "(o300[t]:bv[8] = { 1 }:bv[8]) : (o300[t]:bv[8] = { 0 }:bv[8]) )."
    )
    with pytest.raises(PaymentRuleError, match="forbidden inside guard"):
        screen_payment_rule_text(bv24_guard_div)

    # 4. CNF '||' nested under '&&' (k-clause CNF blowup)
    cnf_attack = (
        "always ( (((i301[t]:bv[24] = { 1 }:bv[24]) || (i302[t]:bv[24] = { 2 }:bv[24])) && "
        "((i301[t]:bv[24] = { 3 }:bv[24]) || (i302[t]:bv[24] = { 4 }:bv[24]))) ? "
        "(o300[t]:bv[8] = { 1 }:bv[8]) : (o300[t]:bv[8] = { 0 }:bv[8]) )."
    )
    with pytest.raises(PaymentRuleError, match="nested under conjunction"):
        screen_payment_rule_text(cnf_attack)

    # 5. De Morgan disguised CNF: !(a && b) && !(c && d) (defeats jr11ikhsan's choice_points bypass)
    demorgan_cnf = (
        "always ( (!((i301[t]:bv[24] = { 1 }:bv[24]) && (i302[t]:bv[24] = { 2 }:bv[24])) && "
        "!((i301[t]:bv[24] = { 3 }:bv[24]) && (i302[t]:bv[24] = { 4 }:bv[24]))) ? "
        "(o300[t]:bv[8] = { 1 }:bv[8]) : (o300[t]:bv[8] = { 0 }:bv[8]) )."
    )
    with pytest.raises(PaymentRuleError, match="negation '!' over compound"):
        screen_payment_rule_text(demorgan_cnf)

    # 6. 3-way OR under AND: (a || b || c) && (d || e || f) (defeats binary-only choice counter)
    three_way_cnf = (
        "always ( (((i301[t]:bv[24] = { 1 }:bv[24]) || (i302[t]:bv[24] = { 2 }:bv[24]) || (i309[t]:bv[24] = { 3 }:bv[24])) && "
        "((i301[t]:bv[24] = { 4 }:bv[24]) || (i302[t]:bv[24] = { 5 }:bv[24]) || (i309[t]:bv[24] = { 6 }:bv[24]))) ? "
        "(o300[t]:bv[8] = { 1 }:bv[8]) : (o300[t]:bv[8] = { 0 }:bv[8]) )."
    )
    with pytest.raises(PaymentRuleError, match="nested under conjunction"):
        screen_payment_rule_text(three_way_cnf)

    # 7. Deep decision tree (> 4 leaves / depth > 3 — defeats 14 s depth-5 & 29 s 12-leaf blowups)
    five_leaves = (
        "always ( (i300[t]:bv[8] = { 1 }:bv[8]) ? (o300[t]:bv[8] = { 1 }:bv[8]) : ("
        "(i300[t]:bv[8] = { 2 }:bv[8]) ? (o300[t]:bv[8] = { 1 }:bv[8]) : ("
        "(i300[t]:bv[8] = { 3 }:bv[8]) ? (o300[t]:bv[8] = { 1 }:bv[8]) : ("
        "(i300[t]:bv[8] = { 4 }:bv[8]) ? (o300[t]:bv[8] = { 1 }:bv[8]) : "
        "(o300[t]:bv[8] = { 0 }:bv[8])) ) ) )."
    )
    with pytest.raises(PaymentRuleError, match="MAX_PAYMENT_RULE_(DECISION_DEPTH|LEAVES)"):
        screen_payment_rule_text(five_leaves)

    # 8. Guard comparison cap (> 12 per guard)
    cond13 = " && ".join(f"(i301[t]:bv[24] >= {{ {k} }}:bv[24])" for k in range(1, 14))
    too_wide_guard = f"always ( ({cond13}) ? (o300[t]:bv[8] = {{ 1 }}:bv[8]) : (o300[t]:bv[8] = {{ 0 }}:bv[8]) )."
    with pytest.raises(PaymentRuleError, match="MAX_PAYMENT_RULE_COND_CMPS_PER_GUARD"):
        screen_payment_rule_text(too_wide_guard)

    # 9. TFDS-v3.1: bitwise operators (&, |, ^, ') forbidden anywhere (closes @forkproven fc6f3546 ~25-28s blowup)
    for bad_bw in [
        "always ( ((i313[t]:bv[64] | i304[t]:bv[64]) = { 1 }:bv[64]) ? (o300[t]:bv[8] = { 1 }:bv[8]) : (o300[t]:bv[8] = { 0 }:bv[8]) ).",
        "always ( ((i311[t]:bv[24] & i301[t]:bv[24]) >= i301[t]:bv[24]) ? (o300[t]:bv[8] = { 1 }:bv[8]) : (o300[t]:bv[8] = { 0 }:bv[8]) ).",
        "always ( ((i312[t]:bv[24] ^ i302[t]:bv[24]) < i301[t]:bv[24]) ? (o300[t]:bv[8] = { 1 }:bv[8]) : (o300[t]:bv[8] = { 0 }:bv[8]) ).",
        "always ( (i300[t]:bv[8] = { 1 }:bv[8]) ? ((o300[t]:bv[8] = { 1 }:bv[8]) && (o303[t]:bv[24] = (i301[t]:bv[24]'))) : ((o300[t]:bv[8] = { 0 }:bv[8]) && (o303[t]:bv[24] = { 0 }:bv[24])) ).",
    ]:
        with pytest.raises(PaymentRuleError, match="bitwise"):
            screen_payment_rule_text(bad_bw)

    # 10. Exact @forkproven fc6f3546 & 239d234a hill-climbed counterexamples (formerly TFDS-v3 admissible, ~25-28s build)
    forkproven_fc6f = (
        "always ((((i313[t]:bv[64] | i304[t]:bv[64]) = {10600383471942682191}:bv[64]) && "
        "((i314[t]:bv[64] | i305[t]:bv[64]) > {1633470}:bv[64]) && "
        "(i314[t]:bv[64] != {11188548611335366650}:bv[64]) && "
        "(i300[t]:bv[8] <= {222}:bv[8]) && "
        "((i309[t]:bv[24] + (i310[t]:bv[24] | i302[t]:bv[24])) > i311[t]:bv[24]) && "
        "(i300[t]:bv[8] <= i300[t]:bv[8])) ? "
        "(o300[t]:bv[8] = {1}:bv[8] && "
        "o303[t]:bv[24] = (({13518321}:bv[24] * (i311[t]:bv[24] + i310[t]:bv[24])) * {10144193}:bv[24]) && "
        "o304[t]:bv[24] = ({16777215}:bv[24] * ((i312[t]:bv[24] % {13}:bv[24]) | ((i310[t]:bv[24] % {97}:bv[24]) / {13}:bv[24]))) && "
        "o307[t]:bv[24] = ((i311[t]:bv[24] - i309[t]:bv[24]) ^ ({16777213}:bv[24] * (i301[t]:bv[24] / {8388607}:bv[24])))) : "
        "((((i301[t]:bv[24] | i311[t]:bv[24]) < {8604867}:bv[24]) && "
        "((i311[t]:bv[24] & i301[t]:bv[24]) >= i301[t]:bv[24]) && "
        "(i306[t]:bv[384] != i307[t]:bv[384]) && "
        "(((i312[t]:bv[24] - i301[t]:bv[24]) + i302[t]:bv[24]) != i309[t]:bv[24]) && "
        "(i304[t]:bv[64] > i305[t]:bv[64]) && (i313[t]:bv[64] = i305[t]:bv[64])) ? "
        "(o300[t]:bv[8] = {1}:bv[8] && o303[t]:bv[24] = i309[t]:bv[24] && o304[t]:bv[24] = i301[t]:bv[24] && o307[t]:bv[24] = i309[t]:bv[24]) : "
        "(((i312[t]:bv[24] = {8773755}:bv[24]) && ((i312[t]:bv[24] ^ i302[t]:bv[24]) < i301[t]:bv[24]) && "
        "(i303[t]:bv[24] <= {4095}:bv[24]) && (({16777213}:bv[24] - i302[t]:bv[24]) < i309[t]:bv[24]) && "
        "(i300[t]:bv[8] >= i300[t]:bv[8]) && (((i303[t]:bv[24] - i303[t]:bv[24]) + i311[t]:bv[24]) >= i301[t]:bv[24])) ? "
        "(o300[t]:bv[8] = {1}:bv[8] && o303[t]:bv[24] = i312[t]:bv[24] && o304[t]:bv[24] = i301[t]:bv[24] && o307[t]:bv[24] = i303[t]:bv[24]) : "
        "(o300[t]:bv[8] = {1}:bv[8] && o303[t]:bv[24] = i310[t]:bv[24] && o304[t]:bv[24] = i312[t]:bv[24] && o307[t]:bv[24] = i310[t]:bv[24]))))."
    )
    assert hashlib.sha256(forkproven_fc6f.encode()).hexdigest().startswith("fc6f354647e74912")
    with pytest.raises(PaymentRuleError, match="bitwise operator"):
        screen_payment_rule_text(forkproven_fc6f)

    # 11. TFDS-v3.1: >1 op/guard cmp (incl. chained bv[64] or bv[24]), >4 guard arith total, and >2 non-linear nesting depth
    chained_bv64_guard = (
        "always ( (((i313[t]:bv[64] + i304[t]:bv[64]) + { 10 }:bv[64]) >= i314[t]:bv[64]) ? "
        "(o300[t]:bv[8] = { 1 }:bv[8]) : (o300[t]:bv[8] = { 0 }:bv[8]) )."
    )
    with pytest.raises(PaymentRuleError, match="MAX_PAYMENT_RULE_GUARD_ARITH_PER_CMP"):
        screen_payment_rule_text(chained_bv64_guard)

    chained_guard_cmp = (
        "always ( (((i312[t]:bv[24] - i301[t]:bv[24]) + i302[t]:bv[24]) != i309[t]:bv[24]) ? "
        "(o300[t]:bv[8] = { 1 }:bv[8]) : (o300[t]:bv[8] = { 0 }:bv[8]) )."
    )
    with pytest.raises(PaymentRuleError, match="MAX_PAYMENT_RULE_GUARD_ARITH_PER_CMP"):
        screen_payment_rule_text(chained_guard_cmp)

    too_many_guard_arith = (
        "always ( (((i301[t]:bv[24] + i302[t]:bv[24]) > i303[t]:bv[24]) && "
        "((i302[t]:bv[24] + i303[t]:bv[24]) > i309[t]:bv[24]) && "
        "((i303[t]:bv[24] + i309[t]:bv[24]) > i310[t]:bv[24]) && "
        "((i309[t]:bv[24] + i310[t]:bv[24]) > i311[t]:bv[24]) && "
        "((i310[t]:bv[24] + i311[t]:bv[24]) > i312[t]:bv[24])) ? "
        "(o300[t]:bv[8] = { 1 }:bv[8]) : (o300[t]:bv[8] = { 0 }:bv[8]) )."
    )
    with pytest.raises(PaymentRuleError, match="MAX_PAYMENT_RULE_GUARD_ARITH_OPS"):
        screen_payment_rule_text(too_many_guard_arith)

    deep_nonlinear = (
        "always ( (i300[t]:bv[8] = { 1 }:bv[8]) ? "
        "((o300[t]:bv[8] = { 1 }:bv[8]) && (o304[t]:bv[24] = ({ 3 }:bv[24] * ((i310[t]:bv[24] % { 97 }:bv[24]) / { 13 }:bv[24])))) : "
        "((o300[t]:bv[8] = { 0 }:bv[8]) && (o304[t]:bv[24] = { 0 }:bv[24])) )."
    )
    with pytest.raises(PaymentRuleError, match="MAX_PAYMENT_RULE_NONLINEAR_DEPTH"):
        screen_payment_rule_text(deep_nonlinear)


def test_payment_book_pinning_replacement_lineage_gc_and_escrow():
    book = PaymentBook()
    assert book.is_empty()
    reg_allow = PaymentRuleRegisterTx(MERCHANT, "template:allowance", RULE_ALLOW, (BOB,), ())
    e_allow = book.register_rule(reg_allow)
    reg_split = PaymentRuleRegisterTx(
        MERCHANT, "arrival", RULE_SPLIT, (CAROL, DAVE), (e_allow.rule_hash,)
    )
    e_split = book.register_rule(reg_split)
    assert not book.is_empty()
    hid = compute_payment_holding_id(ALICE, MERCHANT, e_allow.rule_hash, "arr:0:0", 2, 3, 1700000000)
    h = PaymentHolding(hid, ALICE, MERCHANT, e_allow.rule_hash, 680, 20, 150, 250, 0, 0, 1700000300, 1700000000)
    book.open_holding(h)
    assert book.escrow_total() == 700
    assert book.has_due(1700000300)
    assert not book.has_due(1700000299)

    # Replacing template:allowance with a brand new rule leaves open holding's
    # pinned_rule_hash and r0=150 (spent-in-period) completely intact!
    alt_rule = "always ( (i300[t]:bv[8] = { 2 }:bv[8]) ? (o300[t]:bv[8] = { 0 }:bv[8]) : (o300[t]:bv[8] = { 0 }:bv[8]) )."
    e_alt = book.register_rule(PaymentRuleRegisterTx(MERCHANT, "template:allowance", alt_rule, (BOB,), ()))
    assert e_alt.rule_hash != e_allow.rule_hash
    still_open = book.get_holding(hid)
    assert still_open is not None and still_open.pinned_rule_hash == e_allow.rule_hash and still_open.r0 == 150
    assert book.get_rule(e_allow.rule_hash) is not None

    # Revoking slots keeps pinned rule alive for open holding!
    assert book.revoke_slot(MERCHANT, "arrival")
    assert book.revoke_slot(MERCHANT, "template:allowance")
    assert book.get_rule(e_split.rule_hash) is None
    assert book.get_rule(e_alt.rule_hash) is None
    assert book.get_rule(e_allow.rule_hash) is not None

    # Roundtrip restore matches root byte-for-byte
    snap = book.snapshot_state()
    restored = PaymentBook.restore(snap)
    assert restored.root() == book.root()
    assert restored.escrow_total() == 700

    # Closing holding drops escrow to 0 and GCs unreferenced pinned rule
    book.close_holding(hid, OUTCOME_CLOSED_RULE)
    assert book.escrow_total() == 0
    assert book.get_rule(e_allow.rule_hash) is None
    assert book.resolved_count == 1


def test_committed_payee_receipts_inclusion_vs_completeness_and_restore():
    book = PaymentBook()
    e_allow = book.register_rule(PaymentRuleRegisterTx(MERCHANT, "template:allowance", RULE_ALLOW, (BOB,), ()))
    hid = compute_payment_holding_id(ALICE, MERCHANT, e_allow.rule_hash, "arr:0:0", 0, 1, 1700000000)

    # Emit 64 committed payout receipts to CAROL in one block
    emitted = []
    for k in range(64):
        rec = book.record_receipt(
            block_height=10,
            block_timestamp=1700000100,
            trigger_kind=TRIGGER_CLOCK_SWEEP,
            holding_id=hid,
            payer_pubkey=ALICE,
            payee_pubkey=CAROL,
            rule_owner_pubkey=MERCHANT,
            rule_hash=e_allow.rule_hash,
            leg_mode=LEG_MODE_DIRECT_PAY,
            amount=100 + k,
        )
        emitted.append(rec)
    broot = book.set_block_receipts_root(emitted)
    assert broot == compute_payment_merkle_root([r.receipt_hash for r in emitted])

    # Snapshot + restore preserves payee_commitments and last_block_receipts_root byte-for-byte
    restored = PaymentBook.restore(book.snapshot_state())
    assert restored.root() == book.root()
    cnt, acc = restored.get_payee_commitment(CAROL)
    assert cnt == 64

    # Merkle inclusion proof verifies (depth 6 for 64 leaves), and STILL verifies for
    # leaf 0 even when leaf 63 is dropped -- demonstrating why inclusion != completeness!
    all_hashes = [r.receipt_hash for r in emitted]
    proof0 = compute_payment_merkle_proof(all_hashes, 0)
    assert len(proof0) == 6
    assert verify_payment_merkle_proof(all_hashes[0], proof0, broot)
    assert not verify_payment_merkle_proof(all_hashes[1], proof0, broot)

    rec_dicts = [r.to_dict() for r in emitted]
    # Full set (normal and reversed order) verifies COMPLETE
    assert verify_payee_receipts_completeness(rec_dicts, cnt, acc.hex()) == (True, "COMPLETE")
    assert verify_payee_receipts_completeness(list(reversed(rec_dicts)), cnt, acc.hex()) == (True, "COMPLETE")

    # Dropping first, middle, or last receipt is caught as INCOMPLETE_COUNT
    assert verify_payee_receipts_completeness(rec_dicts[1:], cnt, acc.hex()) == (False, "INCOMPLETE_COUNT")
    assert verify_payee_receipts_completeness(rec_dicts[:-1], cnt, acc.hex()) == (False, "INCOMPLETE_COUNT")

    # Tampering amount is caught as INCOMPLETE_HASH
    tampered = list(rec_dicts)
    tampered[5] = {**tampered[5], "amount": 999999}
    assert verify_payee_receipts_completeness(tampered, cnt, acc.hex()) == (False, "INCOMPLETE_HASH")

    # Same-count valid-hash swap from another payee/amount is caught as INCOMPLETE_ACC
    forged_book = PaymentBook()
    fake = forged_book.record_receipt(
        block_height=10,
        block_timestamp=1700000100,
        trigger_kind=TRIGGER_CLOCK_SWEEP,
        holding_id=hid,
        payer_pubkey=ALICE,
        payee_pubkey=CAROL,
        rule_owner_pubkey=MERCHANT,
        rule_hash=e_allow.rule_hash,
        leg_mode=LEG_MODE_DIRECT_PAY,
        amount=777777,
    )
    swapped = [fake.to_dict()] + rec_dicts[1:]
    assert verify_payee_receipts_completeness(swapped, cnt, acc.hex()) == (False, "INCOMPLETE_ACC")

    # Missing commitment is NEVER trusted
    assert verify_payee_receipts_completeness(rec_dicts, None, None) == (False, "INCOMPLETE_NO_COMMITMENT")


def test_anti_grind_parent_hash_sweep_tiebreak_and_shared_rule_text_cache():
    book = PaymentBook()
    e1 = book.register_rule(PaymentRuleRegisterTx(ALICE, "template:rent", RULE_ALLOW, (CAROL,), ()))
    e2 = book.register_rule(PaymentRuleRegisterTx(MERCHANT, "template:rent", RULE_ALLOW, (DAVE,), ()))
    # Different owners & payees -> distinct rule_hashes, IDENTICAL compiled interpreter cache key!
    assert e1.rule_hash != e2.rule_hash
    assert tau_payment.rule_cache_key(e1.rule_text) == tau_payment.rule_cache_key(e2.rule_text)

    # Create 1,000 holdings with identical wake_at_ts; verify smallest 100 lex IDs do NOT
    # monopolize early slots under parent_block_hash tiebreak, and distinct parents reorder.
    ids = []
    for i in range(1000):
        hid = hashlib.blake2b(f"grind-test-{i}".encode(), digest_size=32).digest()
        ids.append(hid)
        h = PaymentHolding(hid, ALICE, MERCHANT, e1.rule_hash, 100, 20, 0, 0, 0, 0, 1700001000, 1700000000)
        book.open_holding(h)
    smallest_100 = set(sorted(ids)[:100])
    parent_a = "11" * 32
    parent_b = "22" * 32
    due_a = [h.holding_id for h in book.due_holdings(1700001000, limit=100, parent_block_hash=parent_a)]
    due_b = [h.holding_id for h in book.due_holdings(1700001000, limit=100, parent_block_hash=parent_b)]
    assert due_a != due_b
    # Without parent hash, smallest_100 would hold 100/100 slots; with parent hash it's ~10/100 (bounded << 30).
    small_in_first_100 = sum(1 for hid in due_a if hid in smallest_100)
    assert small_in_first_100 < 30, f"expected anti-grind uniformity, got {small_in_first_100}/100"
    # Deterministic on repeated call
    assert due_a == [h.holding_id for h in book.due_holdings(1700001000, limit=100, parent_block_hash=parent_a)]


def test_decode_step_outputs_enforces_conservation_and_fee_reserve():
    book = PaymentBook()
    e_allow = book.register_rule(PaymentRuleRegisterTx(MERCHANT, "template:allowance", RULE_ALLOW, (BOB,), ()))
    e_split = book.register_rule(
        PaymentRuleRegisterTx(MERCHANT, "arrival", RULE_SPLIT, (CAROL, DAVE), (e_allow.rule_hash,))
    )
    valid_outs = {
        "o300": 1,
        "o301": LEG_MODE_DIRECT_PAY, "o302": 0, "o303": 200,
        "o305": LEG_MODE_DIRECT_PAY, "o306": 1, "o307": 100,
        "o309": LEG_MODE_OPEN_HOLDING, "o310": 0, "o311": 680, "o312": 20,
        "o321": 1700000300,
    }
    dec = decode_step_outputs(
        valid_outs, e_split,
        available_balance=1000, block_timestamp=1700000000, sweep_step_fee=MIN_SWEEP_STEP_FEE,
        sub_rule_exists=lambda h: book.get_rule(h) is not None,
    )
    assert dec.accepted and len(dec.legs) == 3

    # Underfunded fee_reserve (< 2*STEP_FEE = 20) must be refused
    bad_reserve = dict(valid_outs, o312=10)
    dec_bad = decode_step_outputs(
        bad_reserve, e_split,
        available_balance=1000, block_timestamp=1700000000, sweep_step_fee=MIN_SWEEP_STEP_FEE,
    )
    assert not dec_bad.accepted and "fee_reserve" in dec_bad.reason

    # Conservation violation (> available_balance) must be refused
    bad_cons = dict(valid_outs, o311=681)
    dec_cons = decode_step_outputs(
        bad_cons, e_split,
        available_balance=1000, block_timestamp=1700000000, sweep_step_fee=MIN_SWEEP_STEP_FEE,
    )
    assert not dec_cons.accepted and "conservation" in dec_cons.reason

    # Zero / non-future wake_at on OPEN_HOLDING must be refused (no perpetual escrow)
    bad_wake = dict(valid_outs, o321=1700000000)
    dec_wake = decode_step_outputs(
        bad_wake, e_split,
        available_balance=1000, block_timestamp=1700000000, sweep_step_fee=MIN_SWEEP_STEP_FEE,
    )
    assert not dec_wake.accepted and "next_wake_at" in dec_wake.reason


def test_payment_holding_open_and_topup_parsing_signing_and_self_slot():
    tx_open = {
        "tx_type": TX_TYPE_PAYMENT_HOLDING_OPEN,
        "sender_pubkey": ALICE,
        "sequence_number": 3,
        "expiration_time": 1800000000,
        "expire_at_height": 50,
        "fee_limit": 100,
        "rule_slot": "template:rent",
        "amount": 3060,
        "init_r0": 0,
        "init_r1": 1000,
        "init_r2": 3,
        "init_r3": 0,
    }
    parsed = parse_payment_holding_open(tx_open)
    assert parsed.owner_pubkey == ALICE and parsed.amount == 3060 and parsed.init_r1 == 1000 and parsed.init_r2 == 3

    # Mutating init_r1 must change canonical signing bytes
    assert signing_message_bytes(tx_open) != signing_message_bytes({**tx_open, "init_r1": 999})

    # payment_holding_topup parsing + signing sensitivity
    hid_hex = "ab" * 32
    tx_topup = {
        "tx_type": TX_TYPE_PAYMENT_HOLDING_TOPUP,
        "sender_pubkey": ALICE,
        "sequence_number": 4,
        "expiration_time": 1800000000,
        "expire_at_height": 60,
        "fee_limit": 100,
        "holding_id": hid_hex,
        "principal_add": 2000,
        "fee_reserve_add": 40,
    }
    ptop = parse_payment_holding_topup(tx_topup)
    assert ptop.principal_add == 2000 and ptop.fee_reserve_add == 40
    assert signing_message_bytes(tx_topup) != signing_message_bytes({**tx_topup, "principal_add": 2001})
    assert signing_message_bytes(tx_topup) != signing_message_bytes({**tx_topup, "fee_reserve_add": 41})
    with pytest.raises(PaymentRuleError):
        parse_payment_holding_topup({**tx_topup, "principal_add": 0, "fee_reserve_add": 0})

    # build_payment_inputs passes init_regs on DIRECT_OPEN
    inps = build_payment_inputs(
        trigger_kind=TRIGGER_DIRECT_OPEN,
        amount=3060,
        block_timestamp=1700000000,
        block_height=10,
        caller_pubkey=ALICE,
        origin_sender=ALICE,
        rule_owner=ALICE,
        init_regs=(0, 1000, 3, 0),
    )
    assert inps["i300"] == "4" and inps["i310"] == "1000" and inps["i311"] == "3"

    # SELF_SUB_RULE_SLOT (255) allows a rule to open a holding pinned to itself
    book = PaymentBook()
    e_rent = book.register_rule(PaymentRuleRegisterTx(ALICE, "template:rent", RULE_ALLOW, (CAROL,), ()))
    dec = decode_step_outputs(
        {
            "o300": 1,
            "o301": LEG_MODE_OPEN_HOLDING,
            "o302": SELF_SUB_RULE_SLOT,
            "o303": 3000,
            "o304": 60,
            "o321": 1700000300,
        },
        e_rent,
        available_balance=3060,
        block_timestamp=1700000000,
        sweep_step_fee=MIN_SWEEP_STEP_FEE,
        sub_rule_exists=lambda h: book.get_rule(h) is not None,
    )
    assert dec.accepted and len(dec.legs) == 1 and dec.legs[0].slot == SELF_SUB_RULE_SLOT
