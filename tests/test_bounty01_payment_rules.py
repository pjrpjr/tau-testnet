"""Unit and admission tests for Bounty 01 Programmable Payments."""
from __future__ import annotations

import hashlib
import pytest
from py_ecc.bls import G2Basic as bls

import tau_defs
from consensus.admission import screen_reserved_rule_outputs
from consensus.payment_rules import (
    LEG_MODE_DIRECT_PAY,
    LEG_MODE_OPEN_HOLDING,
    LEG_MODE_REFUND_TO_ORIGIN,
    MIN_SWEEP_STEP_FEE,
    OUTCOME_CLOSED_RULE,
    PaymentBook,
    PaymentHolding,
    PaymentRuleError,
    PaymentRuleRegisterTx,
    TRIGGER_ARRIVAL,
    decode_step_outputs,
    screen_payment_rule_text,
)
from consensus.serialization import compute_payment_holding_id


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


def test_stream_band_and_rule_change_kinds_non_colliding():
    assert tau_defs.RULE_CHANGE_KIND_SET_PAYMENT_RULE == 12
    assert tau_defs.RULE_CHANGE_KIND_REVOKE_PAYMENT_RULE == 13
    assert tau_defs.RULE_CHANGE_KIND_SET_PAYMENT_RULE > tau_defs.RULE_CHANGE_KIND_MAX
    reserved = set(tau_defs.reserved_operation_keys(""))
    for k in range(300, 323):
        assert k in reserved
    assert 200 not in reserved
    assert screen_reserved_rule_outputs("always ( o300[t]:bv[8] = { 1 }:bv[8] ).") is not None


def test_tfds_screens_composition_and_rejects_nondeterministic_forms():
    s1 = screen_payment_rule_text(RULE_SPLIT)
    s2 = screen_payment_rule_text(RULE_ALLOW)
    assert 300 in s1.declared_outputs and 300 in s2.declared_outputs
    assert s1.shape.comparisons <= 32 and s2.shape.comparisons <= 32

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


def test_payment_book_pinning_gc_snapshot_restore_and_escrow():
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
    h = PaymentHolding(hid, ALICE, MERCHANT, e_allow.rule_hash, 680, 20, 0, 0, 0, 0, 1700000300, 1700000000)
    book.open_holding(h)
    assert book.escrow_total() == 700
    assert book.has_due(1700000300)
    assert not book.has_due(1700000299)

    # Revoking slots keeps pinned rule alive for open holding!
    assert book.revoke_slot(MERCHANT, "arrival")
    assert book.revoke_slot(MERCHANT, "template:allowance")
    assert book.get_rule(e_split.rule_hash) is None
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


def test_payment_holding_open_parsing_signing_self_slot_and_cond_cmp_cap():
    from consensus.payment_rules import (
        SELF_SUB_RULE_SLOT,
        TRIGGER_DIRECT_OPEN,
        TX_TYPE_PAYMENT_HOLDING_OPEN,
        build_payment_inputs,
        parse_payment_holding_open,
    )
    from consensus.tx_signing import signing_message_bytes

    tx = {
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
    parsed = parse_payment_holding_open(tx)
    assert parsed.owner_pubkey == ALICE and parsed.amount == 3060 and parsed.init_r1 == 1000 and parsed.init_r2 == 3

    # Mutating init_r1 must change canonical signing bytes
    b1 = signing_message_bytes(tx)
    b2 = signing_message_bytes({**tx, "init_r1": 999})
    assert b1 != b2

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

    # Guard predicate cap (> 32 cond_cmps) must be rejected (balanced && so depth << 18)
    def _band(xs):
        if len(xs) == 1:
            return xs[0]
        m = len(xs) // 2
        return f"({_band(xs[:m])}&&{_band(xs[m:])})"

    cond33 = _band([f"(i301[t]:bv[24]>={{ {k} }}:bv[24])" for k in range(1, 34)])
    too_many_conds = f"always(({cond33})?(o300[t]:bv[8]={{ 1 }}:bv[8]):(o300[t]:bv[8]={{ 0 }}:bv[8]))."
    with pytest.raises(PaymentRuleError, match="MAX_PAYMENT_RULE_COND_COMPARISONS"):
        screen_payment_rule_text(too_many_conds)
