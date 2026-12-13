"""Programmable payments: generic Tau payment rules, opaque-register holdings,
multi-leg atomic execution, and deterministic consensus clock sweeps (Bounty 01).

ZERO feature-specific handlers live here: rent, splits, royalties, allowances,
time locks, vesting, and offline auto-refunds are ALL expressed purely as Tau
rules over the frozen payment stream band (i300..i314 / o300..o322) and four
opaque bv[24] registers (r0..r3) that the node stores without interpreting.

CONSENSUS-FROZEN SURFACE
------------------------
Every limit below is a consensus constant, never per-node config, so proposer
and verifier always agree on admissibility, execution bounds, and state hashes.
"""
from __future__ import annotations

import bisect
import re
from dataclasses import dataclass
from typing import Any, Dict, FrozenSet, Iterable, List, Optional, Sequence, Tuple

import tau_defs
from consensus.rule_fragment import (
    RuleFragmentError,
    RuleShape,
    _BF_ASSOCIATIVE,
    _BF_OPS,
    _CMP_OPS,
    _LITERAL_OPERAND_OPS,
    _tokenize,
    parse_rule_unit,
)
from consensus.serialization import (
    compute_payment_book_root,
    compute_payment_holding_id,
    compute_payment_merkle_root,
    compute_payment_payee_acc,
    compute_payment_receipt_hash,
    compute_payment_resolved_acc,
    compute_payment_rule_hash,
    compute_payment_wake_tiebreak,
)

# --- Transaction types -------------------------------------------------------

TX_TYPE_PAYMENT_RULE_REGISTER = "payment_rule_register"
TX_TYPE_PAYMENT_RULE_REVOKE = "payment_rule_revoke"
TX_TYPE_PAYMENT_STEP = "payment_step"
TX_TYPE_PAYMENT_HOLDING_OPEN = "payment_holding_open"
TX_TYPE_PAYMENT_HOLDING_TOPUP = "payment_holding_topup"

PAYMENT_TX_TYPES = frozenset({
    TX_TYPE_PAYMENT_RULE_REGISTER,
    TX_TYPE_PAYMENT_RULE_REVOKE,
    TX_TYPE_PAYMENT_STEP,
    TX_TYPE_PAYMENT_HOLDING_OPEN,
    TX_TYPE_PAYMENT_HOLDING_TOPUP,
})

# --- Trigger & leg mode enums (written/read on bv[8] streams) ----------------

TRIGGER_ARRIVAL = 1
TRIGGER_CLAIM_DRAW = 2
TRIGGER_CLOCK_SWEEP = 3
TRIGGER_DIRECT_OPEN = 4

# Sentinel slot value for OPEN_HOLDING legs: pin the emitting rule's own hash
# (lets one self-contained rule handle DIRECT_OPEN + CLAIM_DRAW + CLOCK_SWEEP
# without wrapper rules or cyclic sub_rule hashes).
SELF_SUB_RULE_SLOT = 255

LEG_MODE_NOP = 0
LEG_MODE_DIRECT_PAY = 1
LEG_MODE_OPEN_HOLDING = 2
LEG_MODE_REFUND_TO_ORIGIN = 3
LEG_MODE_PAY_TO_OWNER = 4
# Receipt-only mode code for terminal closing refund of remaining principal/reserve
LEG_MODE_CLOSE_REFUND = 5
VALID_LEG_MODES = frozenset({
    LEG_MODE_NOP,
    LEG_MODE_DIRECT_PAY,
    LEG_MODE_OPEN_HOLDING,
    LEG_MODE_REFUND_TO_ORIGIN,
    LEG_MODE_PAY_TO_OWNER,
})

MAX_LEGS_PER_STEP = 4

# Holding close outcomes folded into the constant-size resolved commitment.
OUTCOME_CLOSED_RULE = 1
OUTCOME_CLOSED_SWEEP_FORCED = 2
OUTCOME_CLOSED_ZERO_BALANCE = 3

# --- Consensus-frozen static rule complexity limits (TFDS-v3.1) --------------
# Bounded-normalisation fragment derived empirically from pinned IDNI/tau-lang
# v0.8.5 (6ea436e8) `tau.get_interpreter` build-cost isolation (v3.1 closes the
# bitwise-guard & deep-nonlinear blowup surfaced by @forkproven fc6f3546):
#   1. ZERO bitwise ops (&, |, ^, ', <<, >>) anywhere (linear +, - only)
#   2. ZERO non-linear ops (*, /, %) inside guard conditions `Cond`; ZERO
#      arithmetic on bv[64] inside guards; <= 1 linear op per guard comparison
#      and <= 4 guard arithmetic ops total
#   3. ZERO non-linear ops (*, /, %) on bv[64] anywhere; non-linear nesting
#      depth <= 2 in bv[24] leaf RHS (permits (a * bps) / 10000, blocks 3-deep)
#   4. Flat top-level DNF guards only (ZERO '||' under '&&', ZERO '!' over compound
#      formulas, <= 4 disjuncts/guard, <= 4 '||' total)
#   5. Tight decision-tree & output-product bounds (<= 4 leaves, depth <= 3,
#      leaves * outputs <= 36, cond_cmps <= 18, per_guard <= 12, bv384_cmps <= 2,
#      divmod <= 4, mul <= 4, nodes <= 200)

MAX_PAYMENT_RULE_BYTES = 2048
MAX_PAYMENT_RULE_NODES = 200
MAX_PAYMENT_RULE_DEPTH = 18
MAX_PAYMENT_RULE_COMPARISONS = 64
MAX_PAYMENT_RULE_COND_COMPARISONS = 18
MAX_PAYMENT_RULE_COND_CMPS_PER_GUARD = 12
MAX_PAYMENT_RULE_COND_DISJUNCTS = 4
MAX_PAYMENT_RULE_COND_OR_OPS = 4
MAX_PAYMENT_RULE_LEAVES = 4
MAX_PAYMENT_RULE_DECISION_DEPTH = 3
MAX_PAYMENT_RULE_OUTPUTS = 16
MAX_PAYMENT_RULE_LEAF_OUTPUT_PRODUCT = 36
MAX_PAYMENT_RULE_BV384_CMPS = 2
MAX_PAYMENT_RULE_ARITH_OPS = 24
MAX_PAYMENT_RULE_GUARD_ARITH_OPS = 4
MAX_PAYMENT_RULE_GUARD_ARITH_PER_CMP = 1
MAX_PAYMENT_RULE_DIVMOD_OPS = 4
MAX_PAYMENT_RULE_MUL_OPS = 4
MAX_PAYMENT_RULE_NONLINEAR_DEPTH = 2

MAX_RULE_PAYEES = 8
MAX_RULE_SUB_RULES = 8

# --- Consensus-frozen storage & per-block execution bounds -------------------

MAX_PAYMENT_RULES_PER_ACCOUNT = 8
MAX_PAYMENT_RULES_TOTAL = 4096
MAX_OPEN_HOLDINGS_PER_ACCOUNT = 32
MAX_OPEN_HOLDINGS_TOTAL = 4096
MAX_HOLDING_WAKE_WINDOW_SECONDS = 7_776_000  # 90 days (matches retractable.py)

# Sweep fee floor: ensures finite fee_reserve ALWAYS drains on periodic wakes
# even on networks where o9 is 0, making perpetual escrow mathematically impossible.
MIN_SWEEP_STEP_FEE = 10

MAX_PAYMENT_REGISTRATIONS_PER_BLOCK = 4
MAX_ARRIVAL_STEPS_PER_BLOCK = 16
MAX_HOLDING_DRAW_STEPS_PER_BLOCK = 16
MAX_SWEEP_STEPS_PER_BLOCK = 8
MAX_TOTAL_PAYMENT_STEPS_PER_BLOCK = 32
# Unified distinct compiled rule-text budget per block (keyed by rule_text hash):
#   - User txs (registrations + arrivals + opens + draws) may use <= 4 distinct rule texts.
#   - Sweeps share the same set and may add up to 2 more (total <= 6 distinct compiles/block),
#     so user txs can NEVER starve due clock sweeps AND even a 100% cold-cache post-restart
#     validator performs at most 6 native compiles/block.
MAX_DISTINCT_PAYMENT_RULE_TEXTS_TX_PER_BLOCK = 4
MAX_DISTINCT_PAYMENT_RULE_TEXTS_PER_BLOCK = 6
# Hard per-block receipt ceiling (<= 32 steps * 4 legs + 8 close refunds = 136 <= 160;
# ~210 B canonical receipt -> <= 33.6 KB/block).
MAX_PAYMENT_RECEIPTS_PER_BLOCK = 160
MAX_CASCADE_DEPTH = 0  # single-hop: rule-emitted credits never re-trigger arrivals

ZERO_ACC = bytes(32)

_PUBKEY_RE = re.compile(r"^[0-9a-f]{96}$")
_HASH32_RE = re.compile(r"^[0-9a-f]{64}$")
_SLOT_RE = re.compile(r"^(?:arrival|template:[a-z0-9_-]{1,32})$")
_U64_MAX = 0xFFFFFFFFFFFFFFFF
_BV384_ALLOWED_CMPS = frozenset({"=", "!="})
_DIVMOD_OPS = frozenset({"/", "%"})
_NONLINEAR_OPS = frozenset({"*", "/", "%"})
_ARITH_ALLOWED_OPS = frozenset({"+", "-", "*", "/", "%"})
_COND_LEVELS = ("||", "&&")


class PaymentRuleError(ValueError):
    """A payment rule or payment transaction violates consensus structure or TFDS."""


@dataclass(frozen=True)
class PaymentRuleScreen:
    """Verified static metrics for an admissible TFDS-v3 payment rule."""

    shape: RuleShape
    declared_outputs: FrozenSet[int]
    declared_inputs: FrozenSet[int]
    leaves: int
    decision_depth: int
    cond_cmps: int
    max_guard_cmps: int
    cond_or_ops: int
    bv384_cmps: int
    arith_ops: int
    divmod_ops: int
    mul_ops: int


# --------------------------------------------------------------------------- #
# Total Functional Determinism Screen (TFDS-v3 — Bounded-Normalisation)
# --------------------------------------------------------------------------- #

class _TFDSParser:
    """Strict structural checker proving BOTH total functional determinism AND
    bounded normalisation cost on pinned IDNI/tau-lang v0.8.5:
      Tree  := Cond ? Tree : Tree | Leaf
      Cond  := Conj ('||' Conj)*   [flat top-level DNF, <= 4 disjuncts, ZERO '||'
                                    inside '&&', ZERO '!' over compound formulas,
                                    pure linear (+, -) input atoms only, ZERO *,/,%]
      Leaf  := Assign ('&&' Assign)*
      Assign:= o_k[t]:bv[W_k] = InputExpr (pure-input expr; ZERO *,/,% on bv[64];
                                           nonzero constant right-hand / % divisor)
    Every leaf must assign the EXACT same output set S with 300 in S.
    """

    def __init__(self, tokens: List[Tuple[str, object, int]]):
        self.tokens = tokens
        self.pos = 0
        self.match = self._match_parens(tokens)
        self.leaves = 0
        self.max_decision_depth = 0
        self.cond_cmps = 0
        self.max_guard_cmps = 0
        self.cond_or_ops = 0
        self.bv384_cmps = 0
        self.arith_ops = 0
        self.guard_arith_ops = 0
        self.divmod_ops = 0
        self.mul_ops = 0
        self.max_nonlinear_depth = 0
        self.leaf_output_sets: List[FrozenSet[int]] = []
        self.inputs_used: set[int] = set()

    @staticmethod
    def _match_parens(tokens) -> dict:
        stack: List[int] = []
        match = {}
        for i, (kind, value, _) in enumerate(tokens):
            if kind == "op" and value == "(":
                stack.append(i)
            elif kind == "op" and value == ")":
                match[stack.pop()] = i
        return match

    def peek(self, offset: int = 0):
        i = self.pos + offset
        return self.tokens[i] if i < len(self.tokens) else None

    def peek_op(self, offset: int = 0) -> Optional[str]:
        tok = self.peek(offset)
        return tok[1] if tok is not None and tok[0] == "op" else None

    def expect_op(self, op: str) -> None:
        tok = self.peek()
        if tok is None or tok[0] != "op" or tok[1] != op:
            raise PaymentRuleError(f"TFDS syntax error: expected '{op}'.")
        self.pos += 1

    def _annotation(self) -> int:
        self.expect_op(":")
        tok = self.peek()
        if tok is None or tok[0] != "ident" or tok[1] != "bv":
            raise PaymentRuleError("TFDS requires explicit :bv[N] annotations.")
        self.pos += 1
        self.expect_op("[")
        ntok = self.peek()
        if ntok is None or ntok[0] != "num":
            raise PaymentRuleError("TFDS expected bitvector width.")
        width = int(ntok[1])
        self.pos += 1
        self.expect_op("]")
        return width

    def _read_lit_value(self, raw: str) -> int:
        body = raw[1:-1].strip()
        if body.startswith("#x"):
            return int(body[2:], 16)
        if body.startswith("#b"):
            return int(body[2:], 2)
        return int(body)

    # -- Pure-input bitvector expressions -----------------------------------

    def parse_input_primary(self, *, in_guard: bool = False) -> Tuple[int, Optional[int], int]:
        """Returns (width, const_int_or_None, nonlinear_depth). Forbids any o* stream ref."""
        tok = self.peek()
        if tok is None:
            raise PaymentRuleError("unexpected end of expression.")
        kind, value, _ = tok
        if kind == "op" and value == "(":
            self.pos += 1
            width, cval, nl_depth = self.parse_input_bf(in_guard=in_guard)
            self.expect_op(")")
            return self._postfix(width, cval, nl_depth, in_guard=in_guard)
        if kind == "ref":
            io, idx = value
            self.pos += 1
            width = self._annotation()
            if io != "i":
                raise PaymentRuleError(
                    f"output stream o{idx} cannot appear inside a guard or RHS expression "
                    "(functional determinism requires pure-input expressions)."
                )
            expected = tau_defs.PAYMENT_INPUT_WIDTHS.get(idx)
            if expected is None:
                raise PaymentRuleError(f"input stream i{idx} is outside the payment band (i300..i314).")
            if width != expected:
                raise PaymentRuleError(
                    f"input stream i{idx} must be typed bv[{expected}], got bv[{width}]."
                )
            self.inputs_used.add(idx)
            return self._postfix(width, None, 0, in_guard=in_guard)
        if kind == "lit":
            self.pos += 1
            cval = self._read_lit_value(value)
            width = self._annotation()
            return self._postfix(width, cval, 0, in_guard=in_guard)
        if kind == "num":
            if value not in ("0", "1"):
                raise PaymentRuleError("unbraced numerals other than 0/1 are forbidden.")
            self.pos += 1
            if self.peek_op() == ":":
                width = self._annotation()
            else:
                raise PaymentRuleError("TFDS requires explicit :bv[N] on constants.")
            return self._postfix(width, int(value), 0, in_guard=in_guard)
        raise PaymentRuleError(f"unexpected token {value!r} in input expression.")

    def _postfix(
        self, width: int, cval: Optional[int], nl_depth: int, *, in_guard: bool = False
    ) -> Tuple[int, Optional[int], int]:
        if self.peek_op() == "'":
            raise PaymentRuleError(
                "bitwise complement \"'\" is forbidden in TFDS payment rules "
                "(only linear +, - and bv[24] leaf *, /, % are permitted)."
            )
        return width, cval, nl_depth

    def parse_input_bf(self, *, in_guard: bool = False) -> Tuple[int, Optional[int], int]:
        lw, lc, lnl = self.parse_input_primary(in_guard=in_guard)
        kind: Optional[str] = None
        while True:
            op = self.peek_op()
            if op not in _BF_OPS:
                return lw, lc, lnl
            if op not in _ARITH_ALLOWED_OPS:
                raise PaymentRuleError(
                    f"bitwise operator '{op}' is forbidden in TFDS payment rules "
                    "(only linear +, - and bv[24] leaf *, /, % are permitted)."
                )
            if lw == 384:
                raise PaymentRuleError(
                    f"operator '{op}' on bv[384] is forbidden; bv[384] streams support = and != only."
                )
            if in_guard and op in _NONLINEAR_OPS:
                raise PaymentRuleError(
                    f"non-linear operator '{op}' is forbidden inside guard conditions "
                    "(guards must use linear +, - and comparisons only)."
                )
            if in_guard and lw == 64:
                raise PaymentRuleError(
                    f"arithmetic operator '{op}' on bv[64] is forbidden inside guard conditions "
                    "(use direct bv[64] comparisons in guards; + / - on bv[64] is allowed in leaf RHS)."
                )
            if lw == 64 and op in _NONLINEAR_OPS:
                raise PaymentRuleError(
                    f"non-linear operator '{op}' on bv[64] is forbidden "
                    "(bv[64] timestamp/height expressions support +, - and comparisons only)."
                )
            if kind is None:
                kind = op
            elif op != kind:
                raise PaymentRuleError(f"operators '{kind}' and '{op}' require parentheses.")
            elif op not in _BF_ASSOCIATIVE:
                raise PaymentRuleError(f"chained '{op}' requires parentheses.")
            self.pos += 1
            rw, rc, rnl = self.parse_input_primary(in_guard=in_guard)
            if rw != lw:
                raise PaymentRuleError(
                    f"bitvector width mismatch across '{op}': bv[{lw}] vs bv[{rw}]."
                )
            if op in _LITERAL_OPERAND_OPS and lc is None and rc is None:
                raise PaymentRuleError(f"'{op}' requires a constant operand.")
            if op in _DIVMOD_OPS:
                if rc is None or rc == 0:
                    raise PaymentRuleError(
                        f"'{op}' requires a strictly positive constant right-hand divisor."
                    )
                self.divmod_ops += 1
            elif op == "*":
                self.mul_ops += 1
            if op in _NONLINEAR_OPS:
                lnl = max(lnl, rnl) + 1
                if lnl > self.max_nonlinear_depth:
                    self.max_nonlinear_depth = lnl
                if lnl > MAX_PAYMENT_RULE_NONLINEAR_DEPTH:
                    raise PaymentRuleError(
                        f"nested non-linear arithmetic depth exceeds "
                        f"MAX_PAYMENT_RULE_NONLINEAR_DEPTH ({lnl} > {MAX_PAYMENT_RULE_NONLINEAR_DEPTH})."
                    )
            else:
                lnl = max(lnl, rnl)
            self.arith_ops += 1
            lc = None  # compound expression treated as non-literal
        return lw, lc, lnl

    # -- Pure-input boolean guard condition (flat top-level DNF only) --------

    def parse_cond(self) -> None:
        """Enforce flat top-level DNF guards:
          Cond := Conj ('||' Conj)*   (at most MAX_PAYMENT_RULE_COND_DISJUNCTS)
          Conj := Atom ('&&' Atom)*   (ZERO '||' nested under '&&')
          Atom := ['!'] Cmp           (ZERO '!' over compound '&&'/'||')
        Eliminates CNF-to-DNF, 3-way OR under AND, and De Morgan !(a && b) blowups.
        """
        before_cmps = self.cond_cmps
        # Unwrap outer grouping parentheses around the entire guard condition.
        if self.peek_op() == "(" and self._is_cond_group_paren():
            self.pos += 1
            self._parse_cond_dnf(allow_or=True)
            self.expect_op(")")
        else:
            self._parse_cond_dnf(allow_or=True)
        guard_cmps = self.cond_cmps - before_cmps
        if guard_cmps > self.max_guard_cmps:
            self.max_guard_cmps = guard_cmps
        if guard_cmps > MAX_PAYMENT_RULE_COND_CMPS_PER_GUARD:
            raise PaymentRuleError(
                f"single guard exceeds MAX_PAYMENT_RULE_COND_CMPS_PER_GUARD "
                f"({guard_cmps} > {MAX_PAYMENT_RULE_COND_CMPS_PER_GUARD})."
            )

    def _is_cond_group_paren(self) -> bool:
        """True if '(' at self.pos wraps a boolean subformula (not a bitvector operand)."""
        close = self.match[self.pos]
        after = self.tokens[close + 1: close + 2]
        if after and after[0][0] == "op" and (
            after[0][1] in _CMP_OPS or after[0][1] in _BF_OPS or after[0][1] == "'"
        ):
            return False
        return True

    def _parse_cond_dnf(self, *, allow_or: bool) -> None:
        disjuncts = 1
        self._parse_cond_conj()
        while self.peek_op() == "||":
            if not allow_or:
                raise PaymentRuleError(
                    "disjunction '||' nested under conjunction '&&' is forbidden "
                    "(TFDS-v3 requires flat top-level DNF guards)."
                )
            self.pos += 1
            disjuncts += 1
            self.cond_or_ops += 1
            if disjuncts > MAX_PAYMENT_RULE_COND_DISJUNCTS:
                raise PaymentRuleError(
                    f"guard exceeds MAX_PAYMENT_RULE_COND_DISJUNCTS "
                    f"({disjuncts} > {MAX_PAYMENT_RULE_COND_DISJUNCTS})."
                )
            self._parse_cond_conj()

    def _parse_cond_conj(self) -> None:
        self._parse_cond_atom(inside_conj=False)
        while self.peek_op() == "&&":
            self.pos += 1
            self._parse_cond_atom(inside_conj=True)

    def _parse_cond_atom(self, *, inside_conj: bool) -> None:
        negated = False
        while self.peek_op() == "!":
            self.pos += 1
            negated = True
        tok = self.peek()
        if tok is None:
            raise PaymentRuleError("unexpected end of condition.")
        if tok[0] == "op" and tok[1] == "(":
            if not self._is_cond_group_paren():
                self._cond_cmp()
                return
            self.pos += 1
            if negated:
                # Forbid '!(a && b)' and '!(a || b)' (De Morgan disguised CNF);
                # only allow '!(cmp)' over a single atomic comparison.
                if self.peek_op() == "(" and self._is_cond_group_paren():
                    self.pos += 1
                    self._cond_cmp()
                    if self.peek_op() in ("&&", "||"):
                        raise PaymentRuleError(
                            "negation '!' over compound boolean formula is forbidden "
                            "(prevents De Morgan CNF blowup; negate atomic comparisons directly)."
                        )
                    self.expect_op(")")
                else:
                    self._cond_cmp()
                if self.peek_op() != ")":
                    raise PaymentRuleError(
                        "negation '!' over compound boolean formula is forbidden "
                        "(prevents De Morgan CNF blowup; negate atomic comparisons directly)."
                    )
                self.expect_op(")")
                return
            # Unnegated parenthesized boolean subformula inside a conjunction:
            # permit nested '&&' grouping, forbid nested '||' under '&&'.
            # If not yet in a conjunction, check whether a trailing '&&' follows
            # after the matching ')' (e.g. '(a || b) && (c || d)').
            close = self.match[self.pos - 1]
            after = self.tokens[close + 1: close + 2]
            in_and_context = inside_conj or (
                bool(after) and after[0][0] == "op" and after[0][1] == "&&"
            )
            if in_and_context:
                self._parse_cond_conj()
                if self.peek_op() == "||":
                    raise PaymentRuleError(
                        "disjunction '||' nested under conjunction '&&' is forbidden "
                        "(TFDS-v3 requires flat top-level DNF guards)."
                    )
            else:
                self._parse_cond_dnf(allow_or=True)
            self.expect_op(")")
        else:
            self._cond_cmp()

    def _cond_cmp(self) -> None:
        before_arith = self.arith_ops
        lw, _, _ = self.parse_input_bf(in_guard=True)
        op = self.peek_op()
        if op not in _CMP_OPS:
            raise PaymentRuleError("expected comparison operator in guard condition.")
        self.pos += 1
        rw, _, _ = self.parse_input_bf(in_guard=True)
        if lw != rw:
            raise PaymentRuleError(
                f"bitvector width mismatch across '{op}': bv[{lw}] vs bv[{rw}]."
            )
        cmp_arith = self.arith_ops - before_arith
        if cmp_arith > MAX_PAYMENT_RULE_GUARD_ARITH_PER_CMP:
            raise PaymentRuleError(
                f"guard comparison exceeds MAX_PAYMENT_RULE_GUARD_ARITH_PER_CMP "
                f"({cmp_arith} > {MAX_PAYMENT_RULE_GUARD_ARITH_PER_CMP})."
            )
        self.guard_arith_ops += cmp_arith
        self.cond_cmps += 1
        if lw == 384:
            if op not in _BV384_ALLOWED_CMPS:
                raise PaymentRuleError(
                    f"comparison '{op}' on bv[384] is forbidden; only '=' and '!=' are permitted."
                )
            self.bv384_cmps += 1

    # -- Functional leaf (conjunction of exact o_k = InputExpr) -------------

    def _starts_with_output_assign(self) -> bool:
        """Peek past leading '(' to see if this sub-expression begins with an o<k> ref."""
        i = self.pos
        while i < len(self.tokens) and self.tokens[i][0] == "op" and self.tokens[i][1] == "(":
            i += 1
        if i >= len(self.tokens):
            return False
        tok = self.tokens[i]
        return tok[0] == "ref" and tok[1][0] == "o"

    def _contains_question_at_top(self, start: int, end: int) -> bool:
        depth = 0
        for i in range(start, end):
            k, v, _ = self.tokens[i]
            if k == "op":
                if v == "(":
                    depth += 1
                elif v == ")":
                    depth -= 1
                elif v == "?" and depth == 0:
                    return True
        return False

    def parse_tree(self, depth: int) -> None:
        # Unwrap redundant outer parens around a whole subtree
        while self.peek_op() == "(" and self._is_wrapped_subtree():
            self.pos += 1
            self.parse_tree(depth)
            self.expect_op(")")
            return

        if self._starts_with_output_assign():
            self.leaves += 1
            if self.leaves > MAX_PAYMENT_RULE_LEAVES:
                raise PaymentRuleError(
                    f"payment rule exceeds MAX_PAYMENT_RULE_LEAVES ({MAX_PAYMENT_RULE_LEAVES})."
                )
            self.max_decision_depth = max(self.max_decision_depth, depth)
            assigned = self.parse_leaf()
            self.leaf_output_sets.append(frozenset(assigned))
            return

        # Must be a decision node: Cond ? Tree : Tree
        next_depth = depth + 1
        if next_depth > MAX_PAYMENT_RULE_DECISION_DEPTH:
            raise PaymentRuleError(
                f"decision tree depth exceeds MAX_PAYMENT_RULE_DECISION_DEPTH "
                f"({MAX_PAYMENT_RULE_DECISION_DEPTH})."
            )
        self.parse_cond()
        if self.peek_op() != "?":
            raise PaymentRuleError(
                "non-functional rule form: payment rules must be pure-input '? :' "
                "decision trees whose leaves assign every output via '=' "
                "(implications '->', disjunctions over outputs, and inequalities on outputs are forbidden)."
            )
        self.pos += 1
        self.parse_tree(next_depth)
        self.expect_op(":")
        self.parse_tree(next_depth)

    def _is_wrapped_subtree(self) -> bool:
        """True if '(' at self.pos wraps a whole tree (not just the cond of a `(...) ? ... : ...`)."""
        close = self.match[self.pos]
        nxt = self.tokens[close + 1] if close + 1 < len(self.tokens) else None
        if nxt is not None and nxt[0] == "op" and nxt[1] in ("?", "&&", "||"):
            return False
        return True

    def parse_leaf(self) -> List[int]:
        assigned: List[int] = []
        seen: set[int] = set()
        self._parse_leaf_conj(assigned, seen)
        return assigned

    def _parse_leaf_conj(self, assigned: List[int], seen: set[int]) -> None:
        while True:
            self._parse_assign_item(assigned, seen)
            if self.peek_op() == "&&":
                self.pos += 1
            else:
                break

    def _parse_assign_item(self, assigned: List[int], seen: set[int]) -> None:
        if self.peek_op() == "(":
            self.pos += 1
            self._parse_leaf_conj(assigned, seen)
            self.expect_op(")")
            return
        tok = self.peek()
        if tok is None or tok[0] != "ref" or tok[1][0] != "o":
            raise PaymentRuleError(
                "leaf clauses must be conjunctions of exact assignments "
                "'o<k>[t]:bv[W] = <pure-input-expr>'."
            )
        _, idx = tok[1]
        self.pos += 1
        lhs_w = self._annotation()
        expected = tau_defs.PAYMENT_OUTPUT_WIDTHS.get(idx)
        if expected is None:
            raise PaymentRuleError(
                f"output stream o{idx} is outside the payment band (o300..o322)."
            )
        if lhs_w != expected:
            raise PaymentRuleError(
                f"output stream o{idx} must be typed bv[{expected}], got bv[{lhs_w}]."
            )
        op = self.peek_op()
        if op != "=":
            raise PaymentRuleError(
                f"output stream o{idx} must be constrained by exact '=', got {op!r} "
                "(relational output constraints are non-deterministic and forbidden)."
            )
        self.pos += 1
        rhs_w, _, _ = self.parse_input_bf()
        if rhs_w != lhs_w:
            raise PaymentRuleError(
                f"output assignment o{idx}:bv[{lhs_w}] has RHS width bv[{rhs_w}]."
            )
        if idx in seen:
            raise PaymentRuleError(
                f"output stream o{idx} is assigned more than once in the same leaf."
            )
        seen.add(idx)
        assigned.append(idx)


def screen_payment_rule_text(rule_text: str) -> PaymentRuleScreen:
    """Validate `rule_text` against `rule_fragment` + TFDS determinism + static bounds.

    Pure stdlib, deterministic, <1 ms. Raises PaymentRuleError on any violation.
    """
    if not isinstance(rule_text, str) or not rule_text.strip():
        raise PaymentRuleError("rule_text must be a non-empty string.")
    raw_bytes = len(rule_text.encode("utf-8"))
    if raw_bytes > MAX_PAYMENT_RULE_BYTES:
        raise PaymentRuleError(
            f"payment rule exceeds MAX_PAYMENT_RULE_BYTES ({raw_bytes} > {MAX_PAYMENT_RULE_BYTES})."
        )
    try:
        shape = parse_rule_unit(rule_text)
    except RuleFragmentError as exc:
        raise PaymentRuleError(f"rule_fragment violation: {exc.message}") from exc

    if shape.nodes > MAX_PAYMENT_RULE_NODES:
        raise PaymentRuleError(
            f"payment rule exceeds MAX_PAYMENT_RULE_NODES ({shape.nodes} > {MAX_PAYMENT_RULE_NODES})."
        )
    if shape.depth > MAX_PAYMENT_RULE_DEPTH:
        raise PaymentRuleError(
            f"payment rule exceeds MAX_PAYMENT_RULE_DEPTH ({shape.depth} > {MAX_PAYMENT_RULE_DEPTH})."
        )
    if shape.comparisons > MAX_PAYMENT_RULE_COMPARISONS:
        raise PaymentRuleError(
            f"payment rule exceeds MAX_PAYMENT_RULE_COMPARISONS "
            f"({shape.comparisons} > {MAX_PAYMENT_RULE_COMPARISONS})."
        )

    # Verify every stream reference sits strictly inside the frozen payment band.
    for ref in shape.refs:
        if ref.io == "i":
            exp = tau_defs.PAYMENT_INPUT_WIDTHS.get(ref.index)
            if exp is None:
                raise PaymentRuleError(
                    f"input stream i{ref.index} is outside the payment band (i300..i314)."
                )
            if ref.width != exp:
                raise PaymentRuleError(
                    f"input stream i{ref.index} must be bv[{exp}], got bv[{ref.width}]."
                )
        elif ref.io == "o":
            exp = tau_defs.PAYMENT_OUTPUT_WIDTHS.get(ref.index)
            if exp is None:
                raise PaymentRuleError(
                    f"output stream o{ref.index} is outside the payment band (o300..o322)."
                )
            if ref.width != exp:
                raise PaymentRuleError(
                    f"output stream o{ref.index} must be bv[{exp}], got bv[{ref.width}]."
                )

    body = rule_text.rstrip(" \t\r\n")
    if body.endswith("."):
        body = body[:-1]
    tokens = _tokenize(body)
    # Tokens start with: ident('always'), op('('), ..., op(')')
    inner_tokens = tokens[2:-1]
    parser = _TFDSParser(inner_tokens)
    parser.parse_tree(0)
    if parser.pos != len(inner_tokens):
        raise PaymentRuleError(
            f"unexpected trailing token {inner_tokens[parser.pos][1]!r} after TFDS decision tree."
        )

    if not parser.inputs_used:
        raise PaymentRuleError("payment rule must read at least one payment-band input stream.")
    if not parser.leaf_output_sets:
        raise PaymentRuleError("payment rule has no output assignment leaves.")

    first_set = parser.leaf_output_sets[0]
    for leaf_idx, oset in enumerate(parser.leaf_output_sets[1:], start=2):
        if oset != first_set:
            missing = sorted(first_set - oset)
            extra = sorted(oset - first_set)
            raise PaymentRuleError(
                f"unconstrained or inconsistent outputs on leaf #{leaf_idx}: "
                f"missing={[f'o{i}' for i in missing]} extra={[f'o{i}' for i in extra]}."
            )
    if 300 not in first_set:
        raise PaymentRuleError("payment rule must assign accept stream o300[t]:bv[8] on every leaf.")
    if len(first_set) > MAX_PAYMENT_RULE_OUTPUTS:
        raise PaymentRuleError(
            f"payment rule exceeds MAX_PAYMENT_RULE_OUTPUTS ({len(first_set)} > {MAX_PAYMENT_RULE_OUTPUTS})."
        )
    leaf_out_prod = parser.leaves * len(first_set)
    if leaf_out_prod > MAX_PAYMENT_RULE_LEAF_OUTPUT_PRODUCT:
        raise PaymentRuleError(
            f"payment rule exceeds MAX_PAYMENT_RULE_LEAF_OUTPUT_PRODUCT "
            f"({leaf_out_prod} > {MAX_PAYMENT_RULE_LEAF_OUTPUT_PRODUCT})."
        )
    if parser.cond_cmps > MAX_PAYMENT_RULE_COND_COMPARISONS:
        raise PaymentRuleError(
            f"payment rule exceeds MAX_PAYMENT_RULE_COND_COMPARISONS "
            f"({parser.cond_cmps} > {MAX_PAYMENT_RULE_COND_COMPARISONS})."
        )
    if parser.cond_or_ops > MAX_PAYMENT_RULE_COND_OR_OPS:
        raise PaymentRuleError(
            f"payment rule exceeds MAX_PAYMENT_RULE_COND_OR_OPS "
            f"({parser.cond_or_ops} > {MAX_PAYMENT_RULE_COND_OR_OPS})."
        )
    if parser.bv384_cmps > MAX_PAYMENT_RULE_BV384_CMPS:
        raise PaymentRuleError(
            f"payment rule exceeds MAX_PAYMENT_RULE_BV384_CMPS "
            f"({parser.bv384_cmps} > {MAX_PAYMENT_RULE_BV384_CMPS})."
        )
    if parser.arith_ops > MAX_PAYMENT_RULE_ARITH_OPS:
        raise PaymentRuleError(
            f"payment rule exceeds MAX_PAYMENT_RULE_ARITH_OPS "
            f"({parser.arith_ops} > {MAX_PAYMENT_RULE_ARITH_OPS})."
        )
    if parser.guard_arith_ops > MAX_PAYMENT_RULE_GUARD_ARITH_OPS:
        raise PaymentRuleError(
            f"payment rule exceeds MAX_PAYMENT_RULE_GUARD_ARITH_OPS "
            f"({parser.guard_arith_ops} > {MAX_PAYMENT_RULE_GUARD_ARITH_OPS})."
        )
    if parser.divmod_ops > MAX_PAYMENT_RULE_DIVMOD_OPS:
        raise PaymentRuleError(
            f"payment rule exceeds MAX_PAYMENT_RULE_DIVMOD_OPS "
            f"({parser.divmod_ops} > {MAX_PAYMENT_RULE_DIVMOD_OPS})."
        )
    if parser.mul_ops > MAX_PAYMENT_RULE_MUL_OPS:
        raise PaymentRuleError(
            f"payment rule exceeds MAX_PAYMENT_RULE_MUL_OPS "
            f"({parser.mul_ops} > {MAX_PAYMENT_RULE_MUL_OPS})."
        )

    return PaymentRuleScreen(
        shape=shape,
        declared_outputs=first_set,
        declared_inputs=frozenset(parser.inputs_used),
        leaves=parser.leaves,
        decision_depth=parser.max_decision_depth,
        cond_cmps=parser.cond_cmps,
        max_guard_cmps=parser.max_guard_cmps,
        cond_or_ops=parser.cond_or_ops,
        bv384_cmps=parser.bv384_cmps,
        arith_ops=parser.arith_ops,
        divmod_ops=parser.divmod_ops,
        mul_ops=parser.mul_ops,
    )


# --------------------------------------------------------------------------- #
# Transaction parsing
# --------------------------------------------------------------------------- #

def _is_int(v: Any) -> bool:
    return isinstance(v, int) and not isinstance(v, bool)


def _check_pubkey(raw: Any, field_name: str) -> str:
    if not isinstance(raw, str) or not _PUBKEY_RE.match(raw):
        raise PaymentRuleError(f"{field_name} must be 96 lowercase hex characters.")
    from consensus.tx_checks import validate_bls_pubkey
    err = validate_bls_pubkey(raw, field_name)
    if err:
        raise PaymentRuleError(err)
    return raw


@dataclass(frozen=True)
class PaymentRuleRegisterTx:
    owner_pubkey: str
    rule_slot: str
    rule_text: str
    payees: Tuple[str, ...]
    sub_rules: Tuple[bytes, ...]

    @property
    def rule_hash(self) -> bytes:
        return compute_payment_rule_hash(
            self.owner_pubkey, self.rule_text, list(self.payees), list(self.sub_rules)
        )


@dataclass(frozen=True)
class PaymentRuleRevokeTx:
    owner_pubkey: str
    rule_slot: str


@dataclass(frozen=True)
class PaymentStepTx:
    caller_pubkey: str
    holding_id: bytes
    amount: int


@dataclass(frozen=True)
class PaymentHoldingOpenTx:
    owner_pubkey: str
    rule_slot: str
    amount: int
    init_r0: int = 0
    init_r1: int = 0
    init_r2: int = 0
    init_r3: int = 0


@dataclass(frozen=True)
class PaymentHoldingTopupTx:
    caller_pubkey: str
    holding_id: bytes
    principal_add: int = 0
    fee_reserve_add: int = 0


def parse_payment_rule_register(tx: Dict[str, Any]) -> PaymentRuleRegisterTx:
    if not isinstance(tx, dict):
        raise PaymentRuleError("transaction must be an object.")
    owner = _check_pubkey(tx.get("sender_pubkey"), "sender_pubkey")
    slot = tx.get("rule_slot")
    if not isinstance(slot, str) or not _SLOT_RE.match(slot):
        raise PaymentRuleError("rule_slot must be 'arrival' or 'template:<name>' (1..32 [a-z0-9_-]).")
    rule_text = tx.get("rule_text")
    if not isinstance(rule_text, str) or not rule_text.strip():
        raise PaymentRuleError("rule_text must be a non-empty string.")
    raw_payees = tx.get("payees", [])
    if not isinstance(raw_payees, list) or len(raw_payees) > MAX_RULE_PAYEES:
        raise PaymentRuleError(f"payees must be a list of at most {MAX_RULE_PAYEES} BLS pubkeys.")
    payees = tuple(_check_pubkey(pk, f"payees[{i}]") for i, pk in enumerate(raw_payees))

    raw_subs = tx.get("sub_rules", [])
    if not isinstance(raw_subs, list) or len(raw_subs) > MAX_RULE_SUB_RULES:
        raise PaymentRuleError(f"sub_rules must be a list of at most {MAX_RULE_SUB_RULES} rule hashes.")
    sub_rules: List[bytes] = []
    for i, sr in enumerate(raw_subs):
        if not isinstance(sr, str) or not _HASH32_RE.match(sr):
            raise PaymentRuleError(f"sub_rules[{i}] must be 64 lowercase hex characters.")
        sub_rules.append(bytes.fromhex(sr))

    return PaymentRuleRegisterTx(
        owner_pubkey=owner,
        rule_slot=slot,
        rule_text=rule_text.strip(),
        payees=payees,
        sub_rules=tuple(sub_rules),
    )


def parse_payment_rule_revoke(tx: Dict[str, Any]) -> PaymentRuleRevokeTx:
    if not isinstance(tx, dict):
        raise PaymentRuleError("transaction must be an object.")
    owner = _check_pubkey(tx.get("sender_pubkey"), "sender_pubkey")
    slot = tx.get("rule_slot")
    if not isinstance(slot, str) or not _SLOT_RE.match(slot):
        raise PaymentRuleError("rule_slot must be 'arrival' or 'template:<name>'.")
    return PaymentRuleRevokeTx(owner_pubkey=owner, rule_slot=slot)


def parse_payment_step(tx: Dict[str, Any]) -> PaymentStepTx:
    if not isinstance(tx, dict):
        raise PaymentRuleError("transaction must be an object.")
    caller = _check_pubkey(tx.get("sender_pubkey"), "sender_pubkey")
    raw_hid = tx.get("holding_id")
    if not isinstance(raw_hid, str) or not _HASH32_RE.match(raw_hid):
        raise PaymentRuleError("holding_id must be 64 lowercase hex characters.")
    amount = tx.get("amount")
    if not _is_int(amount) or amount < 0 or amount > tau_defs.MAX_TRANSFER_VALUE:
        raise PaymentRuleError(f"amount must be an integer in 0..{tau_defs.MAX_TRANSFER_VALUE}.")
    return PaymentStepTx(caller_pubkey=caller, holding_id=bytes.fromhex(raw_hid), amount=amount)


def parse_payment_holding_open(tx: Dict[str, Any]) -> PaymentHoldingOpenTx:
    if not isinstance(tx, dict):
        raise PaymentRuleError("transaction must be an object.")
    owner = _check_pubkey(tx.get("sender_pubkey"), "sender_pubkey")
    slot = tx.get("rule_slot")
    if not isinstance(slot, str) or not _SLOT_RE.match(slot):
        raise PaymentRuleError("rule_slot must be 'arrival' or 'template:<name>'.")
    amount = tx.get("amount")
    if not _is_int(amount) or amount <= 0 or amount > tau_defs.MAX_TRANSFER_VALUE:
        raise PaymentRuleError(f"amount must be an integer in 1..{tau_defs.MAX_TRANSFER_VALUE}.")
    regs: List[int] = []
    for k in ("init_r0", "init_r1", "init_r2", "init_r3"):
        val = tx.get(k, 0)
        if not _is_int(val) or val < 0 or val > tau_defs.MAX_TRANSFER_VALUE:
            raise PaymentRuleError(f"{k} must be an integer in 0..{tau_defs.MAX_TRANSFER_VALUE}.")
        regs.append(val)
    return PaymentHoldingOpenTx(
        owner_pubkey=owner,
        rule_slot=slot,
        amount=amount,
        init_r0=regs[0],
        init_r1=regs[1],
        init_r2=regs[2],
        init_r3=regs[3],
    )


def parse_payment_holding_topup(tx: Dict[str, Any]) -> PaymentHoldingTopupTx:
    if not isinstance(tx, dict):
        raise PaymentRuleError("transaction must be an object.")
    caller = _check_pubkey(tx.get("sender_pubkey"), "sender_pubkey")
    raw_hid = tx.get("holding_id")
    if not isinstance(raw_hid, str) or not _HASH32_RE.match(raw_hid):
        raise PaymentRuleError("holding_id must be 64 lowercase hex characters.")
    p_add = tx.get("principal_add", 0)
    f_add = tx.get("fee_reserve_add", 0)
    if not _is_int(p_add) or p_add < 0 or p_add > tau_defs.MAX_TRANSFER_VALUE:
        raise PaymentRuleError(f"principal_add must be an integer in 0..{tau_defs.MAX_TRANSFER_VALUE}.")
    if not _is_int(f_add) or f_add < 0 or f_add > tau_defs.MAX_TRANSFER_VALUE:
        raise PaymentRuleError(f"fee_reserve_add must be an integer in 0..{tau_defs.MAX_TRANSFER_VALUE}.")
    if p_add + f_add <= 0 or p_add + f_add > tau_defs.MAX_TRANSFER_VALUE:
        raise PaymentRuleError(
            f"principal_add + fee_reserve_add must be in 1..{tau_defs.MAX_TRANSFER_VALUE}."
        )
    return PaymentHoldingTopupTx(
        caller_pubkey=caller,
        holding_id=bytes.fromhex(raw_hid),
        principal_add=p_add,
        fee_reserve_add=f_add,
    )


# --------------------------------------------------------------------------- #
# Consensus state objects (immutable entries + PaymentBook)
# --------------------------------------------------------------------------- #

@dataclass(frozen=True)
class PaymentRuleEntry:
    rule_hash: bytes
    owner_pubkey: str
    rule_text: str
    payees: Tuple[str, ...]
    sub_rules: Tuple[bytes, ...]


@dataclass(frozen=True)
class PaymentHolding:
    holding_id: bytes
    origin_sender: str
    rule_owner: str
    pinned_rule_hash: bytes
    balance: int
    fee_reserve: int
    r0: int
    r1: int
    r2: int
    r3: int
    wake_at_ts: int
    created_at_ts: int
    step_count: int = 0


@dataclass(frozen=True)
class ActionLeg:
    index: int
    mode: int
    slot: int
    amount: int
    fee_reserve: int


@dataclass(frozen=True)
class DecodedStep:
    accepted: bool
    reason: str
    legs: Tuple[ActionLeg, ...]
    next_r0: int
    next_r1: int
    next_r2: int
    next_r3: int
    next_wake_at: int
    close_flag: int


@dataclass(frozen=True)
class PaymentReceipt:
    """Canonical committed payout record bound into per-payee completeness acc & block Merkle root."""

    block_height: int
    block_timestamp: int
    trigger_kind: int
    holding_id: bytes
    payer_pubkey: str
    payee_pubkey: str
    rule_owner_pubkey: str
    rule_hash: bytes
    leg_mode: int
    amount: int
    payee_seq: int
    receipt_hash: bytes

    def to_dict(self) -> Dict[str, Any]:
        return {
            "block_height": int(self.block_height),
            "block_timestamp": int(self.block_timestamp),
            "trigger_kind": int(self.trigger_kind),
            "holding_id": self.holding_id.hex(),
            "payer_pubkey": self.payer_pubkey,
            "payee_pubkey": self.payee_pubkey,
            "rule_owner_pubkey": self.rule_owner_pubkey,
            "rule_hash": self.rule_hash.hex(),
            "leg_mode": int(self.leg_mode),
            "amount": int(self.amount),
            "payee_seq": int(self.payee_seq),
            "receipt_hash": self.receipt_hash.hex(),
        }


def verify_payee_receipts_completeness(
    receipts: Sequence[Dict[str, Any]],
    committed_count: Optional[int],
    committed_acc_hex: Optional[str],
) -> Tuple[bool, str]:
    """Pure client-side completeness & integrity check against committed (count, acc).

    Detects:
      - missing commitment -> INCOMPLETE_NO_COMMITMENT
      - omitted/extra receipt -> INCOMPLETE_COUNT
      - non-contiguous payee_seq -> INCOMPLETE_SEQ
      - tampered receipt fields -> INCOMPLETE_HASH
      - swapped/reordered/forged receipt -> INCOMPLETE_ACC
    """
    if committed_count is None or committed_acc_hex is None:
        return False, "INCOMPLETE_NO_COMMITMENT"
    try:
        target_acc = bytes.fromhex(str(committed_acc_hex))
        if len(target_acc) != 32:
            return False, "INCOMPLETE_NO_COMMITMENT"
    except ValueError:
        return False, "INCOMPLETE_NO_COMMITMENT"
    if int(committed_count) < 0:
        return False, "INCOMPLETE_NO_COMMITMENT"

    if len(receipts) != int(committed_count):
        return False, "INCOMPLETE_COUNT"

    # Canonical ordering by payee_seq (allows presentation in any order, verifies full set 0..N-1).
    try:
        ordered = sorted(receipts, key=lambda r: int(r["payee_seq"]))
    except Exception:
        return False, "INCOMPLETE_SEQ"

    acc = ZERO_ACC
    for expected_seq, rec in enumerate(ordered):
        if int(rec.get("payee_seq", -1)) != expected_seq:
            return False, "INCOMPLETE_SEQ"
        try:
            recomputed = compute_payment_receipt_hash(
                block_height=int(rec["block_height"]),
                block_timestamp=int(rec["block_timestamp"]),
                trigger_kind=int(rec["trigger_kind"]),
                holding_id=bytes.fromhex(str(rec["holding_id"])),
                payer_pubkey=str(rec["payer_pubkey"]),
                payee_pubkey=str(rec["payee_pubkey"]),
                rule_owner_pubkey=str(rec["rule_owner_pubkey"]),
                rule_hash=bytes.fromhex(str(rec["rule_hash"])),
                leg_mode=int(rec["leg_mode"]),
                amount=int(rec["amount"]),
                payee_seq=expected_seq,
            )
            claimed = bytes.fromhex(str(rec["receipt_hash"]))
        except Exception:
            return False, "INCOMPLETE_HASH"
        if recomputed != claimed:
            return False, "INCOMPLETE_HASH"
        acc = compute_payment_payee_acc(acc, expected_seq, recomputed)

    if acc != target_acc:
        return False, "INCOMPLETE_ACC"
    return True, "COMPLETE"


def build_payment_inputs(
    *,
    trigger_kind: int,
    amount: int,
    block_timestamp: int,
    block_height: int,
    caller_pubkey: str,
    origin_sender: str,
    rule_owner: str,
    holding: Optional[PaymentHolding] = None,
    init_regs: Tuple[int, int, int, int] = (0, 0, 0, 0),
) -> Dict[str, str]:
    """Canonical bare payment-band input map keyed by `i300`..`i314`."""
    def _pk_lit(pk: str) -> str:
        return "0" if not pk else "#x" + pk.lower()

    r0 = holding.r0 if holding else init_regs[0]
    r1 = holding.r1 if holding else init_regs[1]
    r2 = holding.r2 if holding else init_regs[2]
    r3 = holding.r3 if holding else init_regs[3]

    return {
        "i300": str(int(trigger_kind)),
        "i301": str(int(amount)),
        "i302": str(int(holding.balance if holding else 0)),
        "i303": str(int(holding.fee_reserve if holding else 0)),
        "i304": str(int(block_timestamp)),
        "i305": str(int(block_height)),
        "i306": _pk_lit(caller_pubkey),
        "i307": _pk_lit(origin_sender),
        "i308": _pk_lit(rule_owner),
        "i309": str(int(r0)),
        "i310": str(int(r1)),
        "i311": str(int(r2)),
        "i312": str(int(r3)),
        "i313": str(int(holding.wake_at_ts if holding else 0)),
        "i314": str(int(holding.created_at_ts if holding else 0)),
    }


def decode_step_outputs(
    outputs: Dict[str, int],
    rule: PaymentRuleEntry,
    *,
    available_balance: int,
    block_timestamp: int,
    sweep_step_fee: int,
    holding: Optional[PaymentHolding] = None,
    sub_rule_exists=None,
) -> DecodedStep:
    """Validate and decode generic payment-band outputs `o300..o322`.

    Any output stream NOT referenced in `rule.rule_text` is absent from `outputs`
    and deterministically defaulted by the host (0 for leg fields / wake / close;
    preserved register for next_r0..r3 on holding steps, 0 on arrival).
    """
    def _refuse(reason: str) -> DecodedStep:
        return DecodedStep(
            accepted=False,
            reason=reason,
            legs=(),
            next_r0=holding.r0 if holding else 0,
            next_r1=holding.r1 if holding else 0,
            next_r2=holding.r2 if holding else 0,
            next_r3=holding.r3 if holding else 0,
            next_wake_at=holding.wake_at_ts if holding else 0,
            close_flag=0,
        )

    accept = outputs.get("o300", 0)
    if accept != 1:
        return _refuse("rule_refused_o300_zero")

    next_r0 = outputs.get("o317", holding.r0 if holding else 0)
    next_r1 = outputs.get("o318", holding.r1 if holding else 0)
    next_r2 = outputs.get("o319", holding.r2 if holding else 0)
    next_r3 = outputs.get("o320", holding.r3 if holding else 0)
    for rname, rval in (("o317", next_r0), ("o318", next_r1), ("o319", next_r2), ("o320", next_r3)):
        if not (0 <= rval <= tau_defs.MAX_TRANSFER_VALUE):
            return _refuse(f"register {rname} out of bv[24] range")

    next_wake_at = outputs.get("o321", 0)
    if next_wake_at < 0 or next_wake_at > _U64_MAX:
        return _refuse("invalid next_wake_at")
    close_flag = outputs.get("o322", 0)
    if close_flag not in (0, 1):
        return _refuse(f"invalid close_flag {close_flag}")

    min_reserve = 2 * max(int(sweep_step_fee), MIN_SWEEP_STEP_FEE)
    legs: List[ActionLeg] = []
    total_spent = 0

    for leg_idx in range(MAX_LEGS_PER_STEP):
        base = 301 + 4 * leg_idx
        mode = outputs.get(f"o{base}", 0)
        slot = outputs.get(f"o{base + 1}", 0)
        amt = outputs.get(f"o{base + 2}", 0)
        fres = outputs.get(f"o{base + 3}", 0)

        if mode not in VALID_LEG_MODES:
            return _refuse(f"leg{leg_idx}: unknown mode {mode}")
        if mode == LEG_MODE_NOP:
            if amt != 0 or fres != 0:
                return _refuse(f"leg{leg_idx}: NOP leg has non-zero amount or fee_reserve")
            continue

        if not (0 < amt <= tau_defs.MAX_TRANSFER_VALUE):
            return _refuse(f"leg{leg_idx}: amount {amt} out of range 1..{tau_defs.MAX_TRANSFER_VALUE}")
        if not (0 <= fres <= tau_defs.MAX_TRANSFER_VALUE):
            return _refuse(f"leg{leg_idx}: fee_reserve {fres} out of range")

        if mode == LEG_MODE_DIRECT_PAY:
            if fres != 0:
                return _refuse(f"leg{leg_idx}: DIRECT_PAY cannot set fee_reserve")
            if slot < 0 or slot >= len(rule.payees):
                return _refuse(f"leg{leg_idx}: payee slot {slot} out of range (len={len(rule.payees)})")
        elif mode == LEG_MODE_OPEN_HOLDING:
            if slot == SELF_SUB_RULE_SLOT:
                target_sub_hash = rule.rule_hash
            else:
                if slot < 0 or slot >= len(rule.sub_rules):
                    return _refuse(f"leg{leg_idx}: sub_rule slot {slot} out of range (len={len(rule.sub_rules)})")
                target_sub_hash = rule.sub_rules[slot]
            if sub_rule_exists is not None and not sub_rule_exists(target_sub_hash):
                return _refuse(f"leg{leg_idx}: sub_rule hash not registered")
            if fres < min_reserve:
                return _refuse(f"leg{leg_idx}: fee_reserve {fres} below minimum {min_reserve}")
            if not (block_timestamp < next_wake_at <= block_timestamp + MAX_HOLDING_WAKE_WINDOW_SECONDS):
                return _refuse(
                    f"leg{leg_idx}: OPEN_HOLDING next_wake_at={next_wake_at} outside "
                    f"({block_timestamp}, {block_timestamp + MAX_HOLDING_WAKE_WINDOW_SECONDS}]"
                )
        elif mode in (LEG_MODE_REFUND_TO_ORIGIN, LEG_MODE_PAY_TO_OWNER):
            if fres != 0:
                return _refuse(f"leg{leg_idx}: mode {mode} cannot set fee_reserve")

        total_spent += amt + fres
        if total_spent > available_balance:
            return _refuse(
                f"conservation violation: legs total {total_spent} > available {available_balance}"
            )
        legs.append(ActionLeg(leg_idx, mode, slot, amt, fres))

    return DecodedStep(
        accepted=True,
        reason="",
        legs=tuple(legs),
        next_r0=next_r0,
        next_r1=next_r1,
        next_r2=next_r2,
        next_r3=next_r3,
        next_wake_at=next_wake_at,
        close_flag=close_flag,
    )


class PaymentBook:
    """Consensus-owned registry of immutable payment rules, account slots, and
    open holdings with constant-size resolved commitment and O(log N) wake index.

    Composed as a field of ConsensusLifecycleManager so meta_hash, deepcopy,
    persistence, and reorg_to pick it up cleanly.
    """

    def __init__(self) -> None:
        self.rules: Dict[bytes, PaymentRuleEntry] = {}
        self.slots: Dict[Tuple[str, str], bytes] = {}
        self.holdings: Dict[bytes, PaymentHolding] = {}
        self._due: List[Tuple[int, bytes]] = []
        self._pin_counts: Dict[bytes, int] = {}
        self._rules_per_owner: Dict[str, int] = {}
        self._holdings_per_owner: Dict[str, int] = {}
        self._escrow: int = 0
        self.resolved_count: int = 0
        self.resolved_acc: bytes = ZERO_ACC
        # Per-payee completeness commitment: payee_pubkey -> (count, BLAKE3 acc)
        self.payee_commitments: Dict[str, Tuple[int, bytes]] = {}
        # Binary BLAKE3 Merkle root of all canonical PaymentReceipts emitted in the latest block
        self.last_block_receipts_root: bytes = ZERO_ACC
        self._root: Optional[bytes] = None

    def __deepcopy__(self, memo: Dict[int, Any]) -> "PaymentBook":
        clone = PaymentBook.__new__(PaymentBook)
        clone.rules = dict(self.rules)
        clone.slots = dict(self.slots)
        clone.holdings = dict(self.holdings)
        clone._due = list(self._due)
        clone._pin_counts = dict(self._pin_counts)
        clone._rules_per_owner = dict(self._rules_per_owner)
        clone._holdings_per_owner = dict(self._holdings_per_owner)
        clone._escrow = self._escrow
        clone.resolved_count = self.resolved_count
        clone.resolved_acc = self.resolved_acc
        clone.payee_commitments = dict(self.payee_commitments)
        clone.last_block_receipts_root = self.last_block_receipts_root
        clone._root = self._root
        memo[id(self)] = clone
        return clone

    def is_empty(self) -> bool:
        return (
            not self.rules
            and not self.slots
            and not self.holdings
            and self.resolved_count == 0
            and self.resolved_acc == ZERO_ACC
            and not self.payee_commitments
            and self.last_block_receipts_root == ZERO_ACC
        )

    def escrow_total(self) -> int:
        return self._escrow

    def root(self) -> bytes:
        if self._root is None:
            self._root = compute_payment_book_root(
                [
                    (r.rule_hash, r.owner_pubkey, r.rule_text, list(r.payees), list(r.sub_rules))
                    for r in self.rules.values()
                ],
                [(owner, slot, rhash) for (owner, slot), rhash in self.slots.items()],
                [
                    (
                        h.holding_id, h.origin_sender, h.rule_owner, h.pinned_rule_hash,
                        h.balance, h.fee_reserve, h.r0, h.r1, h.r2, h.r3,
                        h.wake_at_ts, h.created_at_ts, h.step_count,
                    )
                    for h in self.holdings.values()
                ],
                self.resolved_count,
                self.resolved_acc,
                payee_commitments=[
                    (pk, cnt, acc) for pk, (cnt, acc) in self.payee_commitments.items()
                ],
                last_block_receipts_root=self.last_block_receipts_root,
            )
        return self._root

    def get_payee_commitment(self, payee_pubkey: str) -> Tuple[int, bytes]:
        return self.payee_commitments.get(payee_pubkey, (0, ZERO_ACC))

    def record_receipt(
        self,
        *,
        block_height: int,
        block_timestamp: int,
        trigger_kind: int,
        holding_id: bytes,
        payer_pubkey: str,
        payee_pubkey: str,
        rule_owner_pubkey: str,
        rule_hash: bytes,
        leg_mode: int,
        amount: int,
    ) -> PaymentReceipt:
        """Append one canonical payout receipt and fold it into payee's committed (count, acc)."""
        prev_count, prev_acc = self.payee_commitments.get(payee_pubkey, (0, ZERO_ACC))
        rhash = compute_payment_receipt_hash(
            block_height=block_height,
            block_timestamp=block_timestamp,
            trigger_kind=trigger_kind,
            holding_id=holding_id,
            payer_pubkey=payer_pubkey,
            payee_pubkey=payee_pubkey,
            rule_owner_pubkey=rule_owner_pubkey,
            rule_hash=rule_hash,
            leg_mode=leg_mode,
            amount=amount,
            payee_seq=prev_count,
        )
        new_acc = compute_payment_payee_acc(prev_acc, prev_count, rhash)
        self.payee_commitments[payee_pubkey] = (prev_count + 1, new_acc)
        self._root = None
        return PaymentReceipt(
            block_height=int(block_height),
            block_timestamp=int(block_timestamp),
            trigger_kind=int(trigger_kind),
            holding_id=bytes(holding_id),
            payer_pubkey=payer_pubkey,
            payee_pubkey=payee_pubkey,
            rule_owner_pubkey=rule_owner_pubkey,
            rule_hash=bytes(rule_hash),
            leg_mode=int(leg_mode),
            amount=int(amount),
            payee_seq=prev_count,
            receipt_hash=rhash,
        )

    def set_block_receipts_root(self, receipts: Sequence[PaymentReceipt]) -> bytes:
        """Commit the binary BLAKE3 Merkle root of all receipts emitted in the current block."""
        root = compute_payment_merkle_root([r.receipt_hash for r in receipts]) if receipts else ZERO_ACC
        if self.last_block_receipts_root != root:
            self.last_block_receipts_root = root
            self._root = None
        return root

    # -- queries -------------------------------------------------------------

    def get_rule(self, rule_hash: bytes) -> Optional[PaymentRuleEntry]:
        return self.rules.get(rule_hash)

    def get_slot_rule(self, owner_pubkey: str, slot_name: str) -> Optional[PaymentRuleEntry]:
        rhash = self.slots.get((owner_pubkey, slot_name))
        return self.rules.get(rhash) if rhash is not None else None

    def get_arrival_rule(self, owner_pubkey: str) -> Optional[PaymentRuleEntry]:
        return self.get_slot_rule(owner_pubkey, "arrival")

    def get_holding(self, holding_id: bytes) -> Optional[PaymentHolding]:
        return self.holdings.get(holding_id)

    def has_due(self, ts: int) -> bool:
        return bool(self._due and self._due[0][0] <= int(ts))

    def due_holdings(
        self,
        ts: int,
        limit: int = MAX_SWEEP_STEPS_PER_BLOCK,
        parent_block_hash: str = "",
    ) -> List[PaymentHolding]:
        """Up to `limit` open holdings with 0 < wake_at_ts <= ts.

        Ordered oldest `wake_at_ts` first, breaking same-timestamp ties by
        `BLAKE3("tau.payment.wake.tiebreak.v1" || parent_block_hash || holding_id)`
        so grinding a lexicographically small `holding_id` at creation buys zero rank.
        """
        lim = max(0, int(limit))
        if lim <= 0:
            return []
        end = bisect.bisect_right(self._due, (int(ts), b"\xff" * 33))
        if end == 0:
            return []
        if not parent_block_hash:
            selected = self._due[: min(end, lim)]
            return [self.holdings[hid] for _, hid in selected]
        # Walk due buckets by ascending wake_at_ts; only hash-sort the boundary
        # bucket that spans `lim` (so 10,000 due holdings stays fast!).
        out: List[PaymentHolding] = []
        i = 0
        while i < end and len(out) < lim:
            bucket_ts = self._due[i][0]
            j = i + 1
            while j < end and self._due[j][0] == bucket_ts:
                j += 1
            bucket = self._due[i:j]
            bucket.sort(key=lambda item: compute_payment_wake_tiebreak(parent_block_hash, item[1]))
            need = lim - len(out)
            for _, hid in bucket[:need]:
                out.append(self.holdings[hid])
            i = j
        return out

    def owner_slot_count(self, owner_pubkey: str) -> int:
        return self._rules_per_owner.get(owner_pubkey, 0)

    def owner_holding_count(self, owner_pubkey: str) -> int:
        return self._holdings_per_owner.get(owner_pubkey, 0)

    # -- refcounting & rule mutations ---------------------------------------

    def _inc_pin(self, rhash: bytes) -> None:
        self._pin_counts[rhash] = self._pin_counts.get(rhash, 0) + 1

    def _dec_pin(self, rhash: bytes) -> None:
        left = self._pin_counts.get(rhash, 0) - 1
        if left > 0:
            self._pin_counts[rhash] = left
        else:
            self._pin_counts.pop(rhash, None)
            entry = self.rules.pop(rhash, None)
            if entry is not None:
                for sub_hash in entry.sub_rules:
                    self._dec_pin(sub_hash)

    def can_register(self, reg: PaymentRuleRegisterTx) -> Tuple[bool, str]:
        for sub_hash in reg.sub_rules:
            sub = self.rules.get(sub_hash)
            if sub is None:
                return False, f"sub_rule {sub_hash.hex()} is not registered"
            if sub.owner_pubkey != reg.owner_pubkey:
                return False, f"sub_rule {sub_hash.hex()} is not owned by sender"
        existing_in_slot = (reg.owner_pubkey, reg.rule_slot) in self.slots
        if not existing_in_slot and self.owner_slot_count(reg.owner_pubkey) >= MAX_PAYMENT_RULES_PER_ACCOUNT:
            return False, f"account already has {MAX_PAYMENT_RULES_PER_ACCOUNT} active payment rule slots"
        if reg.rule_hash not in self.rules and len(self.rules) >= MAX_PAYMENT_RULES_TOTAL:
            return False, "payment rule registry is full"
        return True, ""

    def register_rule(self, reg: PaymentRuleRegisterTx) -> PaymentRuleEntry:
        ok, err = self.can_register(reg)
        if not ok:
            raise PaymentRuleError(err)
        rhash = reg.rule_hash
        entry = self.rules.get(rhash)
        if entry is None:
            entry = PaymentRuleEntry(
                rule_hash=rhash,
                owner_pubkey=reg.owner_pubkey,
                rule_text=reg.rule_text,
                payees=reg.payees,
                sub_rules=reg.sub_rules,
            )
            self.rules[rhash] = entry
            for sub_hash in entry.sub_rules:
                self._inc_pin(sub_hash)
        slot_key = (reg.owner_pubkey, reg.rule_slot)
        old_hash = self.slots.get(slot_key)
        if old_hash != rhash:
            self._inc_pin(rhash)
            self.slots[slot_key] = rhash
            if old_hash is None:
                self._rules_per_owner[reg.owner_pubkey] = self._rules_per_owner.get(reg.owner_pubkey, 0) + 1
            else:
                self._dec_pin(old_hash)
        self._root = None
        return entry

    def revoke_slot(self, owner_pubkey: str, rule_slot: str) -> bool:
        slot_key = (owner_pubkey, rule_slot)
        old_hash = self.slots.pop(slot_key, None)
        if old_hash is None:
            return False
        left = self._rules_per_owner.get(owner_pubkey, 1) - 1
        if left > 0:
            self._rules_per_owner[owner_pubkey] = left
        else:
            self._rules_per_owner.pop(owner_pubkey, None)
        self._dec_pin(old_hash)
        self._root = None
        return True

    # -- holding mutations ---------------------------------------------------

    def can_open_holding(self, rule_owner: str) -> Tuple[bool, str]:
        if self.owner_holding_count(rule_owner) >= MAX_OPEN_HOLDINGS_PER_ACCOUNT:
            return False, f"owner already has {MAX_OPEN_HOLDINGS_PER_ACCOUNT} open holdings"
        if len(self.holdings) >= MAX_OPEN_HOLDINGS_TOTAL:
            return False, "payment holding book is full"
        return True, ""

    def open_holding(self, holding: PaymentHolding) -> None:
        if holding.holding_id in self.holdings:
            raise PaymentRuleError("duplicate holding_id")
        if holding.pinned_rule_hash not in self.rules:
            raise PaymentRuleError("pinned_rule_hash not found")
        if holding.wake_at_ts <= 0:
            raise PaymentRuleError("open holding must have wake_at_ts > 0")
        self.holdings[holding.holding_id] = holding
        bisect.insort(self._due, (holding.wake_at_ts, holding.holding_id))
        self._inc_pin(holding.pinned_rule_hash)
        self._holdings_per_owner[holding.rule_owner] = (
            self._holdings_per_owner.get(holding.rule_owner, 0) + 1
        )
        self._escrow += holding.balance + holding.fee_reserve
        self._root = None

    def update_holding(self, updated: PaymentHolding) -> None:
        old = self.holdings.get(updated.holding_id)
        if old is None:
            raise KeyError(updated.holding_id.hex())
        if updated.wake_at_ts <= 0:
            raise PaymentRuleError("open holding must have wake_at_ts > 0")
        if old.wake_at_ts != updated.wake_at_ts:
            idx = bisect.bisect_left(self._due, (old.wake_at_ts, old.holding_id))
            del self._due[idx]
            bisect.insort(self._due, (updated.wake_at_ts, updated.holding_id))
        self._escrow -= old.balance + old.fee_reserve
        self._escrow += updated.balance + updated.fee_reserve
        self.holdings[updated.holding_id] = updated
        self._root = None

    def close_holding(self, holding_id: bytes, outcome: int) -> PaymentHolding:
        old = self.holdings.pop(holding_id)
        idx = bisect.bisect_left(self._due, (old.wake_at_ts, old.holding_id))
        del self._due[idx]
        self._escrow -= old.balance + old.fee_reserve
        left = self._holdings_per_owner.get(old.rule_owner, 1) - 1
        if left > 0:
            self._holdings_per_owner[old.rule_owner] = left
        else:
            self._holdings_per_owner.pop(old.rule_owner, None)
        self.resolved_acc = compute_payment_resolved_acc(self.resolved_acc, holding_id, outcome)
        self.resolved_count += 1
        self._dec_pin(old.pinned_rule_hash)
        self._root = None
        return old

    # -- persistence snapshots ----------------------------------------------

    def snapshot_state(self) -> Dict[str, Any]:
        return {
            "rules": [
                {
                    "rule_hash": r.rule_hash.hex(),
                    "owner_pubkey": r.owner_pubkey,
                    "rule_text": r.rule_text,
                    "payees": list(r.payees),
                    "sub_rules": [sr.hex() for sr in r.sub_rules],
                }
                for _, r in sorted(self.rules.items())
            ],
            "slots": [
                {
                    "owner_pubkey": owner,
                    "rule_slot": slot,
                    "rule_hash": rhash.hex(),
                }
                for (owner, slot), rhash in sorted(self.slots.items())
            ],
            "holdings": [
                {
                    "holding_id": h.holding_id.hex(),
                    "origin_sender": h.origin_sender,
                    "rule_owner": h.rule_owner,
                    "pinned_rule_hash": h.pinned_rule_hash.hex(),
                    "balance": h.balance,
                    "fee_reserve": h.fee_reserve,
                    "r0": h.r0,
                    "r1": h.r1,
                    "r2": h.r2,
                    "r3": h.r3,
                    "wake_at_ts": h.wake_at_ts,
                    "created_at_ts": h.created_at_ts,
                    "step_count": h.step_count,
                }
                for _, h in sorted(self.holdings.items())
            ],
            "resolved_count": self.resolved_count,
            "resolved_acc": self.resolved_acc.hex(),
            "payee_commitments": [
                {
                    "payee_pubkey": pk,
                    "receipt_count": int(cnt),
                    "acc_hex": acc.hex(),
                }
                for pk, (cnt, acc) in sorted(self.payee_commitments.items())
            ],
            "last_block_receipts_root": self.last_block_receipts_root.hex(),
        }

    @classmethod
    def restore(cls, state: Dict[str, Any]) -> "PaymentBook":
        book = cls()
        if not state:
            return book
        # 1. Load all rule entries first
        for row in state.get("rules") or []:
            rhash = bytes.fromhex(row["rule_hash"])
            payees = tuple(row["payees"])
            sub_rules = tuple(bytes.fromhex(x) for x in row["sub_rules"])
            expected = compute_payment_rule_hash(
                row["owner_pubkey"], row["rule_text"], list(payees), list(sub_rules)
            )
            if expected != rhash:
                raise ValueError(f"stored payment rule hash mismatch: {rhash.hex()}")
            book.rules[rhash] = PaymentRuleEntry(
                rule_hash=rhash,
                owner_pubkey=row["owner_pubkey"],
                rule_text=row["rule_text"],
                payees=payees,
                sub_rules=sub_rules,
            )
        # Recompute sub_rule pin counts
        for entry in book.rules.values():
            for sr in entry.sub_rules:
                book._inc_pin(sr)
        # 2. Load active slots
        for row in state.get("slots") or []:
            rhash = bytes.fromhex(row["rule_hash"])
            if rhash not in book.rules:
                raise ValueError(f"stored payment slot references missing rule {rhash.hex()}")
            owner, slot = row["owner_pubkey"], row["rule_slot"]
            book.slots[(owner, slot)] = rhash
            book._inc_pin(rhash)
            book._rules_per_owner[owner] = book._rules_per_owner.get(owner, 0) + 1
        # 3. Load open holdings
        for row in state.get("holdings") or []:
            hid = bytes.fromhex(row["holding_id"])
            h = PaymentHolding(
                holding_id=hid,
                origin_sender=row["origin_sender"],
                rule_owner=row["rule_owner"],
                pinned_rule_hash=bytes.fromhex(row["pinned_rule_hash"]),
                balance=int(row["balance"]),
                fee_reserve=int(row["fee_reserve"]),
                r0=int(row["r0"]),
                r1=int(row["r1"]),
                r2=int(row["r2"]),
                r3=int(row["r3"]),
                wake_at_ts=int(row["wake_at_ts"]),
                created_at_ts=int(row["created_at_ts"]),
                step_count=int(row.get("step_count", 0)),
            )
            book.open_holding(h)
        book.resolved_count = int(state.get("resolved_count", 0))
        acc_hex = state.get("resolved_acc") or (ZERO_ACC.hex())
        book.resolved_acc = bytes.fromhex(acc_hex)
        if len(book.resolved_acc) != 32:
            raise ValueError("payment resolved_acc must be 32 bytes")
        for row in state.get("payee_commitments") or []:
            pk = str(row["payee_pubkey"])
            cnt = int(row["receipt_count"])
            pacc = bytes.fromhex(str(row["acc_hex"]))
            if len(pacc) != 32:
                raise ValueError(f"payment payee_commitment acc must be 32 bytes for {pk}")
            book.payee_commitments[pk] = (cnt, pacc)
        rroot_hex = state.get("last_block_receipts_root") or (ZERO_ACC.hex())
        book.last_block_receipts_root = bytes.fromhex(rroot_hex)
        if len(book.last_block_receipts_root) != 32:
            raise ValueError("payment last_block_receipts_root must be 32 bytes")
        book._root = None
        return book
