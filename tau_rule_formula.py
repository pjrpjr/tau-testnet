"""Fail-closed parser, provably sound output-cone projector, and semantic-equivalence
builder for Tau printed specifications (`interpreter_t.current_spec()`).

Design goals (Bounty 02 Revision v3):
1. Strict syntax recognition: any construct outside the verified step-level
   grammar (nested temporal operators, `[t-k]` shifts, unknown quantifiers or
   identifiers, unbalanced parens) yields `ParsedSpec(recognized=False, reason=...)`
   so callers fail closed by skipping projection and querying the unprojected
   spec (or reporting `unrecognized_spec_syntax` if the engine itself declines).
2. Provably sound syntactic projection gate (`audit_projection_soundness`):
   an output-disjoint component `D` outside the target output cone `O_target`
   may be dropped ONLY IF:
     (i)  `outs(D)` is non-empty, disjoint from `O_target`, and disjoint from
          every other component in `S` (zero input-only constraints and zero
          cross-conjunct clashes);
     (ii) `D` contains zero partial arithmetic operators (`/`, `%`); AND
     (iii) `D` is syntactically proven total (`forall I. exists O_D. D(I, O_D)`
           via explicit functional assignment `o_k = expr(I)`, disjunction
           containing one, guarded implication, complementary 2-arm piecewise
           function, or PWR branch group with a syntactically total fallback
           branch).
   FAIL-CLOSED RULE: if ANY candidate-to-drop component violates (i)-(iii) —
   including any input-only constraint (`i1 < 50`) or any non-total constraint
   on a shared input (`i1 < 50 && o27 = 9`) — projection is SKIPPED ENTIRELY
   (`projection_used=False`, `projection_skip_reason=...`) and the exact
   UNPROJECTED formula is queried directly.
3. Exact ordered-PWR semantics (`Effective(S)`): an ordered alternative list
   `[B_1, ..., B_m]` defines the step-level I/O relation
       Effective([B_1, ..., B_m]) =
           B_1
           || (!Dom(B_1) && B_2)
           || (!Dom(B_1) && !Dom(B_2) && B_3)
           || ...
   where `Dom(B_k) = ex v1:T1 ... ex vr:Tr ( B_k[o_j[t] -> v_j] )` is the
   exact input domain on which branch `B_k` is satisfiable — matching pinned
   `IDNI/tau-lang@6ea436e8` `interpreter::step` (`first_solvable_alternative`,
   `src/interpreter.tmpl.h:2250-2274,4796-4853`) pointwise on every step.
"""
from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

_STREAM_TYPED_RE = re.compile(
    r"\b([io])(\d+)\[([^\]]+)\](?:\s*:\s*(bv\[\d+\]|sbf|tau))?"
)
_ROUTER_STREAM_RE = re.compile(r"\b(?:i0|o0)\[|\b[u]\b")
_TEMPORAL_NON_T_RE = re.compile(r"\b[io]\d+\[([^\]]+)\]")
_LITERAL_RE = re.compile(r"\{\s*[^}]*\s*\}\s*(?::\s*(?:bv\[\d+\]|sbf|tau))?")
_ALLOWED_TOKEN_RE = re.compile(
    r"""
    \s+
    | \{\s*[^}]*\s*\}(?:\s*:\s*(?:bv\[\d+\]|sbf|tau)'?)?
    | \b(?:[io]\d+|u)\[t\](?:\s*:\s*(?:bv\[\d+\]|sbf|tau)'?)?
    | \b(?:bv\[\d+\]|sbf|tau)'?
    | \b(?:T|F)\b
    | (?:0x[0-9a-fA-F]+|\#x[0-9a-fA-F]+|\#b[01]+|\b\d+\b)
    | <-> | -> | && | \|\| | != | <= | >= | << | >> | !< | !> | !<= | !>=
    | [()?:=<>+\-*/%&|^~!',.]
    """,
    re.VERBOSE,
)
_BARE_IDENT_RE = re.compile(r"\b([A-Za-z_][A-Za-z0-9_]*)\b")
_ALLOWED_BARE_IDENTS = frozenset({"T", "F", "t", "bv", "sbf", "tau", "u"})


@dataclass(frozen=True)
class ParsedSpec:
    recognized: bool
    raw_spec: str
    reason: Optional[str] = None
    common_conjuncts: Tuple[str, ...] = ()
    # Each group is an ordered sequence of PWR alternative bodies [B_1, B_2, ...].
    branch_groups: Tuple[Tuple[str, ...], ...] = ()
    stream_types: Dict[str, str] = field(default_factory=dict)

    @property
    def pwr_branch_count(self) -> int:
        if not self.branch_groups:
            return 1 if self.recognized else 0
        total = 1
        for g in self.branch_groups:
            total *= max(1, len(g))
        return total


def strip_outer_parens(text: str) -> str:
    s = (text or "").strip()
    if s.endswith("."):
        s = s[:-1].strip()
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        depth = 0
        matched = True
        for idx, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx != len(s) - 1:
                    matched = False
                    break
        if matched and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def _has_balanced_parens(text: str) -> bool:
    depth = 0
    in_brace = False
    for ch in text:
        if ch == "{":
            in_brace = True
        elif ch == "}":
            if not in_brace:
                return False
            in_brace = False
        elif not in_brace:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth < 0:
                    return False
    return depth == 0 and not in_brace


def split_top_level(text: str, op: str) -> List[str]:
    """Split `text` by binary operator `op` (`&&` or `||`) at paren depth 0."""
    s = strip_outer_parens(text)
    if not s:
        return []
    parts: List[str] = []
    depth = 0
    in_brace = False
    start = 0
    i = 0
    n = len(s)
    oplen = len(op)
    while i < n:
        ch = s[i]
        if ch == "{":
            in_brace = True
            i += 1
            continue
        if ch == "}":
            in_brace = False
            i += 1
            continue
        if not in_brace:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            elif depth == 0 and s[i:i + oplen] == op:
                # Guard against matching `|` inside `||` or `&` inside `&&`
                parts.append(s[start:i].strip())
                i += oplen
                start = i
                continue
        i += 1
    parts.append(s[start:].strip())
    return [p for p in parts if p]


def extract_always_body(expr: str) -> Optional[str]:
    """If `expr` is `always ( <body> )` (or `always <body>`), return `<body>`."""
    s = strip_outer_parens(expr)
    m = re.match(r"^always\b\s*(.*)$", s, flags=re.DOTALL)
    if not m:
        return None
    body = m.group(1).strip()
    if body.endswith("."):
        body = body[:-1].strip()
    if not body or not _has_balanced_parens(body):
        return None
    return strip_outer_parens(body)


def extract_unit_body(rule_text: str) -> Optional[str]:
    """Extract step-level body from a rule unit `always ( <body> ).`."""
    if not rule_text or not isinstance(rule_text, str):
        return None
    s = rule_text.strip()
    if s.endswith("."):
        s = s[:-1].strip()
    body = extract_always_body(s)
    if body is not None:
        return body
    return None


def _validate_step_body(body: str) -> Optional[str]:
    """Return None if `body` conforms to the recognized step-level grammar,
    else a short machine-readable reason string."""
    if not body or not body.strip():
        return "empty_step_body"
    if not _has_balanced_parens(body):
        return "unbalanced_parens"
    # Reject any temporal operator nested inside a step body.
    if re.search(r"\b(?:always|sometimes|next|until|release|weak|globally|finally)\b", body):
        return "unsupported_nested_temporal"
    # Reject quantifiers or unknown keywords inside printed step bodies.
    if re.search(r"\b(?:ex|all|exists|forall)\b", body):
        return "unsupported_quantifier_in_spec"
    # Reject any stream index other than `[t]`.
    for m in _TEMPORAL_NON_T_RE.finditer(body):
        if m.group(1).strip() != "t":
            return f"temporal_reference_in_spec:{m.group(1).strip()}"
    # Strip brace literals and validate every remaining token.
    pos = 0
    n = len(body)
    while pos < n:
        m = _ALLOWED_TOKEN_RE.match(body, pos)
        if m:
            pos = m.end()
            continue
        # Allow bare router variable `u` only if surrounded by word boundaries
        if body[pos] == "u" and (pos == 0 or not body[pos - 1].isalnum()) and (
            pos + 1 == n or not body[pos + 1].isalnum()
        ):
            pos += 1
            continue
        snippet = body[pos:pos + 24].strip()
        return f"unrecognized_syntax:{snippet}"
    return None


def extract_stream_types(text: str) -> Dict[str, str]:
    """Map stream names like `'o26'`, `'i1'` to their declared Tau type (`bv[N]`, `sbf`, `tau`)."""
    types: Dict[str, str] = {}
    for io, idx, time_idx, typ in _STREAM_TYPED_RE.findall(text or ""):
        if time_idx.strip() != "t":
            continue
        name = f"{io}{idx}"
        if typ:
            types[name] = typ
    return types


def extract_streams(text: str) -> Tuple[Set[str], Set[str]]:
    """Return `(input_streams, output_streams)` mentioned in `text`."""
    ins: Set[str] = set()
    outs: Set[str] = set()
    for io, idx, _time_idx, _typ in _STREAM_TYPED_RE.findall(text or ""):
        if io == "i":
            ins.add(f"i{idx}")
        else:
            outs.add(f"o{idx}")
    return ins, outs


def is_router_conjunct(conjunct: str) -> bool:
    """True when `conjunct` belongs to the genesis `i0 -> u / o0` revision router."""
    if not conjunct:
        return False
    ins, outs = extract_streams(conjunct)
    if "i0" in ins or "o0" in outs:
        return True
    # Bare `u` variable outside literals
    stripped = _LITERAL_RE.sub("", conjunct)
    if re.search(r"\bu\b", stripped):
        return True
    return False


def parse_printed_spec(spec_text: str) -> ParsedSpec:
    """Parse `interpreter_t.current_spec()` into common conjuncts + ordered PWR branch groups.

    Strictly fail-closed: any unrecognized shape returns `ParsedSpec(recognized=False, ...)`.
    """
    raw = (spec_text or "").strip()
    if not raw:
        return ParsedSpec(recognized=False, raw_spec=raw, reason="empty_spec")
    body = raw[:-1].strip() if raw.endswith(".") else raw
    if not _has_balanced_parens(body):
        return ParsedSpec(recognized=False, raw_spec=raw, reason="unbalanced_parens")

    top_factors = split_top_level(body, "&&")
    if not top_factors:
        return ParsedSpec(recognized=False, raw_spec=raw, reason="empty_spec")

    common_conjuncts: List[str] = []
    branch_groups: List[Tuple[str, ...]] = []
    all_types: Dict[str, str] = {}

    for factor in top_factors:
        # Case 1: `always ( ... )`
        always_body = extract_always_body(factor)
        if always_body is not None:
            # Make sure this isn't actually `(always A) || (always B)` misparsed
            # because `extract_always_body` only strips outer parens and matches `^always`.
            # Check top-level `||` outside `always(...)` first!
            disj_check = split_top_level(factor, "||")
            if len(disj_check) > 1:
                always_body = None
        if always_body is not None:
            err = _validate_step_body(always_body)
            if err is not None:
                return ParsedSpec(recognized=False, raw_spec=raw, reason=err)
            all_types.update(extract_stream_types(always_body))
            for conj in split_top_level(always_body, "&&"):
                common_conjuncts.append(strip_outer_parens(conj))
            continue

        # Case 2: Ordered PWR disjunction `(always (B_1) || always (B_2) || ...)`
        # (including associative parenthesized nesting like `(always B_1 || always B_2) || always B_3`).
        disj_parts = _flatten_top_level_or(factor)
        if len(disj_parts) >= 2:
            branches: List[str] = []
            for part in disj_parts:
                b_body = extract_always_body(part)
                if b_body is None:
                    return ParsedSpec(
                        recognized=False,
                        raw_spec=raw,
                        reason="non_always_disjunct_at_top_level",
                    )
                err = _validate_step_body(b_body)
                if err is not None:
                    return ParsedSpec(recognized=False, raw_spec=raw, reason=err)
                all_types.update(extract_stream_types(b_body))
                branches.append(strip_outer_parens(b_body))
            branch_groups.append(tuple(branches))
            continue

        # Unrecognized top-level factor (neither `always (...)` nor `always ... || always ...`)
        return ParsedSpec(
            recognized=False,
            raw_spec=raw,
            reason=f"unrecognized_top_level_factor:{factor[:40]}",
        )

    return ParsedSpec(
        recognized=True,
        raw_spec=raw,
        reason=None,
        common_conjuncts=tuple(common_conjuncts),
        branch_groups=tuple(branch_groups),
        stream_types=all_types,
    )


_SINGLE_OUTPUT_STREAM_RE = re.compile(
    r"^\s*(o\d+)\[t\](?:\s*:\s*(?:bv\[\d+\]|sbf|tau))?\s*$"
)
_REL_OPS_ORDERED = ("!=", "!<=", "!>=", "!<", "!>", "<=", ">=", "=", "<", ">")
_COMPLEMENT_REL_OP = {
    "=": "!=",
    "!=": "=",
    "<": "!<",
    "!<": "<",
    ">": "!>",
    "!>": ">",
    "<=": "!<=",
    "!<=": "<=",
    ">=": "!>=",
    "!>=": ">=",
}
_ALT_COMPLEMENT_REL_OP = {
    "<": ">=",
    ">=": "<",
    ">": "<=",
    "<=": ">",
}
_FLIP_REL_OP = {
    "=": "=",
    "!=": "!=",
    "<": ">",
    ">": "<",
    "<=": ">=",
    ">=": "<=",
    "!<": "!>",
    "!>": "!<",
    "!<=": "!>=",
    "!>=": "!<=",
}


def _flatten_top_level_or(expr: str) -> List[str]:
    """Recursively flatten associative top-level `||` disjunctions of `always (...)`."""
    s = strip_outer_parens(expr)
    parts = split_top_level(s, "||")
    if len(parts) <= 1:
        return parts
    out: List[str] = []
    for p in parts:
        sub = _flatten_top_level_or(p)
        out.extend(sub)
    return out


def _strip_brace_literals(text: str) -> str:
    return _LITERAL_RE.sub("", text or "")


def _has_partial_operator(text: str) -> bool:
    stripped = _strip_brace_literals(text)
    return "/" in stripped or "%" in stripped


def _split_top_level_binary(text: str, op: str) -> Optional[Tuple[str, str]]:
    """Split `text` into exactly two sides on a single top-level binary `op`.

    Guards against matching substrings of longer operators (e.g., `=` inside `!=`, `<=`, `>=`).
    Returns `(lhs, rhs)` or `None` if `op` does not occur exactly once at depth 0.
    """
    s = strip_outer_parens(text)
    if not s:
        return None
    depth = 0
    in_brace = False
    matches: List[int] = []
    i = 0
    n = len(s)
    oplen = len(op)
    while i < n:
        ch = s[i]
        if ch == "{":
            in_brace = True
            i += 1
            continue
        if ch == "}":
            in_brace = False
            i += 1
            continue
        if not in_brace:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            elif depth == 0 and s[i : i + oplen] == op:
                prev_ch = s[i - 1] if i > 0 else ""
                next_ch = s[i + oplen] if (i + oplen) < n else ""
                # Guard operator boundaries cleanly.
                if op == "=" and prev_ch in ("!", "<", ">", "="):
                    i += 1
                    continue
                if op == "=" and next_ch == "=":
                    i += 1
                    continue
                if op in ("<", ">") and (prev_ch in ("!", "<", ">") or next_ch in ("=", "<", ">", "-")):
                    i += 1
                    continue
                if op in ("<=", ">=") and prev_ch == "!":
                    i += 1
                    continue
                if op in ("!<", "!>") and next_ch == "=":
                    i += 1
                    continue
                if op == "->" and prev_ch == "<":
                    i += 1
                    continue
                matches.append(i)
                i += oplen
                continue
        i += 1
    if len(matches) != 1:
        return None
    pos = matches[0]
    lhs = s[:pos].strip()
    rhs = s[pos + oplen :].strip()
    if not lhs or not rhs:
        return None
    return lhs, rhs


def _extract_pure_output_assignment(atom: str, allowed_outputs: Set[str]) -> Optional[str]:
    """If `atom` is an unconditional explicit functional assignment
    `oK[t](:T)? = expr(inputs)` (or `expr(inputs) = oK[t](:T)?`) with:
      - `oK in allowed_outputs`,
      - ZERO output streams anywhere in `expr(inputs)`,
      - ZERO partial operators (`/`, `%`) or bare router variable `u`,
    return `'oK'`, else `None`.
    """
    s = strip_outer_parens(atom)
    if not s or _has_partial_operator(s):
        return None
    # Must not contain top-level logical connectives.
    if (
        len(split_top_level(s, "&&")) > 1
        or len(split_top_level(s, "||")) > 1
        or _split_top_level_binary(s, "->") is not None
        or _split_top_level_binary(s, "<->") is not None
    ):
        return None
    pair = _split_top_level_binary(s, "=")
    if pair is None:
        return None
    lhs, rhs = pair
    for target_side, expr_side in ((lhs, rhs), (rhs, lhs)):
        m = _SINGLE_OUTPUT_STREAM_RE.match(strip_outer_parens(target_side))
        if m is None:
            continue
        out_name = m.group(1)
        if out_name not in allowed_outputs:
            continue
        _, expr_outs = extract_streams(expr_side)
        if expr_outs:
            continue
        if re.search(r"\bu\b", _strip_brace_literals(expr_side)):
            continue
        return out_name
    return None


def _norm_term(expr: str) -> str:
    return re.sub(r"\s+", " ", strip_outer_parens(expr)).strip()


def _parse_input_rel_atom(guard: str) -> Optional[Tuple[str, str, str]]:
    """Parse an input-only relational atom `lhs OP rhs` at paren depth 0."""
    s = strip_outer_parens(guard)
    _, outs = extract_streams(s)
    if outs:
        return None
    for op in _REL_OPS_ORDERED:
        pair = _split_top_level_binary(s, op)
        if pair is not None:
            return _norm_term(pair[0]), op, _norm_term(pair[1])
    return None


def _are_complementary_input_guards(g1: str, g2: str) -> bool:
    """True iff `g1` and `g2` are input-only predicates that are exact syntactic
    Boolean complements (`g1 || g2` is a first-order tautology)."""
    s1 = strip_outer_parens(g1)
    s2 = strip_outer_parens(g2)
    _, o1 = extract_streams(s1)
    _, o2 = extract_streams(s2)
    if o1 or o2:
        return False
    # Direct negation `!X` vs `X`
    if s1.startswith("!") and _norm_term(s1[1:]) == _norm_term(s2):
        return True
    if s2.startswith("!") and _norm_term(s2[1:]) == _norm_term(s1):
        return True
    # Relational operator complement pairs (`a = b` vs `a != b`, `a < b` vs `a !< b`, etc.)
    p1 = _parse_input_rel_atom(s1)
    p2 = _parse_input_rel_atom(s2)
    if p1 is None or p2 is None:
        return False
    l1, op1, r1 = p1
    l2, op2, r2 = p2
    if l1 == l2 and r1 == r2:
        return _COMPLEMENT_REL_OP.get(op1) == op2 or _ALT_COMPLEMENT_REL_OP.get(op1) == op2
    if l1 == r2 and r1 == l2:
        flipped = _FLIP_REL_OP.get(op2)
        return _COMPLEMENT_REL_OP.get(op1) == flipped or _ALT_COMPLEMENT_REL_OP.get(op1) == flipped
    return False


def _is_syntactically_total_formula(body: str, comp_outputs: Set[str]) -> bool:
    """Provably sound syntactic totality check: returns True ONLY IF
    `forall inputs. exists comp_outputs. body(inputs, comp_outputs)` is a
    first-order tautology (zero solver calls, zero false positives!)."""
    s = strip_outer_parens(body)
    if not s or not comp_outputs or _has_partial_operator(s):
        return False

    # Rule 1: Pure unconditional explicit functional assignment `oK = expr(I)`.
    if _extract_pure_output_assignment(s, comp_outputs) is not None:
        return True

    # Rule 2: Input-guarded implication `G(I) -> Conseq` where Conseq is total.
    imp = _split_top_level_binary(s, "->")
    if imp is not None:
        antec, conseq = imp
        if not extract_streams(antec)[1] and _is_syntactically_total_formula(conseq, comp_outputs):
            return True

    # Rule 3: Top-level disjunction `d_1 || d_2 || ...`
    disjs = split_top_level(s, "||")
    if len(disjs) >= 2:
        # Rule 3a: At least one disjunct is a pure explicit assignment `oK = expr(I)`.
        # Witness: assign `oK := expr(I)` and arbitrary values to remaining outputs.
        # Covers `(o28 = 1 || o28 = 2)`, `(o29 = 1 || o30 = 1)`, and `(o26 = 7 || !(i1 > 5))`.
        for d in disjs:
            if _extract_pure_output_assignment(d, comp_outputs) is not None:
                return True
        # Rule 3b: Complementary 2-arm piecewise total function
        # `(oK = e1(I) && P(I)) || (oK = e2(I) && ~P(I))` (covers builtins o2, o3, o4).
        if len(disjs) == 2:
            arm_guards: List[str] = []
            ok_arms = True
            for d in disjs:
                sub_conjs = split_top_level(d, "&&")
                assigned: Set[str] = set()
                guards: List[str] = []
                for sc in sub_conjs:
                    out_assigned = _extract_pure_output_assignment(sc, comp_outputs)
                    if out_assigned is not None:
                        if out_assigned in assigned:
                            ok_arms = False
                            break
                        assigned.add(out_assigned)
                    elif not extract_streams(sc)[1]:
                        guards.append(sc)
                    else:
                        ok_arms = False
                        break
                if not ok_arms or not assigned or len(guards) != 1:
                    ok_arms = False
                    break
                arm_guards.append(guards[0])
            if ok_arms and len(arm_guards) == 2 and _are_complementary_input_guards(arm_guards[0], arm_guards[1]):
                return True
        return False

    # Rule 4: Conjunction of output-disjoint total sub-conjuncts (e.g. inside a PWR branch).
    conjs = split_top_level(s, "&&")
    if len(conjs) >= 2:
        seen_outs: Set[str] = set()
        for c in conjs:
            _, c_outs = extract_streams(c)
            if not c_outs or (c_outs & seen_outs):
                return False
            if not _is_syntactically_total_formula(c, c_outs):
                return False
            seen_outs |= c_outs
        return True

    return False


def audit_projection_soundness(
    conjuncts: Sequence[str],
    branch_groups: Sequence[Tuple[str, ...]],
    target_outputs: Set[str],
    *,
    include_router: bool = False,
) -> Tuple[bool, Optional[str], List[str], List[Tuple[str, ...]]]:
    """Compute output-cone projection AND verify syntactic soundness of EVERY
    dropped component.

    Returns `(safe_to_project, skip_reason, kept_conjuncts, kept_groups)`.
    If `safe_to_project` is False, callers MUST skip projection and query the
    exact unprojected formula instead.
    """
    non_router = [
        c for c in conjuncts if (include_router or not is_router_conjunct(c))
    ]
    if not target_outputs:
        return False, "empty_target_outputs", non_router, list(branch_groups)

    conj_outs = [extract_streams(c)[1] for c in non_router]
    group_outs: List[Set[str]] = []
    for g in branch_groups:
        g_o: Set[str] = set()
        for b in g:
            g_o |= extract_streams(b)[1]
        group_outs.append(g_o)

    # Fixed-point output-connected component closure starting from `target_outputs`.
    cone: Set[str] = set(target_outputs)
    changed = True
    while changed:
        changed = False
        for outs in conj_outs:
            if outs & cone and not outs.issubset(cone):
                cone |= outs
                changed = True
        for outs in group_outs:
            if outs & cone and not outs.issubset(cone):
                cone |= outs
                changed = True

    kept_conj: List[str] = []
    dropped_conj: List[Tuple[str, Set[str]]] = []
    for c, outs in zip(non_router, conj_outs):
        if outs & cone:
            kept_conj.append(c)
        else:
            dropped_conj.append((c, outs))

    kept_groups: List[Tuple[str, ...]] = []
    dropped_groups: List[Tuple[Tuple[str, ...], Set[str]]] = []
    for g, outs in zip(branch_groups, group_outs):
        if outs & cone:
            kept_groups.append(g)
        else:
            dropped_groups.append((g, outs))

    # Audit EVERY dropped conjunct and EVERY dropped branch group:
    # (i) non-empty outs (no input-only constraint),
    # (ii) pairwise disjoint outs across all dropped components (no cross-conjunct clash),
    # (iii) syntactically proven total (`forall I. exists O_D. D(I, O_D)`).
    dropped_seen_outs: Set[str] = set()

    for c, outs in dropped_conj:
        if not outs:
            return False, "input_only_conjunct", non_router, list(branch_groups)
        overlap = outs & dropped_seen_outs
        if overlap:
            return (
                False,
                f"shared_output_across_dropped_conjuncts:{','.join(sorted(overlap))}",
                non_router,
                list(branch_groups),
            )
        if _has_partial_operator(c):
            return (
                False,
                f"partial_operator_in_dropped_conjunct:{','.join(sorted(outs))}",
                non_router,
                list(branch_groups),
            )
        if not _is_syntactically_total_formula(c, outs):
            return (
                False,
                f"non_total_dropped_conjunct:{','.join(sorted(outs))}",
                non_router,
                list(branch_groups),
            )
        dropped_seen_outs |= outs

    for g, outs in dropped_groups:
        if not outs:
            return False, "input_only_branch_group", non_router, list(branch_groups)
        overlap = outs & dropped_seen_outs
        if overlap:
            return (
                False,
                f"shared_output_across_dropped_groups:{','.join(sorted(overlap))}",
                non_router,
                list(branch_groups),
            )
        # For a PWR group `[B_1, ..., B_m]`, `Dom(Effective) = Dom(B_1) U ... U Dom(B_m)`.
        # If the final fallback branch `B_m` is syntactically total on `outs` (or any
        # branch `B_k` is total on `outs`), then `Dom(Effective) = T` is a tautology!
        if not g or not any(_is_syntactically_total_formula(b, outs) for b in g):
            return (
                False,
                f"non_total_dropped_branch_group:{','.join(sorted(outs))}",
                non_router,
                list(branch_groups),
            )
        dropped_seen_outs |= outs

    return True, None, kept_conj, kept_groups


def _project_conjuncts_to_outputs(
    conjuncts: Sequence[str],
    branch_groups: Sequence[Tuple[str, ...]],
    target_outputs: Set[str],
    *,
    include_router: bool = False,
) -> Tuple[List[str], List[Tuple[str, ...]]]:
    """Raw output-cone projection (used internally ONLY after
    `audit_projection_soundness` approves, or in explicit diagnostic comparisons)."""
    non_router = [
        c for c in conjuncts if (include_router or not is_router_conjunct(c))
    ]
    if not target_outputs:
        return non_router, list(branch_groups)

    conj_outs = [extract_streams(c)[1] for c in non_router]
    group_outs = []
    for g in branch_groups:
        g_o: Set[str] = set()
        for b in g:
            g_o |= extract_streams(b)[1]
        group_outs.append(g_o)

    cone: Set[str] = set(target_outputs)
    changed = True
    while changed:
        changed = False
        for outs in conj_outs:
            if outs & cone and not outs.issubset(cone):
                cone |= outs
                changed = True
        for outs in group_outs:
            if outs & cone and not outs.issubset(cone):
                cone |= outs
                changed = True

    kept_conj = [c for c, outs in zip(non_router, conj_outs) if (outs & cone)]
    kept_groups = [g for g, outs in zip(branch_groups, group_outs) if (outs & cone)]
    return kept_conj, kept_groups


def _bind_outputs_existentially(
    branch_body: str,
    stream_types: Dict[str, str],
) -> Tuple[Optional[str], Optional[str]]:
    """Build `Dom(B)(I) := ex _oK:T ... ( B[oK[t](:T)? -> _oK] )`.

    Returns `(formula, error_reason)`.
    """
    _, outs = extract_streams(branch_body)
    if not outs:
        # Pure input predicate: satisfiable iff the predicate itself holds.
        return f"( {branch_body} )", None

    sorted_outs = sorted(outs, key=lambda name: int(name[1:]))
    local_types = dict(stream_types)
    local_types.update(extract_stream_types(branch_body))

    binders: List[str] = []
    renamed = branch_body
    for binder_idx, out_name in enumerate(sorted_outs, start=1):
        typ = local_types.get(out_name)
        if not typ:
            return None, f"untyped_output_in_branch:{out_name}"
        var = f"v{binder_idx}"
        binders.append(f"ex {var}:{typ}")
        # Replace both typed (`o26[t]:bv[24]`) and bare (`o26[t]`) occurrences
        # with the bound variable `q_o26`.
        pattern = re.compile(
            rf"\b{re.escape(out_name)}\[t\](?:\s*:\s*(?:bv\[\d+\]|sbf|tau))?"
        )
        renamed = pattern.sub(var, renamed)

    prefix = " ".join(binders)
    return f"( {prefix} ( {renamed} ) )", None


def _build_effective_from_parts(
    kept_conj: Sequence[str],
    kept_groups: Sequence[Tuple[str, ...]],
    stream_types: Dict[str, str],
) -> Tuple[Optional[str], Optional[str]]:
    # Fold any common conjunct that shares an output stream with a branch group
    # directly into that branch group so `Dom(B_k)` accounts for it.
    group_formulas: List[str] = []
    folded_conj_indices: Set[int] = set()
    conj_outs = [extract_streams(c)[1] for c in kept_conj]

    for group in kept_groups:
        g_outs: Set[str] = set()
        for b in group:
            g_outs |= extract_streams(b)[1]
        shared_conjs: List[str] = []
        for idx, (c, c_o) in enumerate(zip(kept_conj, conj_outs)):
            if c_o & g_outs:
                shared_conjs.append(c)
                folded_conj_indices.add(idx)

        enriched_branches = []
        for b in group:
            if shared_conjs:
                enriched_branches.append(
                    " && ".join([f"( {c} )" for c in shared_conjs] + [f"( {b} )"])
                )
            else:
                enriched_branches.append(b)

        if len(enriched_branches) == 1:
            group_formulas.append(f"( {enriched_branches[0]} )")
            continue

        # Effective([B_1, ..., B_m]) =
        #   B_1 || (!Dom(B_1) && B_2) || (!Dom(B_1) && !Dom(B_2) && B_3) || ...
        disj_terms: List[str] = [f"( {enriched_branches[0]} )"]
        neg_doms: List[str] = []
        for idx in range(1, len(enriched_branches)):
            dom_prev, err = _bind_outputs_existentially(
                enriched_branches[idx - 1], stream_types
            )
            if err is not None or dom_prev is None:
                return None, err or "dom_elimination_failed"
            neg_doms.append(f"!{dom_prev}")
            guard = " && ".join(neg_doms)
            disj_terms.append(f"( {guard} && ( {enriched_branches[idx]} ) )")
        group_formulas.append("( " + " || ".join(disj_terms) + " )")

    remaining_conjs = [
        f"( {c} )" for idx, c in enumerate(kept_conj) if idx not in folded_conj_indices
    ]
    all_parts = remaining_conjs + group_formulas
    if not all_parts:
        # No constraint on `target_outputs` at all -> step relation is `T` (unconstrained).
        return "T", None
    return " && ".join(all_parts), None


def build_effective_step_formula(
    parsed: ParsedSpec,
    target_outputs: Optional[Set[str]] = None,
    *,
    projected: bool = True,
    include_router: bool = False,
    unsafe_force_naive_projection: bool = False,
) -> Tuple[Optional[str], Optional[str]]:
    """Collapse a parsed spec into ONE exact step-level I/O relation `Effective(S)`.

    - If `projected=True` and `target_outputs` is non-empty: runs
      `audit_projection_soundness`; ONLY drops output-disjoint components when
      every dropped component is syntactically proven total. Otherwise fails
      closed to the exact unprojected relation.
    - If `projected=False`: keeps ALL non-router conjuncts and ALL branch groups
      (or even router if `include_router=True`).
    """
    eff, err, _used, _skip = build_effective_step_formula_audited(
        parsed,
        target_outputs=target_outputs,
        projected=projected,
        include_router=include_router,
        unsafe_force_naive_projection=unsafe_force_naive_projection,
    )
    return eff, err


def build_effective_step_formula_audited(
    parsed: ParsedSpec,
    target_outputs: Optional[Set[str]] = None,
    *,
    projected: bool = True,
    include_router: bool = False,
    unsafe_force_naive_projection: bool = False,
) -> Tuple[Optional[str], Optional[str], bool, Optional[str]]:
    """Return `(effective_formula, error, projection_used, projection_skip_reason)`."""
    if not parsed.recognized:
        return None, parsed.reason or "unrecognized_spec", False, parsed.reason or "unrecognized_spec"

    projection_used = False
    projection_skip_reason: Optional[str] = None

    if projected and target_outputs:
        if unsafe_force_naive_projection:
            kept_conj, kept_groups = _project_conjuncts_to_outputs(
                parsed.common_conjuncts,
                parsed.branch_groups,
                set(target_outputs),
                include_router=include_router,
            )
            projection_used = True
        else:
            safe, skip_reason, kept_conj, kept_groups = audit_projection_soundness(
                parsed.common_conjuncts,
                parsed.branch_groups,
                set(target_outputs),
                include_router=include_router,
            )
            if safe:
                projection_used = True
            else:
                projection_used = False
                projection_skip_reason = skip_reason
    else:
        kept_conj = [
            c for c in parsed.common_conjuncts
            if (include_router or not is_router_conjunct(c))
        ]
        kept_groups = list(parsed.branch_groups)
        projection_used = False
        projection_skip_reason = None if not projected else "empty_target_outputs"

    eff, err = _build_effective_from_parts(kept_conj, kept_groups, parsed.stream_types)
    return eff, err, projection_used, projection_skip_reason


def build_holds_formula(
    spec_text: str,
    unit_text: str,
    *,
    projected: bool = True,
    include_router: bool = False,
    unsafe_force_naive_projection: bool = False,
) -> Dict[str, object]:
    """Build the `tau.valid(...)` formula for `holds(S, U)`.

    Fail-closed rules:
    1. If `spec_text` is NOT recognized by the strict parser: skips projection
       and queries the raw unprojected body if available, else returns `ok=False`.
    2. If `projected=True` and ANY dropped component fails `audit_projection_soundness`
       (e.g. input-only constraint or non-total conjunct on a shared input): skips
       projection (`projection_used=False`, `projection_skip_reason=...`) and serves
       the exact UNPROJECTED formula directly!
    """
    unit_body = extract_unit_body(unit_text)
    if unit_body is None:
        return {
            "ok": False,
            "formula": None,
            "projection_used": False,
            "projection_skip_reason": "unrecognized_unit_syntax",
            "projection_fallback_reason": "unrecognized_unit_syntax",
            "parsed": None,
        }

    parsed = parse_printed_spec(spec_text)
    if not parsed.recognized:
        raw_body = extract_always_body(spec_text)
        if raw_body is not None and _has_balanced_parens(raw_body):
            return {
                "ok": True,
                "formula": f"always ( ( {raw_body} ) -> ( {unit_body} ) ).",
                "projection_used": False,
                "projection_skip_reason": parsed.reason or "unrecognized_syntax",
                "projection_fallback_reason": parsed.reason or "unrecognized_syntax",
                "parsed": parsed,
            }
        return {
            "ok": False,
            "formula": None,
            "projection_used": False,
            "projection_skip_reason": parsed.reason or "unrecognized_syntax",
            "projection_fallback_reason": parsed.reason or "unrecognized_syntax",
            "parsed": parsed,
        }

    _, target_outs = extract_streams(unit_body)
    eff, err, proj_used, skip_reason = build_effective_step_formula_audited(
        parsed,
        target_outputs=target_outs if projected else None,
        projected=projected,
        include_router=include_router,
        unsafe_force_naive_projection=unsafe_force_naive_projection,
    )
    if err is not None or eff is None:
        return {
            "ok": False,
            "formula": None,
            "projection_used": False,
            "projection_skip_reason": err or "effective_build_failed",
            "projection_fallback_reason": err or "effective_build_failed",
            "parsed": parsed,
        }

    if eff == "T":
        formula = f"always ( {unit_body} )."
    else:
        formula = f"always ( ( {eff} ) -> ( {unit_body} ) )."

    return {
        "ok": True,
        "formula": formula,
        "projection_used": proj_used,
        "projection_skip_reason": skip_reason,
        "projection_fallback_reason": skip_reason,
        "parsed": parsed,
    }


def build_primary_branch_holds_formula(
    spec_text: str,
    unit_text: str,
    *,
    projected: bool = True,
) -> Dict[str, object]:
    """Check whether `U` holds on the primary (first) PWR branch `B_1`."""
    unit_body = extract_unit_body(unit_text)
    parsed = parse_printed_spec(spec_text)
    if unit_body is None or not parsed.recognized or not parsed.branch_groups:
        return {"ok": False, "formula": None}
    primary_groups = tuple((g[0],) for g in parsed.branch_groups)
    primary_parsed = ParsedSpec(
        recognized=True,
        raw_spec=parsed.raw_spec,
        common_conjuncts=parsed.common_conjuncts,
        branch_groups=primary_groups,
        stream_types=parsed.stream_types,
    )
    _, target_outs = extract_streams(unit_body)
    eff, err = build_effective_step_formula(
        primary_parsed,
        target_outputs=target_outs if projected else None,
        projected=projected,
    )
    if err is not None or eff is None:
        return {"ok": False, "formula": None}
    formula = f"always ( {unit_body} )." if eff == "T" else f"always ( ( {eff} ) -> ( {unit_body} ) )."
    return {"ok": True, "formula": formula}


def build_equiv_formula(
    spec_a: str,
    spec_b: str,
    target_outputs: Optional[Set[str]] = None,
    *,
    projected: bool = True,
    include_router: bool = False,
) -> Dict[str, object]:
    """Build exact semantic equivalence `always ( Effective(S_a) <-> Effective(S_b) ).`.

    Projection is used ONLY IF BOTH `S_a` and `S_b` pass `audit_projection_soundness`
    AND their dropped output-disjoint components are syntactically identical!
    Otherwise fails closed to exact unprojected semantic equivalence.
    """
    pa = parse_printed_spec(spec_a)
    pb = parse_printed_spec(spec_b)
    if not pa.recognized or not pb.recognized:
        reason = (
            pa.reason if not pa.recognized else pb.reason
        ) or "unrecognized_syntax"
        ra = extract_always_body(spec_a)
        rb = extract_always_body(spec_b)
        if ra is not None and rb is not None:
            return {
                "ok": True,
                "formula": f"always ( ( {ra} ) <-> ( {rb} ) ).",
                "projection_used": False,
                "projection_skip_reason": reason,
                "projection_fallback_reason": reason,
            }
        return {
            "ok": False,
            "formula": None,
            "projection_used": False,
            "projection_skip_reason": reason,
            "projection_fallback_reason": reason,
        }

    cone = set(target_outputs or ())
    use_proj = bool(projected and cone)
    skip_reason: Optional[str] = None
    if use_proj:
        safe_a, reason_a, kept_ca, kept_ga = audit_projection_soundness(
            pa.common_conjuncts, pa.branch_groups, cone, include_router=include_router
        )
        safe_b, reason_b, kept_cb, kept_gb = audit_projection_soundness(
            pb.common_conjuncts, pb.branch_groups, cone, include_router=include_router
        )
        if not safe_a or not safe_b:
            use_proj = False
            skip_reason = reason_a if not safe_a else reason_b
        else:
            # Verify dropped components are identical between S_a and S_b!
            kept_ca_set = set(kept_ca)
            kept_cb_set = set(kept_cb)
            kept_ga_set = set(kept_ga)
            kept_gb_set = set(kept_gb)
            dropped_ca = sorted(
                c for c in pa.common_conjuncts
                if (include_router or not is_router_conjunct(c)) and c not in kept_ca_set
            )
            dropped_cb = sorted(
                c for c in pb.common_conjuncts
                if (include_router or not is_router_conjunct(c)) and c not in kept_cb_set
            )
            dropped_ga = sorted(g for g in pa.branch_groups if g not in kept_ga_set)
            dropped_gb = sorted(g for g in pb.branch_groups if g not in kept_gb_set)
            if dropped_ca != dropped_cb or dropped_ga != dropped_gb:
                use_proj = False
                skip_reason = "dropped_components_differ_between_specs"

    if use_proj:
        eff_a, err_a = _build_effective_from_parts(kept_ca, kept_ga, pa.stream_types)
        eff_b, err_b = _build_effective_from_parts(kept_cb, kept_gb, pb.stream_types)
    else:
        eff_a, err_a, _, _ = build_effective_step_formula_audited(
            pa, target_outputs=None, projected=False, include_router=include_router
        )
        eff_b, err_b, _, _ = build_effective_step_formula_audited(
            pb, target_outputs=None, projected=False, include_router=include_router
        )

    if err_a or err_b or eff_a is None or eff_b is None:
        return {
            "ok": False,
            "formula": None,
            "projection_used": False,
            "projection_skip_reason": err_a or err_b or "effective_build_failed",
            "projection_fallback_reason": err_a or err_b or "effective_build_failed",
        }

    if eff_a == "T" and eff_b == "T":
        return {
            "ok": True,
            "formula": "always ( T <-> T ).",
            "trivially_equivalent": True,
            "projection_used": use_proj,
            "projection_skip_reason": skip_reason,
            "projection_fallback_reason": skip_reason,
        }

    return {
        "ok": True,
        "formula": f"always ( ( {eff_a} ) <-> ( {eff_b} ) ).",
        "trivially_equivalent": False,
        "projection_used": use_proj,
        "projection_skip_reason": skip_reason,
        "projection_fallback_reason": skip_reason,
    }
