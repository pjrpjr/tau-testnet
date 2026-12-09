"""Fail-closed parser, output-cone projector, and semantic-equivalence builder
for Tau printed specifications (`interpreter_t.current_spec()`).

Design goals (Bounty 02 Revision v2):
1. Strict syntax recognition: any construct outside the verified step-level
   grammar (nested temporal operators, `[t-k]` shifts, unknown quantifiers or
   identifiers, unbalanced parens) yields `ParsedSpec(recognized=False, reason=...)`
   so callers fail closed by skipping projection and querying the unprojected
   spec (or reporting `unrecognized_spec_syntax` if the engine itself declines).
2. Both projected and unprojected formula builders so every classification row
   can be verified with AND without output-cone projection.
3. Exact ordered-PWR semantics (`Effective(S)`): an ordered alternative list
   `[F_1, ..., F_m]` defines the step-level I/O relation
       Effective([F_1, ..., F_m]) =
           F_1
           || (!Dom(F_1) && F_2)
           || (!Dom(F_1) && !Dom(F_2) && F_3)
           || ...
   where `Dom(F_k) = ex _o1:T1 ... ex _oq:Tq ( F_k[o_j[t] -> _o_j] )` is the
   exact input domain on which branch `F_k` is satisfiable. This lets
   `contributes` test semantic equivalence `Effective(S_full) <-> Effective(S_{-i})`
   even when the two printed specs have different branch counts (e.g., same-guard
   full replacement where the engine retains the shadowed branch as an
   alternative).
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
        disj_parts = split_top_level(factor, "||")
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


def _project_conjuncts_to_outputs(
    conjuncts: Sequence[str],
    branch_groups: Sequence[Tuple[str, ...]],
    target_outputs: Set[str],
    *,
    include_router: bool = False,
) -> Tuple[List[str], List[Tuple[str, ...]]]:
    """Retain only conjuncts and branch groups in the output-stream connected
    component(s) touching `target_outputs` (fixed-point closure)."""
    non_router = [
        c for c in conjuncts if (include_router or not is_router_conjunct(c))
    ]
    if not target_outputs:
        return non_router, list(branch_groups)

    # Collect output sets for every conjunct and every branch group.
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


def build_effective_step_formula(
    parsed: ParsedSpec,
    target_outputs: Optional[Set[str]] = None,
    *,
    projected: bool = True,
    include_router: bool = False,
) -> Tuple[Optional[str], Optional[str]]:
    """Collapse a parsed spec into ONE exact step-level I/O relation `Effective(S)`.

    - If `projected=True` and `target_outputs` is non-empty: drops router and
      output-disjoint conjuncts/branch groups.
    - If `projected=False`: keeps ALL non-router conjuncts and ALL branch groups
      (or even router if `include_router=True`).
    - When a branch group shares outputs with any kept common conjunct, folds
      those shared common conjuncts into every branch of the group BEFORE taking
      `Dom(B_k)` so priority semantics remain 100% exact.
    """
    if not parsed.recognized:
        return None, parsed.reason or "unrecognized_spec"

    if projected and target_outputs:
        kept_conj, kept_groups = _project_conjuncts_to_outputs(
            parsed.common_conjuncts,
            parsed.branch_groups,
            set(target_outputs),
            include_router=include_router,
        )
    else:
        kept_conj = [
            c for c in parsed.common_conjuncts
            if (include_router or not is_router_conjunct(c))
        ]
        kept_groups = list(parsed.branch_groups)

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
                enriched_branches[idx - 1], parsed.stream_types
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


def build_holds_formula(
    spec_text: str,
    unit_text: str,
    *,
    projected: bool = True,
    include_router: bool = False,
) -> Dict[str, object]:
    """Build the `tau.valid(...)` formula for `holds(S, U)`.

    If the printed spec is NOT recognized by the strict parser:
      - projection is SKIPPED (`projection_used=False`, `projection_fallback_reason=...`),
      - attempts to extract raw step body from `always ( ... ).` for unprojected
        querying; if even that is impossible, returns `formula=None` (fail closed!).
    """
    unit_body = extract_unit_body(unit_text)
    if unit_body is None:
        return {
            "ok": False,
            "formula": None,
            "projection_used": False,
            "projection_fallback_reason": "unrecognized_unit_syntax",
            "parsed": None,
        }

    parsed = parse_printed_spec(spec_text)
    if not parsed.recognized:
        # Fail-closed fallback: skip projection and try unprojected raw body if
        # the outer wrapper is `always ( <raw_body> )`.
        raw_body = extract_always_body(spec_text)
        if raw_body is not None and _has_balanced_parens(raw_body):
            return {
                "ok": True,
                "formula": f"always ( ( {raw_body} ) -> ( {unit_body} ) ).",
                "projection_used": False,
                "projection_fallback_reason": parsed.reason or "unrecognized_syntax",
                "parsed": parsed,
            }
        return {
            "ok": False,
            "formula": None,
            "projection_used": False,
            "projection_fallback_reason": parsed.reason or "unrecognized_syntax",
            "parsed": parsed,
        }

    _, target_outs = extract_streams(unit_body)
    eff, err = build_effective_step_formula(
        parsed,
        target_outputs=target_outs if projected else None,
        projected=projected,
        include_router=include_router,
    )
    if err is not None or eff is None:
        return {
            "ok": False,
            "formula": None,
            "projection_used": False,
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
        "projection_used": bool(projected and target_outs),
        "projection_fallback_reason": None,
        "parsed": parsed,
    }


def build_primary_branch_holds_formula(
    spec_text: str,
    unit_text: str,
    *,
    projected: bool = True,
) -> Dict[str, object]:
    """Check whether `U` holds on the primary (first) PWR branch `F_1`."""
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

    Compares the step-level I/O relations of `S_a` and `S_b` directly, independent
    of how many PWR alternatives each printed text carries!
    """
    pa = parse_printed_spec(spec_a)
    pb = parse_printed_spec(spec_b)
    if not pa.recognized or not pb.recognized:
        reason = (
            pa.reason if not pa.recognized else pb.reason
        ) or "unrecognized_syntax"
        # Try unprojected raw-body equivalence if both have top-level `always (...)`.
        ra = extract_always_body(spec_a)
        rb = extract_always_body(spec_b)
        if ra is not None and rb is not None:
            return {
                "ok": True,
                "formula": f"always ( ( {ra} ) <-> ( {rb} ) ).",
                "projection_used": False,
                "projection_fallback_reason": reason,
            }
        return {
            "ok": False,
            "formula": None,
            "projection_used": False,
            "projection_fallback_reason": reason,
        }

    # Combine output streams of interest from both specs if projecting.
    cone = set(target_outputs or ())
    eff_a, err_a = build_effective_step_formula(
        pa, target_outputs=cone if projected and cone else None,
        projected=bool(projected and cone),
        include_router=include_router,
    )
    eff_b, err_b = build_effective_step_formula(
        pb, target_outputs=cone if projected and cone else None,
        projected=bool(projected and cone),
        include_router=include_router,
    )
    if err_a or err_b or eff_a is None or eff_b is None:
        return {
            "ok": False,
            "formula": None,
            "projection_used": False,
            "projection_fallback_reason": err_a or err_b or "effective_build_failed",
        }

    if eff_a == "T" and eff_b == "T":
        return {
            "ok": True,
            "formula": "always ( T <-> T ).",
            "trivially_equivalent": True,
            "projection_used": bool(projected and cone),
            "projection_fallback_reason": None,
        }

    return {
        "ok": True,
        "formula": f"always ( ( {eff_a} ) <-> ( {eff_b} ) ).",
        "trivially_equivalent": False,
        "projection_used": bool(projected and cone),
        "projection_fallback_reason": None,
    }
