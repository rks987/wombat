# wlint.py -- Precedence, Bracketing, and Layout Linter for Wombat4 (CLI & LSP)
#
# Detects probable precedence and bracketing mistakes in Wombat4's Agda-style
# mixfix grammar without noisy false positives on idiomatic code:
#   - W001: Missing semicolon / newline implicit space-call fusion
#   - W002: Whitespace-vs-precedence contradiction (e.g. `a+b × c`)
#   - W003: Tight call attached to mixfix/prefix slot (e.g. `[Next]_vars(s, s')`)
#   - W004: Unparenthesized mixed logical/temporal connectives (`A And% B Or% C`)
#   - W005: Unparenthesized modal/negation prefix before connective (`□% P Implies% Q`, `Not% P And% Q`)
#   - W006: Infix pipe `|` vs arithmetic `+` trap (`x | f + 1` parses as `x | (f + 1)`)
#
# Also provides `format_parenthesized(node)` for LSP Hover parse-tree previews
# and structured `QuickFix` text edits for 1-click editor fixes.

from __future__ import annotations

import os
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

import wast as A


# ---------------------------------------------------------------------------
# Diagnostic & Quick-Fix Data Structures (LSP-ready, 1-based line, 0-based col)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class TextEdit:
    start_line: int  # 1-based
    start_col: int   # 0-based
    end_line: int    # 1-based
    end_col: int     # 0-based
    new_text: str


@dataclass(frozen=True)
class QuickFix:
    title: str
    edits: Tuple[TextEdit, ...]


@dataclass(frozen=True)
class LintDiagnostic:
    code: str        # W001..W006
    severity: str    # "warning" | "info"
    message: str
    filename: str
    start_line: int
    start_col: int
    end_line: int
    end_col: int
    parsed_as: str = ""
    fixes: Tuple[QuickFix, ...] = ()

    def display(self) -> str:
        loc = f"{self.filename}:{self.start_line}:{self.start_col + 1}"
        extra = f"  [parsed as: {self.parsed_as}]" if self.parsed_as else ""
        return f"[{self.code}] {self.severity} {loc}: {self.message}{extra}"


# ---------------------------------------------------------------------------
# Operator Classification Tables
# ---------------------------------------------------------------------------

OP_ADD = '{(75)["+"](75)}'
OP_SUB = '{(75)["-"](76)}'
OP_MUL = '{(80)["×"](80)}'
OP_DIV = '{(80)["/"](81)}'
OP_POW = '{(85)["^"](84)}'
OP_APPROX_ADDSUB = '{(75)["+\'"|"-\'" repeating1 prepend](75)}'
OP_APPROX_MULDIV = '{(80)["×\'"|"/\'" repeating1 prepend](80)}'
OP_SCIW_ADDSUB = '{(75)["+"|"-" repeating1 prepend](75)}'
OP_SCIW_MULDIV = '{(80)["*"|"/" repeating1 prepend](80)}'
OP_SCIW_SOLVE = '{(80)["\\\\"](81)}'
OP_SCIW_OUTER = '{(80)["⊗" repeating1 prepend](80)}'
OP_SCIW_WEDGE = '{(78)["∧" repeating1 prepend](78)}'
OP_SCIW_VEE = '{(78)["∨" repeating1 prepend](78)}'
OP_SCIW_DOT = '{(79)["·"](79)}'
OP_SCIW_LCONTRACT = '{(79)["⌋"](79)}'
OP_SCIW_RCONTRACT = '{(79)["⌊"](79)}'
OP_SCIW_SANDWICH = '{(82)[">>>"](81)}'
OP_SCIW_NEG = '{["-"](82)}'
OP_SCIW_TRANSPOSE = '{(95)["ᵀ"]}'
OP_SCIW_REVERSE = '{(95)["†"]}'
OP_PIPE = '{(30)["|"](29)}'
OP_FALLBACK = '{(74)["~" ](74)}'
OP_FALLBACK_ALT = '{(74)["~"](74)}'
OP_PRODUCT = '{(80)["*" repeating1 prepend](80)}'
OP_COMMA = '{(40)["," repeating1 prepend](40)}'
OP_SPECIFY_TYPE = '{(48)[":," repeating0 prepend]() [":"] (47)}'
OP_AND_PROP = '{(55)["And%"](55)}'
OP_AND_PROOF = '{(55)["and%"](55)}'
OP_OR_PROP = '{(54)["Or%"](54)}'
OP_IMPLIES = '{(52)["Implies%"](51)}'
OP_IFF = '{(51)["Iff%"](51)}'
OP_LEADS_TO = '{(51)["↝%"](50)}'
OP_UNTIL = '{(53)["Until%"](52)}'
OP_WEAK_UNTIL = '{(53)["WeakUntil%"](52)}'
OP_ALWAYS = '{["□%"](95)}'
OP_EVENTUALLY = '{["◇%"](95)}'
OP_EVENTUALLY_ALWAYS = '{["◇□%"](95)}'
OP_ALWAYS_EVENTUALLY = '{["□◇%"](95)}'
OP_STEP_STUTTER = '{["["] () ["]_"](95)}'
OP_STEP_STRICT = '{["⟨"] () ["⟩_"](95)}'
OP_ASSIGN = '{(19)[":="](18)}'
OP_ADD_ASSIGN = '{(19)["+:="](18)}'
OP_SUB_ASSIGN = '{(19)["-:="](18)}'
OP_MUL_ASSIGN = '{(19)["×:="](18)}'
OP_CMP_FAIL = '{(60)["<"|"<="|">"|">="|"≠" repeating1 prepend](60)}'
OP_CMP_BOOL = '{(60)["<?"|"<=?"|">?"|">=?"|"=?"|"=="|"≠?" repeating1 prepend](60)}'
OP_CMP_PROP = '{(60)["<%"|"<=%"|">%"|">=%"|"=%"|"≠%" repeating1 prepend](60)}'

INFIX_DISPLAY: Dict[str, str] = {
    OP_ADD: "+",
    OP_SUB: "-",
    OP_MUL: "×",
    OP_DIV: "/",
    OP_POW: "^",
    OP_SCIW_SOLVE: "\\",
    OP_SCIW_DOT: "·",
    OP_SCIW_LCONTRACT: "⌋",
    OP_SCIW_RCONTRACT: "⌊",
    OP_SCIW_SANDWICH: ">>>",
    OP_PIPE: "|",
    OP_FALLBACK: "~",
    OP_FALLBACK_ALT: "~",
    OP_AND_PROP: "And%",
    OP_AND_PROOF: "and%",
    OP_OR_PROP: "Or%",
    OP_IMPLIES: "Implies%",
    OP_IFF: "Iff%",
    OP_LEADS_TO: "↝%",
    OP_UNTIL: "Until%",
    OP_WEAK_UNTIL: "WeakUntil%",
    OP_ASSIGN: ":=",
    OP_ADD_ASSIGN: "+:=",
    OP_SUB_ASSIGN: "-:=",
    OP_MUL_ASSIGN: "×:=",
    '{(70)["=>"](69)}': "=>",
    '{(70)["=>>"](69)}': "=>>",
    '{(70)["<=>>"](69)}': "<=>>",
    '{(70)["<<=>>"](69)}': "<<=>>",
    '{(70)["~>"](69)}': "~>",
    '{(70)["~>>"](69)}': "~>>",
    '{(75)["∪"](75)}': "∪",
    '{(76)["∩"](76)}': "∩",
    '{(90)["//"](91)}': "//",
    '{(72)["->"](71)}': "->",
}

PREFIX_DISPLAY: Dict[str, str] = {
    OP_ALWAYS: "□%",
    OP_EVENTUALLY: "◇%",
    OP_EVENTUALLY_ALWAYS: "◇□%",
    OP_ALWAYS_EVENTUALLY: "□◇%",
    '{["@"](95)}': "@",
    '{["∀%"](95)}': "∀%",
    '{["∃%"](95)}': "∃%",
    '{["∃!%"](95)}': "∃!%",
    '{["new"](95)}': "new ",
    OP_SCIW_NEG: "-",
}

BINARY_WS_OPS: Set[str] = {
    OP_ADD, OP_SUB, OP_MUL, OP_DIV, OP_POW,
    OP_AND_PROP, OP_AND_PROOF, OP_OR_PROP, OP_IMPLIES, OP_IFF,
    OP_LEADS_TO, OP_UNTIL, OP_WEAK_UNTIL, OP_PIPE,
}

LOGIC_CONNECTIVES: Set[str] = {
    OP_AND_PROP, OP_OR_PROP, OP_IMPLIES, OP_IFF,
    OP_LEADS_TO, OP_UNTIL, OP_WEAK_UNTIL,
}

MODAL_PREFIX_OPS: Set[str] = {
    OP_ALWAYS, OP_EVENTUALLY, OP_EVENTUALLY_ALWAYS, OP_ALWAYS_EVENTUALLY,
}

ASSIGN_OPS: Set[str] = {OP_ASSIGN, OP_ADD_ASSIGN, OP_SUB_ASSIGN, OP_MUL_ASSIGN}


def _op_id(node: A.AstNode) -> Optional[str]:
    if isinstance(node, A.AstCall) and isinstance(node.funct(), A.AstIdentifier):
        ident = node.funct().identifier
        return ident.split("#ov", 1)[0] if "#ov" in ident else ident
    return None


def _bin_operands(node: A.AstNode) -> Optional[Tuple[str, A.AstNode, A.AstNode]]:
    op = _op_id(node)
    if op in INFIX_DISPLAY and isinstance(node, A.AstCall):
        p = node.param()
        if isinstance(p, A.AstTuple) and len(p.members) == 2:
            return op, p.members[0], p.members[1]
    return None


def _has_span(node: A.AstNode) -> bool:
    return (
        node.start_line is not None
        and node.start_col is not None
        and node.end_line is not None
        and node.end_col is not None
    )


def _node_text(node: A.AstNode, source_lines: Sequence[str]) -> str:
    if not _has_span(node) or not source_lines:
        return format_parenthesized(node)
    assert node.start_line is not None and node.start_col is not None
    assert node.end_line is not None and node.end_col is not None
    sl, sc, el, ec = node.start_line, node.start_col, node.end_line, node.end_col
    if sl < 1 or el > len(source_lines):
        return format_parenthesized(node)
    if sl == el:
        return source_lines[sl - 1][sc:ec]
    parts = [source_lines[sl - 1][sc:]]
    for ln in range(sl + 1, el):
        parts.append(source_lines[ln - 1])
    parts.append(source_lines[el - 1][:ec])
    return "".join(parts)


# ---------------------------------------------------------------------------
# Fully-Parenthesized Expression Pretty-Printer (for Hover & Diagnostics)
# ---------------------------------------------------------------------------

def format_parenthesized(node: A.AstNode, max_depth: int = 8) -> str:
    """Render `node` with explicit parentheses showing exact Wombat4 operator grouping."""
    if max_depth <= 0:
        return "..."
    if isinstance(node, A.AstLiteral):
        return node.const
    if isinstance(node, A.AstIdentifier):
        return node.identifier
    if isinstance(node, A.AstNewIdentifier):
        return f"`{node.identifier}"
    if isinstance(node, A.AstNewFreeIdentifier):
        return f"``{node.identifier}"
    if isinstance(node, A.AstUnderscoreId):
        return "_"
    if isinstance(node, A.AstClParam):
        return "$"
    if isinstance(node, A.AstClRslt):
        return "$out"
    if isinstance(node, A.AstEqual):
        return f"({format_parenthesized(node.lhs, max_depth - 1)} = {format_parenthesized(node.rhs, max_depth - 1)})"
    if isinstance(node, A.AstSuccessTarget):
        return f"(| {format_parenthesized(node.expr, max_depth - 1)})"
    if isinstance(node, A.AstTuple):
        if not node.members:
            return "()"
        return "(" + ", ".join(format_parenthesized(m, max_depth - 1) for m in node.members) + ")"
    if isinstance(node, A.AstClosure):
        return "{ ... }"
    if isinstance(node, A.AstStructureType):
        return "< ... >"
    if isinstance(node, A.AstSemicolon):
        return "; ".join(format_parenthesized(s, max_depth - 1) for s in node.stmts[:3])
    if isinstance(node, A.AstCall):
        op = _op_id(node)
        if op in INFIX_DISPLAY:
            b = _bin_operands(node)
            if b is not None:
                _, lhs, rhs = b
                sym = INFIX_DISPLAY[op]
                return f"({format_parenthesized(lhs, max_depth - 1)} {sym} {format_parenthesized(rhs, max_depth - 1)})"
        if op in PREFIX_DISPLAY:
            return f"({PREFIX_DISPLAY[op]}{format_parenthesized(node.param(), max_depth - 1)})"
        if op in (OP_STEP_STUTTER, OP_STEP_STRICT):
            p = node.param()
            if isinstance(p, A.AstTuple) and len(p.members) == 2:
                a_s = format_parenthesized(p.members[0], max_depth - 1)
                v_s = format_parenthesized(p.members[1], max_depth - 1)
                if op == OP_STEP_STUTTER:
                    return f"([{a_s}]_{v_s})"
                return f"(⟨{a_s}⟩_{v_s})"
        if op in (OP_CMP_FAIL, OP_CMP_BOOL, OP_CMP_PROP, OP_APPROX_ADDSUB, OP_APPROX_MULDIV, OP_SCIW_ADDSUB, OP_SCIW_MULDIV):
            p = node.param()
            if isinstance(p, A.AstTuple) and len(p.members) == 2:
                ops_m = p.members[0].members if isinstance(p.members[0], A.AstTuple) else (p.members[0],)
                vals_m = p.members[1].members if isinstance(p.members[1], A.AstTuple) else (p.members[1],)
                parts = [format_parenthesized(vals_m[0], max_depth - 1)]
                for o_n, v_n in zip(ops_m, vals_m[1:]):
                    osym = o_n.const.strip('"') if isinstance(o_n, A.AstLiteral) else str(o_n)
                    parts.append(osym)
                    parts.append(format_parenthesized(v_n, max_depth - 1))
                return "(" + " ".join(parts) + ")"
        if op == OP_COMMA:
            p = node.param()
            ms = p.members if isinstance(p, A.AstTuple) else (p,)
            return "(" + ", ".join(format_parenthesized(m, max_depth - 1) for m in ms) + ")"
        if op == OP_PRODUCT:
            p = node.param()
            ms = p.members if isinstance(p, A.AstTuple) else (p,)
            return "(" + " * ".join(format_parenthesized(m, max_depth - 1) for m in ms) + ")"
        if op == OP_SCIW_OUTER:
            p = node.param()
            ms = p.members if isinstance(p, A.AstTuple) else (p,)
            return "(" + " ⊗ ".join(format_parenthesized(m, max_depth - 1) for m in ms) + ")"
        if op == OP_SCIW_WEDGE:
            p = node.param()
            ms = p.members if isinstance(p, A.AstTuple) else (p,)
            return "(" + " ∧ ".join(format_parenthesized(m, max_depth - 1) for m in ms) + ")"
        if op == OP_SCIW_VEE:
            p = node.param()
            ms = p.members if isinstance(p, A.AstTuple) else (p,)
            return "(" + " ∨ ".join(format_parenthesized(m, max_depth - 1) for m in ms) + ")"
        if op == OP_SCIW_TRANSPOSE:
            return f"({format_parenthesized(node.param(), max_depth - 1)}ᵀ)"
        if op == OP_SCIW_REVERSE:
            return f"({format_parenthesized(node.param(), max_depth - 1)}†)"
        if op == OP_SPECIFY_TYPE:
            p = node.param()
            if isinstance(p, A.AstTuple) and len(p.members) == 2:
                lhs_m = p.members[0].members if isinstance(p.members[0], A.AstTuple) else (p.members[0],)
                ls = ", ".join(format_parenthesized(m, max_depth - 1) for m in lhs_m)
                return f"({ls} : {format_parenthesized(p.members[1], max_depth - 1)})"
        # Field access `obj.field`
        if isinstance(node.param(), A.AstLiteral) and node.param().const.startswith("."):
            return f"{format_parenthesized(node.funct(), max_depth - 1)}{node.param().const}"
        # Unified procedure call (`[" "]`)
        fn_s = format_parenthesized(node.funct(), max_depth - 1)
        arg_s = format_parenthesized(node.param(), max_depth - 1)
        if node.call_kind == "call" and node.param().explicit_parens and arg_s.startswith("(") and arg_s.endswith(")"):
            return f"{fn_s}{arg_s}"
        return f"({fn_s} {arg_s})"
    return str(node)


# ---------------------------------------------------------------------------
# AST Traversal & Precedence/Bracketing Detectors
# ---------------------------------------------------------------------------

def _iter_children(node: A.AstNode) -> List[A.AstNode]:
    out: List[A.AstNode] = []
    if isinstance(node, A.AstClosure):
        if node.domain is not None:
            out.append(node.domain)
        if node.codomain is not None:
            out.append(node.codomain)
        if node.expr is not None:
            out.append(node.expr)
    elif isinstance(node, A.AstStructureType):
        if node.parent_expr is not None:
            out.append(node.parent_expr)
        if node.body is not None:
            out.append(node.body)
    elif isinstance(node, A.AstForeach):
        out.extend(node.bindings)
        out.append(node.body)
    elif isinstance(node, A.AstStreamGen):
        if node.elem_type is not None:
            out.append(node.elem_type)
        out.append(node.expr)
    elif isinstance(node, A.AstForLoop):
        out.append(node.pattern)
        out.append(node.stream_expr)
        out.append(node.body)
    elif isinstance(node, A.AstSemicolon):
        out.extend(node.stmts)
    elif isinstance(node, A.AstTuple):
        out.extend(node.members)
    elif isinstance(node, A.AstEqual):
        out.append(node.lhs)
        out.append(node.rhs)
    elif isinstance(node, A.AstSuccessTarget):
        out.append(node.expr)
    elif isinstance(node, A.AstCall):
        out.append(node.funct())
        out.append(node.param())
    return out


def _gap_around_binary_op(node: A.AstNode, lhs: A.AstNode, rhs: A.AstNode, source_lines: Sequence[str]) -> Optional[Tuple[int, int]]:
    """Measure `(spaces_before_op, spaces_after_op)` for a single-line binary operator."""
    if not (_has_span(lhs) and _has_span(rhs) and node.op_token is not None):
        return None
    op_tok = node.op_token
    line = op_tok.location[1]
    if lhs.end_line != line or rhs.start_line != line or line < 1 or line > len(source_lines):
        return None
    op_col = op_tok.location[2]
    op_end = op_col + len(op_tok.tT.text)
    assert lhs.end_col is not None and rhs.start_col is not None
    if op_col < lhs.end_col or rhs.start_col < op_end:
        return None
    src_line = source_lines[line - 1]
    left_seg = src_line[lhs.end_col : op_col]
    right_seg = src_line[op_end : rhs.start_col]
    if left_seg.strip() or right_seg.strip():
        return None
    return len(left_seg), len(right_seg)


def _wrap_parens_fix(title: str, node: A.AstNode) -> Optional[QuickFix]:
    if not _has_span(node):
        return None
    assert node.start_line is not None and node.start_col is not None
    assert node.end_line is not None and node.end_col is not None
    return QuickFix(
        title=title,
        edits=(
            TextEdit(node.start_line, node.start_col, node.start_line, node.start_col, "("),
            TextEdit(node.end_line, node.end_col, node.end_line, node.end_col, ")"),
        ),
    )


def _line_indent(line_num: int, source_lines: Sequence[str]) -> int:
    if 1 <= line_num <= len(source_lines):
        s = source_lines[line_num - 1]
        return len(s) - len(s.lstrip(" \t"))
    return 0


def _looks_like_statement_start(node: A.AstNode) -> bool:
    if isinstance(node, (A.AstNewIdentifier, A.AstNewFreeIdentifier, A.AstEqual, A.AstForeach)):
        return True
    if _op_id(node) in ASSIGN_OPS:
        return True
    if _op_id(node) == OP_SPECIFY_TYPE and isinstance(node, A.AstCall):
        p = node.param()
        if isinstance(p, A.AstTuple) and p.members:
            lhs = p.members[0]
            first = lhs.members[0] if isinstance(lhs, A.AstTuple) and lhs.members else lhs
            if isinstance(first, (A.AstNewIdentifier, A.AstNewFreeIdentifier)):
                return True
    return False


def lint_ast(
    root: A.AstClosure,
    target_file: str,
    source_text: str,
) -> List[LintDiagnostic]:
    """Run all Wombat4 precedence & bracketing detectors on `root` (restricted to `target_file`)."""
    norm_target = os.path.abspath(target_file)
    source_lines = source_text.splitlines(keepends=True)
    diags: List[LintDiagnostic] = []
    seen_keys: Set[Tuple[str, int, int]] = set()

    def _in_target(node: A.AstNode) -> bool:
        if not node.filename:
            return False
        return os.path.abspath(node.filename) == norm_target

    def _emit(
        code: str,
        severity: str,
        node: A.AstNode,
        message: str,
        parsed_as: str = "",
        fixes: Sequence[Optional[QuickFix]] = (),
    ) -> None:
        if not _has_span(node):
            return
        assert node.start_line is not None and node.start_col is not None
        assert node.end_line is not None and node.end_col is not None
        key = (code, node.start_line, node.start_col)
        if key in seen_keys:
            return
        seen_keys.add(key)
        clean_fixes = tuple(f for f in fixes if f is not None)
        diags.append(
            LintDiagnostic(
                code=code,
                severity=severity,
                message=message,
                filename=norm_target,
                start_line=node.start_line,
                start_col=node.start_col,
                end_line=node.end_line,
                end_col=node.end_col,
                parsed_as=parsed_as or format_parenthesized(node),
                fixes=clean_fixes,
            )
        )

    def _visit(node: A.AstNode, stmt_indent: int) -> None:
        # Update enclosing statement indent at statement boundaries
        cur_stmt_indent = stmt_indent
        if isinstance(node, A.AstSemicolon):
            for st in node.stmts:
                si = _line_indent(st.start_line, source_lines) if st.start_line else stmt_indent
                _visit(st, si)
            return

        if _in_target(node):
            # --- W001: Missing semicolon / newline implicit call fusion ---
            if (
                isinstance(node, A.AstCall)
                and node.call_kind == "call"
                and _has_span(node.funct())
                and _has_span(node.param())
            ):
                fn, arg = node.funct(), node.param()
                assert fn.end_line is not None and arg.start_line is not None
                assert fn.end_col is not None and arg.start_col is not None
                if fn.end_line < arg.start_line:
                    arg_ind = _line_indent(arg.start_line, source_lines)
                    # Only flag when next line looks like a separate statement (not an indented argument!)
                    if _looks_like_statement_start(arg) or (
                        arg_ind <= cur_stmt_indent
                        and not isinstance(arg, (A.AstClosure, A.AstStructureType))
                        and not arg.explicit_parens
                    ):
                        fix = QuickFix(
                            title=f"Insert missing ';' at end of line {fn.end_line}",
                            edits=(TextEdit(fn.end_line, fn.end_col, fn.end_line, fn.end_col, ";"),),
                        )
                        _emit(
                            "W001",
                            "warning",
                            node,
                            f"Possible missing ';' after line {fn.end_line}: lines fused into an implicit space procedure call.",
                            fixes=(fix,),
                        )

            # --- W002: Whitespace-vs-precedence contradiction (`a+b × c`) ---
            b_outer = _bin_operands(node)
            if b_outer is not None:
                op_out, lhs, rhs = b_outer
                if op_out in BINARY_WS_OPS:
                    gap_out = _gap_around_binary_op(node, lhs, rhs, source_lines)
                    if gap_out is not None:
                        out_min = min(gap_out)
                        for side_name, child in (("left", lhs), ("right", rhs)):
                            if child.explicit_parens:
                                continue
                            b_in = _bin_operands(child)
                            if b_in is None or b_in[0] not in BINARY_WS_OPS or b_in[0] == op_out:
                                continue
                            gap_in = _gap_around_binary_op(child, b_in[1], b_in[2], source_lines)
                            if gap_in is None:
                                continue
                            in_min = min(gap_in)
                            # Tighter AST child has MORE whitespace than looser parent -> visual trap!
                            if in_min > out_min:
                                sym_out = INFIX_DISPLAY[op_out]
                                sym_in = INFIX_DISPLAY[b_in[0]]
                                fix_parsed = _wrap_parens_fix(
                                    f"Parenthesize as parsed: wrap '{sym_in}' subexpression", child
                                )
                                # Also build a re-grouping fix matching visual spacing!
                                fix_visual: Optional[QuickFix] = None
                                if side_name == "right" and _has_span(lhs) and _has_span(b_in[1]):
                                    assert lhs.start_line is not None and lhs.start_col is not None
                                    assert b_in[1].end_line is not None and b_in[1].end_col is not None
                                    fix_visual = QuickFix(
                                        title=f"Parenthesize as visually spaced: wrap '{sym_out}' first",
                                        edits=(
                                            TextEdit(lhs.start_line, lhs.start_col, lhs.start_line, lhs.start_col, "("),
                                            TextEdit(b_in[1].end_line, b_in[1].end_col, b_in[1].end_line, b_in[1].end_col, ")"),
                                        ),
                                    )
                                elif side_name == "left" and _has_span(b_in[2]) and _has_span(rhs):
                                    assert b_in[2].start_line is not None and b_in[2].start_col is not None
                                    assert rhs.end_line is not None and rhs.end_col is not None
                                    fix_visual = QuickFix(
                                        title=f"Parenthesize as visually spaced: wrap '{sym_out}' first",
                                        edits=(
                                            TextEdit(b_in[2].start_line, b_in[2].start_col, b_in[2].start_line, b_in[2].start_col, "("),
                                            TextEdit(rhs.end_line, rhs.end_col, rhs.end_line, rhs.end_col, ")"),
                                        ),
                                    )
                                _emit(
                                    "W002",
                                    "warning",
                                    node,
                                    f"Spacing contradicts precedence: '{sym_in}' binds tighter than '{sym_out}' despite wider spacing.",
                                    fixes=(fix_parsed, fix_visual),
                                )

            # --- W003: Procedure call attached to mixfix/prefix trailing slot (`[Next]_vars(s, s')`) ---
            op = _op_id(node)
            if op in (OP_STEP_STUTTER, OP_STEP_STRICT) and isinstance(node, A.AstCall):
                p = node.param()
                if isinstance(p, A.AstTuple) and len(p.members) == 2:
                    vars_node = p.members[1]
                    if (
                        isinstance(vars_node, A.AstCall)
                        and vars_node.call_kind == "call"
                        and not vars_node.explicit_parens
                        and not (isinstance(vars_node.param(), A.AstLiteral) and vars_node.param().const.startswith("."))
                    ):
                        # Build `([Next]_vars)(args)` quick fix!
                        fix_wrap: Optional[QuickFix] = None
                        if _has_span(node) and _has_span(vars_node.funct()):
                            assert node.start_line is not None and node.start_col is not None
                            vf = vars_node.funct()
                            assert vf.end_line is not None and vf.end_col is not None
                            fix_wrap = QuickFix(
                                title="Wrap step formula before applying arguments",
                                edits=(
                                    TextEdit(node.start_line, node.start_col, node.start_line, node.start_col, "("),
                                    TextEdit(vf.end_line, vf.end_col, vf.end_line, vf.end_col, ")"),
                                ),
                            )
                        _emit(
                            "W003",
                            "warning",
                            node,
                            "Tight call binds inside the subscript of `[A]_v` / `⟨A⟩_v`; wrap `([A]_v)(...)` if applying the step formula.",
                            fixes=(fix_wrap,),
                        )

            # --- W004: Unparenthesized mixed logical/temporal connectives ---
            if b_outer is not None and b_outer[0] in LOGIC_CONNECTIVES:
                op_out, lhs, rhs = b_outer
                for child in (lhs, rhs):
                    if child.explicit_parens:
                        continue
                    b_in = _bin_operands(child)
                    if b_in is not None and b_in[0] in LOGIC_CONNECTIVES and b_in[0] != op_out:
                        # Allow clean idiomatic `Spec Implies% (P And% Q)`? No, without parens
                        # `And%` (55) binds tighter than `Implies%` (52), which is often surprising!
                        # Only skip `Init And% □%[Next]_v` (different kind, not mixed binary connective)
                        sym_out = INFIX_DISPLAY[op_out]
                        sym_in = INFIX_DISPLAY[b_in[0]]
                        fix = _wrap_parens_fix(f"Add explicit parentheses around '{sym_in}' subexpression", child)
                        _emit(
                            "W004",
                            "warning",
                            node,
                            f"Mixed logical/temporal connectives '{sym_out}' and '{sym_in}' without parentheses.",
                            fixes=(fix,),
                        )

            # --- W005: Unparenthesized modal/negation prefix before connective (`□% P Implies% Q`, `Not% P And% Q`) ---
            if b_outer is not None and b_outer[0] in LOGIC_CONNECTIVES:
                op_out, lhs, rhs = b_outer
                if not lhs.explicit_parens:
                    lhs_op = _op_id(lhs)
                    is_modal = (
                        lhs_op in MODAL_PREFIX_OPS
                        and isinstance(lhs, A.AstCall)
                        and _op_id(lhs.param()) not in (OP_STEP_STUTTER, OP_STEP_STRICT)
                    )
                    is_space_not = (
                        isinstance(lhs, A.AstCall)
                        and lhs.call_kind == "call"
                        and not lhs.param().explicit_parens
                        and isinstance(lhs.funct(), A.AstIdentifier)
                        and lhs.funct().identifier == "Not%"
                    )
                    if is_modal or is_space_not:
                        prefix_lbl = PREFIX_DISPLAY.get(lhs_op or "", "Not%")
                        sym_out = INFIX_DISPLAY[op_out]
                        fix_left = _wrap_parens_fix(f"Clarify as ({prefix_lbl} ...) {sym_out} ...", lhs)
                        fix_wide: Optional[QuickFix] = None
                        inner_arg = lhs.param() if isinstance(lhs, A.AstCall) else None
                        if inner_arg is not None and _has_span(inner_arg) and _has_span(rhs):
                            assert inner_arg.start_line is not None and inner_arg.start_col is not None
                            assert rhs.end_line is not None and rhs.end_col is not None
                            fix_wide = QuickFix(
                                title=f"Scope '{prefix_lbl}' over entire '{sym_out}' expression",
                                edits=(
                                    TextEdit(inner_arg.start_line, inner_arg.start_col, inner_arg.start_line, inner_arg.start_col, "("),
                                    TextEdit(rhs.end_line, rhs.end_col, rhs.end_line, rhs.end_col, ")"),
                                ),
                            )
                        _emit(
                            "W005",
                            "warning",
                            node,
                            f"Prefix '{prefix_lbl}' binds tighter than '{sym_out}', applying only to the left operand.",
                            fixes=(fix_left, fix_wide),
                        )

            # --- W006: Infix pipe `|` vs arithmetic `+` trap (`x | f + 1`) ---
            if b_outer is not None and b_outer[0] == OP_PIPE:
                _, pipe_lhs, pipe_rhs = b_outer
                if not pipe_rhs.explicit_parens:
                    b_rhs = _bin_operands(pipe_rhs)
                    if b_rhs is not None and b_rhs[0] in (OP_ADD, OP_SUB, OP_MUL, OP_DIV):
                        rhs_op, r_l, r_r = b_rhs
                        # Procedure combine `x | ({...} + {...})` is idiomatic when combining closures;
                        # flag arithmetic ops (`-`, `×`, `/`) OR `+` with a numeric/string literal!
                        is_suspicious = (
                            rhs_op != OP_ADD
                            or isinstance(r_l, A.AstLiteral)
                            or isinstance(r_r, A.AstLiteral)
                        )
                        if is_suspicious:
                            sym_r = INFIX_DISPLAY[rhs_op]
                            fix_pipe: Optional[QuickFix] = None
                            if _has_span(pipe_lhs) and _has_span(r_l):
                                assert pipe_lhs.start_line is not None and pipe_lhs.start_col is not None
                                assert r_l.end_line is not None and r_l.end_col is not None
                                fix_pipe = QuickFix(
                                    title=f"Parenthesize pipe first: (... | ...) {sym_r} ...",
                                    edits=(
                                        TextEdit(pipe_lhs.start_line, pipe_lhs.start_col, pipe_lhs.start_line, pipe_lhs.start_col, "("),
                                        TextEdit(r_l.end_line, r_l.end_col, r_l.end_line, r_l.end_col, ")"),
                                    ),
                                )
                            fix_as_parsed = _wrap_parens_fix(
                                f"Parenthesize as parsed: ... | (... {sym_r} ...)", pipe_rhs
                            )
                            _emit(
                                "W006",
                                "warning",
                                node,
                                f"Infix '|' (prio 30) binds looser than '{sym_r}', so '{sym_r}' is evaluated inside the right-hand side of '|'.",
                                fixes=(fix_pipe, fix_as_parsed),
                            )

        for ch in _iter_children(node):
            _visit(ch, cur_stmt_indent)

    _visit(root, 0)
    diags.sort(key=lambda d: (d.start_line, d.start_col, d.code))
    return diags


def apply_quick_fix(source_text: str, fix: QuickFix) -> str:
    """Apply a `QuickFix`'s text edits to `source_text` (handles multi-edit reverse offsets)."""
    lines = source_text.splitlines(keepends=True)
    # Convert (1-based line, 0-based col) -> absolute char offset
    offsets: List[int] = [0]
    for ln in lines:
        offsets.append(offsets[-1] + len(ln))

    def _to_off(line: int, col: int) -> int:
        idx = max(0, min(line - 1, len(offsets) - 1))
        return offsets[idx] + col

    spans = sorted(
        [(_to_off(e.start_line, e.start_col), _to_off(e.end_line, e.end_col), e.new_text) for e in fix.edits],
        key=lambda x: (x[0], x[1]),
        reverse=True,
    )
    out = source_text
    for s, e, rep in spans:
        out = out[:s] + rep + out[e:]
    return out
