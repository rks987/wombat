#!/usr/bin/env python3
# wlsp.py -- Zero-Dependency Language Server Protocol (LSP) Server for Wombat4
#
# Standard JSON-RPC 2.0 over stdio — works out of the box with VS Code, Neovim,
# Emacs, Helix, and Zed using only the Python standard library + Wombat4's own
# compiler, linter, topos size checker, proof checker, and Mini-TLC engine.
#
# Supported LSP capabilities:
#   - Live Diagnostics: syntax errors (WombatSyntaxError), precedence/bracketing
#     warnings (wlint W001..W006), Topos/Class size paradoxes (wuniverse),
#     Mitchell-Bénabou & TLA+ proof errors + $TBS holes (wproof), and Mini-TLC
#     safety/liveness counterexamples (wtla).
#   - Hover: inferred lattice WType, Topos size, proof/TLA+ status, operator
#     precedence, and exact fully-parenthesized `Parsed as:` grouping preview.
#   - Go-to-Definition: local bindings, closure params, structure fields, and
#     symbols across %/include and %^import (.wh) modules.
#   - Document Symbols (Outline): Structures (with nested fields), NewTypes,
#     TempProp specs, theorems, procedures, and bindings.
#   - Code Actions: 1-click Quick Fixes for every wlint precedence/bracketing warning.
#   - Completions: dot-field/property completions, in-scope symbols, keywords,
#     and backslash Unicode math/TLA+ snippets (\box -> □%, \evil -> 🕱=>>, etc.).
#   - Inlay Hints: toggleable dimmed "ghost parentheses" showing exact precedence
#     around unparenthesized mixed operators.

from __future__ import annotations

import json
import os
import re
import sys
import urllib.parse
from dataclasses import dataclass, field
from typing import Any, BinaryIO, Dict, List, Optional, Sequence, Set, Tuple

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import compiler
import utility as U
import wast as A
import wuniverse as WUniv
import wproof as WProof
import wtla as WTla
import wlint as WLint
import wtype as T
import wops as O


# ---------------------------------------------------------------------------
# LSP Constants & URI / Position Helpers
# ---------------------------------------------------------------------------

SEVERITY_ERROR = 1
SEVERITY_WARNING = 2
SEVERITY_INFO = 3
SEVERITY_HINT = 4

SYM_KIND_MODULE = 2
SYM_KIND_CLASS = 5
SYM_KIND_METHOD = 6
SYM_KIND_PROPERTY = 7
SYM_KIND_FIELD = 8
SYM_KIND_FUNCTION = 12
SYM_KIND_VARIABLE = 13
SYM_KIND_CONSTANT = 14
SYM_KIND_STRUCT = 23

COMP_KIND_FUNCTION = 3
COMP_KIND_FIELD = 5
COMP_KIND_VARIABLE = 6
COMP_KIND_KEYWORD = 14
COMP_KIND_SNIPPET = 15
COMP_KIND_OPERATOR = 24


def uri_to_path(uri: str) -> str:
    if uri.startswith("file://"):
        parsed = urllib.parse.urlparse(uri)
        path = urllib.parse.unquote(parsed.path)
        # On Windows file:///C:/... leaves a leading slash
        if len(path) >= 3 and path[0] == "/" and path[2] == ":":
            path = path[1:]
        return os.path.abspath(path)
    return os.path.abspath(uri)


def path_to_uri(path: str) -> str:
    abs_p = os.path.abspath(path)
    return "file://" + urllib.parse.quote(abs_p, safe="/:")


def make_range(sl: int, sc: int, el: int, ec: int) -> Dict[str, Any]:
    """Convert 1-based line / 0-based col -> LSP 0-based Range."""
    s_line = max(0, sl - 1)
    e_line = max(s_line, el - 1)
    s_col = max(0, sc)
    e_col = max(s_col if e_line == s_line else 0, ec)
    return {
        "start": {"line": s_line, "character": s_col},
        "end": {"line": e_line, "character": e_col},
    }


def ranges_overlap(r1: Dict[str, Any], r2: Dict[str, Any]) -> bool:
    s1 = (r1["start"]["line"], r1["start"]["character"])
    e1 = (r1["end"]["line"], r1["end"]["character"])
    s2 = (r2["start"]["line"], r2["start"]["character"])
    e2 = (r2["end"]["line"], r2["end"]["character"])
    return not (e1 < s2 or e2 < s1)


def pos_in_node(node: A.AstNode, line1: int, col0: int) -> bool:
    if node.start_line is None or node.start_col is None or node.end_line is None or node.end_col is None:
        return False
    return (node.start_line, node.start_col) <= (line1, col0) <= (node.end_line, node.end_col)


def span_size(node: A.AstNode) -> Tuple[int, int]:
    if node.start_line is None or node.start_col is None or node.end_line is None or node.end_col is None:
        return (10**9, 10**9)
    return (node.end_line - node.start_line, node.end_col - node.start_col)


# ---------------------------------------------------------------------------
# Unicode / Math / TLA+ Completion Snippets (`\box` -> `□%`, etc.)
# ---------------------------------------------------------------------------

UNICODE_SNIPPETS: List[Tuple[str, str, str]] = [
    (r"\box", "□%", "TLA+ Always (□%)"),
    (r"\always", "□%", "TLA+ Always (□%)"),
    (r"\dia", "◇%", "TLA+ Eventually (◇%)"),
    (r"\eventually", "◇%", "TLA+ Eventually (◇%)"),
    (r"\evalw", "◇□%", "TLA+ Eventually-Always (◇□%)"),
    (r"\alwev", "□◇%", "TLA+ Always-Eventually (□◇%)"),
    (r"\leadsto", "↝%", "TLA+ Leads-To (↝%)"),
    (r"\forall", "∀%", "Universal quantifier (∀%)"),
    (r"\exists", "∃%", "Existential quantifier (∃%)"),
    (r"\exists1", "∃!%", "Unique existence (∃!%)"),
    (r"\top", "⊤", "Top proposition ($Top = ⊤)"),
    (r"\bot", "⊥", "Bottom proposition ($Bottom = ⊥)"),
    (r"\evil", "🕱=>>", "Evil total arrow (🕱=>>)"),
    (r"\evilp", "🕱=>", "Evil partial arrow (🕱=>)"),
    (r"\evila", "🕱~>>", "Evil total action (🕱~>>)"),
    (r"\times", "×", "Multiplication (×)"),
    (r"\neq", "≠", "Not equal (≠)"),
    (r"\inv", "⁻¹", "Embedding reverse (⁻¹)"),
    (r"\cup", "∪", "Lattice union (∪)"),
    (r"\cap", "∩", "Lattice intersection (∩)"),
    (r"\bigcup", "⋃", "Big union (⋃)"),
    (r"\bigcap", "⋂", "Big intersection (⋂)"),
    (r"\empty", "∅", "Empty set (∅)"),
    (r"\up", "↑", "Explicit size shift (↑)"),
    (r"\langle", "⟨", "Left angle bracket for ⟨A⟩_v"),
    (r"\rangle", "⟩_", "Right angle subscript for ⟨A⟩_v"),
]

CORE_KEYWORDS: List[Tuple[str, str]] = [
    ("Type", "Small objects of the topos (size 0)"),
    ("Prop", "Subobject classifier Ω (size 0)"),
    ("Class", "Large collections (size 1, floats via mugen)"),
    ("Any", "Top of the type lattice (Class)"),
    ("Empty", "Bottom of the type lattice (initial object 0)"),
    ("Unit", "Terminal object 1 (0-tuple)"),
    ("Bool", "Decidable truth values (Bool isa Prop)"),
    ("Nat", "Dedekind natural numbers"),
    ("Int", "Integers"),
    ("Rational", "Exact rational numbers"),
    ("Real", "Real numbers"),
    ("String", "Strings"),
    ("TimeOrder", "Linear order of action timestamps"),
    ("Assignable", "Mutable heap reference handle Assignable(X)"),
    ("List", "Covariant list type List(X)"),
    ("Set", "Power object Set(X)"),
    ("Tuple", "Tuple type constructor"),
    ("DisjointUnion", "Tagged sum type"),
    ("NewType", "Rigid contractible specification type"),
    ("Behavior", "TLA+ Behavior(S) = TimeOrder =>> S"),
    ("StateProp", "TLA+ StateProp(S) = S =>> Prop"),
    ("StepProp", "TLA+ StepProp(S) = (S * S) =>> Prop"),
    ("TempProp", "TLA+ TempProp(S) = Behavior(S) =>> Prop"),
    ("And%", "Proposition conjunction"),
    ("Or%", "Proposition disjunction"),
    ("Not%", "Proposition negation"),
    ("Implies%", "Proposition implication"),
    ("Iff%", "Proposition biconditional"),
    ("Until%", "TLA+ strong Until"),
    ("WeakUntil%", "TLA+ weak Until"),
    ("WF%", "TLA+ Weak Fairness WF%(v, A)"),
    ("SF%", "TLA+ Strong Fairness SF%(v, A)"),
    ("Enabled%", "TLA+ Enabled%(A)"),
    ("StepStutter", "TLA+ stuttering step [A]_v"),
    ("StepStrict", "TLA+ non-stuttering step ⟨A⟩_v"),
    ("new", "Allocate heap Assignable(X)"),
    ("foreach", "Universal quantification block foreach ... do ... od"),
    ("isa", "Declare subtyping embedding"),
    ("convertsTo", "Declare one-way conversion"),
    ("isEqual", "Post-hoc derived property extension"),
    ("implementedBy", "Attach concrete model to a rigid NewType"),
    ("fastOverride", "Attach 🕱-discharged fast kernel"),
    ("fastConvert", "Attach verified fast homomorphism converter"),
    ("tlaInv1", "Lamport inductive invariance rule INV1"),
    ("tlaStutterRefine", "Stuttering-invariant refinement mapping"),
    ("$TBS", "Proof placeholder hole ('to be supplied')"),
]


# ---------------------------------------------------------------------------
# Symbol Index & Per-Document Analysis Cache
# ---------------------------------------------------------------------------

@dataclass
class SymbolInfo:
    name: str
    kind: int
    filename: str
    start_line: int
    start_col: int
    end_line: int
    end_col: int
    detail: str = ""
    children: List[SymbolInfo] = field(default_factory=list)
    scope_node: Optional[A.AstNode] = None  # None = file/top-level scope


@dataclass
class DocumentState:
    uri: str
    path: str
    text: str
    version: int = 0
    lines: List[str] = field(default_factory=list)
    ast: Optional[A.AstClosure] = None
    syntax_error: Optional[U.WombatSyntaxError] = None
    lint_diags: List[WLint.LintDiagnostic] = field(default_factory=list)
    size_result: Optional[WUniv.UniverseCheckResult] = None
    size_error: Optional[str] = None
    run_result: Optional[O.RunResult] = None
    proof_report: Optional[WProof.ProofReport] = None
    tla_report: Optional[WTla.TlaFileReport] = None
    symbols: List[SymbolInfo] = field(default_factory=list)
    all_symbols_by_name: Dict[str, List[SymbolInfo]] = field(default_factory=dict)
    struct_fields: Dict[str, List[SymbolInfo]] = field(default_factory=dict)
    lsp_diagnostics: List[Dict[str, Any]] = field(default_factory=list)


def _extract_symbols(root: A.AstClosure, target_path: str) -> Tuple[List[SymbolInfo], Dict[str, List[SymbolInfo]], Dict[str, List[SymbolInfo]]]:
    """Index all bindings, structures (+ fields), closures, and params across `root`."""
    norm_target = os.path.abspath(target_path)
    doc_symbols: List[SymbolInfo] = []
    by_name: Dict[str, List[SymbolInfo]] = {}
    struct_fields: Dict[str, List[SymbolInfo]] = {}

    def _add(sym: SymbolInfo, is_top_target: bool = False) -> None:
        by_name.setdefault(sym.name, []).append(sym)
        if is_top_target:
            doc_symbols.append(sym)

    def _sym_from_id(id_node: A.AstNode, name: str, kind: int, detail: str = "", scope_node: Optional[A.AstNode] = None) -> Optional[SymbolInfo]:
        if id_node.filename is None or id_node.start_line is None or id_node.start_col is None:
            return None
        el = id_node.end_line if id_node.end_line is not None else id_node.start_line
        ec = id_node.end_col if id_node.end_col is not None else (id_node.start_col + len(name))
        return SymbolInfo(
            name=name,
            kind=kind,
            filename=os.path.abspath(id_node.filename),
            start_line=id_node.start_line,
            start_col=id_node.start_col,
            end_line=el,
            end_col=ec,
            detail=detail,
            scope_node=scope_node,
        )

    def _index_struct_fields(struct_name: str, st_node: A.AstStructureType) -> List[SymbolInfo]:
        fields: List[SymbolInfo] = []
        stmts = st_node.body.stmts if isinstance(st_node.body, A.AstSemicolon) else (st_node.body,)
        for st in stmts:
            actual = st.rhs if (isinstance(st, A.AstEqual) and isinstance(st.lhs, A.AstIdentifier) and st.lhs.identifier == "$base") else st
            if WLint._op_id(actual) == WLint.OP_SPECIFY_TYPE and isinstance(actual, A.AstCall):
                p = actual.param()
                if isinstance(p, A.AstTuple) and len(p.members) == 2:
                    lhs_t = p.members[0]
                    ids = lhs_t.members if isinstance(lhs_t, A.AstTuple) else (lhs_t,)
                    t_str = WLint.format_parenthesized(p.members[1], max_depth=4)
                    for idn in ids:
                        if isinstance(idn, (A.AstNewIdentifier, A.AstIdentifier)):
                            fs = _sym_from_id(idn, idn.identifier, SYM_KIND_FIELD, detail=t_str, scope_node=st_node)
                            if fs is not None:
                                fields.append(fs)
                                _add(fs, is_top_target=False)
        struct_fields[struct_name] = fields
        return fields

    def _collect_new_ids_in_scope(node: A.AstNode, scope_node: A.AstNode) -> None:
        if isinstance(node, (A.AstNewIdentifier, A.AstNewFreeIdentifier)):
            s = _sym_from_id(node, node.identifier, SYM_KIND_VARIABLE, scope_node=scope_node)
            if s is not None:
                _add(s, is_top_target=False)
            return
        if isinstance(node, A.AstClosure):
            if node.domain is not None:
                _collect_new_ids_in_scope(node.domain, node)
            if node.codomain is not None:
                _collect_new_ids_in_scope(node.codomain, node)
            if node.expr is not None:
                _collect_new_ids_in_scope(node.expr, node)
            return
        for ch in WLint._iter_children(node):
            _collect_new_ids_in_scope(ch, scope_node)

    stmts = root.expr.stmts if isinstance(root.expr, A.AstSemicolon) else (root.expr,)
    for st in stmts:
        if not isinstance(st, A.AstEqual):
            continue
        lhs_id: Optional[A.AstNode] = None
        name = ""
        detail = ""
        # Case 1: `` `x = rhs ``
        if isinstance(st.lhs, A.AstNewIdentifier):
            lhs_id = st.lhs
            name = st.lhs.identifier
        # Case 2: `` `x : T = rhs ``
        elif WLint._op_id(st.lhs) == WLint.OP_SPECIFY_TYPE and isinstance(st.lhs, A.AstCall):
            p = st.lhs.param()
            if isinstance(p, A.AstTuple) and len(p.members) == 2:
                lhs_t = p.members[0]
                ids = lhs_t.members if isinstance(lhs_t, A.AstTuple) else (lhs_t,)
                if len(ids) == 1 and isinstance(ids[0], A.AstNewIdentifier):
                    lhs_id = ids[0]
                    name = ids[0].identifier
                    detail = WLint.format_parenthesized(p.members[1], max_depth=4)
        # Case 3: `` `F(``T:Type) = rhs ``
        elif isinstance(st.lhs, A.AstCall) and isinstance(st.lhs.funct(), A.AstNewIdentifier):
            lhs_id = st.lhs.funct()
            name = lhs_id.identifier
            detail = "parameterized definition"

        if lhs_id is None or not name or name.startswith("{"):
            continue

        kind = SYM_KIND_VARIABLE
        children: List[SymbolInfo] = []
        if isinstance(st.rhs, A.AstStructureType):
            kind = SYM_KIND_STRUCT
            detail = detail or "Structure"
            children = _index_struct_fields(name, st.rhs)
        elif isinstance(st.rhs, A.AstClosure):
            kind = SYM_KIND_FUNCTION
            _collect_new_ids_in_scope(st.rhs, st.rhs)
        elif WLint._op_id(st.rhs) == '{["NewType"](95)}':
            kind = SYM_KIND_CLASS
            detail = "NewType"

        sym = _sym_from_id(lhs_id, name, kind, detail=detail, scope_node=None)
        if sym is not None:
            sym.children = children
            is_in_target = (sym.filename == norm_target)
            _add(sym, is_top_target=is_in_target)

    return doc_symbols, by_name, struct_fields


def _operator_prec_info(node: A.AstNode) -> Optional[str]:
    if isinstance(node, A.AstCall):
        if node.call_kind == "tight":
            return "tight procedure call (left=200, right=201)"
        if node.call_kind == "space":
            return "space procedure call (left=100, right=101)"
    oi = node.op_info
    if oi is None:
        return None
    l_prio = oi.left.precedence if getattr(oi, "left", None) is not None else None
    r_prio = None
    if getattr(oi, "subops", None):
        last_param = oi.subops[-1].v.get("param")
        if last_param is not None:
            r_prio = last_param.precedence
    tok_txt = node.op_token.tT.text if node.op_token is not None else ""
    parts = []
    if l_prio is not None:
        parts.append(f"left={l_prio}")
    if r_prio is not None:
        parts.append(f"right={r_prio}")
    if parts:
        return f"operator `{tok_txt}` ({', '.join(parts)})"
    return f"operator `{tok_txt}`" if tok_txt else None


# ---------------------------------------------------------------------------
# Wombat4 Language Server Core
# ---------------------------------------------------------------------------

class WombatLanguageServer:
    """Pure-Python Wombat4 LSP server supporting both stdio loop and direct unit testing."""

    def __init__(self, check_tla_on_change: bool = True, ghost_parens: bool = True) -> None:
        self.documents: Dict[str, DocumentState] = {}
        self.shutdown_requested: bool = False
        self.check_tla_on_change = check_tla_on_change
        self.ghost_parens = ghost_parens
        self.outgoing_notifications: List[Dict[str, Any]] = []
        self._out_stream: Optional[BinaryIO] = None

    def _emit_notification(self, method: str, params: Dict[str, Any]) -> None:
        msg = {"jsonrpc": "2.0", "method": method, "params": params}
        self.outgoing_notifications.append(msg)
        if self._out_stream is not None:
            write_lsp_message(self._out_stream, msg)

    # --- Full Resilient Document Analysis ---

    def analyze_document(self, uri: str, text: str, version: int = 0, run_tla: bool = True) -> DocumentState:
        path = uri_to_path(uri)
        state = DocumentState(
            uri=uri,
            path=path,
            text=text,
            version=version,
            lines=text.splitlines(keepends=True),
        )
        lsp_diags: List[Dict[str, Any]] = []

        # 1. Parse in-memory buffer
        try:
            ast = compiler.parse_text(text, path)
            state.ast = ast
        except U.WombatSyntaxError as err:
            state.syntax_error = err
            err_line = err.line if os.path.abspath(err.filename) == path else 1
            err_col = err.col if os.path.abspath(err.filename) == path else 0
            lsp_diags.append({
                "range": make_range(err_line, err_col, err_line, err_col + 1),
                "severity": SEVERITY_ERROR,
                "source": "wombat-syntax",
                "message": err.raw_message,
            })
            state.lsp_diagnostics = lsp_diags
            self.documents[uri] = state
            return state
        except Exception as exc:
            lsp_diags.append({
                "range": make_range(1, 0, 1, 1),
                "severity": SEVERITY_ERROR,
                "source": "wombat-syntax",
                "message": str(exc),
            })
            state.lsp_diagnostics = lsp_diags
            self.documents[uri] = state
            return state

        # 2. Index symbols
        doc_syms, by_name, struct_fields = _extract_symbols(ast, path)
        state.symbols = doc_syms
        state.all_symbols_by_name = by_name
        state.struct_fields = struct_fields

        # 3. Precedence & bracketing linter (`wlint`)
        try:
            lint_diags = WLint.lint_ast(ast, path, text)
            state.lint_diags = lint_diags
            for d in lint_diags:
                msg = d.message
                if d.parsed_as:
                    msg += f"\nParsed as: {d.parsed_as}"
                lsp_diags.append({
                    "range": make_range(d.start_line, d.start_col, d.end_line, d.end_col),
                    "severity": SEVERITY_WARNING if d.severity == "warning" else SEVERITY_INFO,
                    "code": d.code,
                    "source": "wombat-lint",
                    "message": msg,
                })
        except Exception:
            pass

        # 4. Topos/Class mugen size stratification checker (`wuniverse`)
        try:
            state.size_result = WUniv.check_ast_universes(ast)
        except WUniv.UniverseCycleError as uerr:
            state.size_error = str(uerr)
            lsp_diags.append({
                "range": make_range(1, 0, 1, 1),
                "severity": SEVERITY_ERROR,
                "code": "SIZE",
                "source": "wombat-size",
                "message": str(uerr),
            })
        except Exception:
            pass

        # 5. Compile-time lattice narrowing (`wengine` / `wops`)
        try:
            state.run_result = O.compile_and_run_ast(ast)
        except Exception:
            pass

        # 6. Mitchell-Bénabou & TLA+ proof verification (`wproof`)
        try:
            prep = WProof.check_ast_proofs(ast)
            state.proof_report = prep
            for perr in prep.errors:
                node = perr.node
                if node is not None and node.filename and os.path.abspath(node.filename) == path and node.start_line is not None:
                    rng = make_range(
                        node.start_line,
                        node.start_col or 0,
                        node.end_line or node.start_line,
                        node.end_col or ((node.start_col or 0) + 1),
                    )
                else:
                    rng = make_range(1, 0, 1, 1)
                lsp_diags.append({
                    "range": rng,
                    "severity": SEVERITY_ERROR,
                    "code": "PROOF",
                    "source": "wombat-proof",
                    "message": perr.raw_message,
                })
            for hole in prep.holes:
                # Only surface `$TBS` holes belonging to the currently open file
                if hole.location.startswith(path + ":") or hole.location.startswith(os.path.basename(path) + ":"):
                    parts = hole.location.rsplit(":", 1)
                    ln = int(parts[1]) if len(parts) == 2 and parts[1].isdigit() else 1
                    lsp_diags.append({
                        "range": make_range(ln, 0, ln, 80),
                        "severity": SEVERITY_INFO,
                        "code": "TBS",
                        "source": "wombat-proof",
                        "message": f"Proof hole ($TBS) in '{hole.theorem}': goal {hole.expected}",
                    })
        except Exception:
            pass

        # 7. Mini-TLC TLA+ model checking (`wtla`) when file defines `TempProp`
        if run_tla and self.check_tla_on_change and "TempProp" in text:
            try:
                trep = WTla.check_tla_ast(ast, max_states=2000)
                state.tla_report = trep
                for res in trep.results:
                    if not res.ok:
                        sym_list = by_name.get(res.property_name, [])
                        target_sym = next((s for s in sym_list if s.filename == path), None)
                        rng = (
                            make_range(target_sym.start_line, target_sym.start_col, target_sym.end_line, target_sym.end_col)
                            if target_sym is not None
                            else make_range(1, 0, 1, 1)
                        )
                        detail = res.message
                        if res.counterexample_stem:
                            detail += "\nStem: " + " -> ".join(st.display() for st in res.counterexample_stem[:8])
                        if res.counterexample_cycle:
                            detail += "\nCycle: " + " -> ".join(st.display() for st in res.counterexample_cycle[:8])
                        lsp_diags.append({
                            "range": rng,
                            "severity": SEVERITY_ERROR,
                            "code": "TLA",
                            "source": "wombat-tla",
                            "message": detail,
                        })
            except Exception:
                pass

        state.lsp_diagnostics = lsp_diags
        self.documents[uri] = state
        return state

    # --- AST Node Lookup at Cursor ---

    def _find_node_chain(self, root: A.AstClosure, target_path: str, line1: int, col0: int) -> List[A.AstNode]:
        """Return chain of enclosing AST nodes from outermost to innermost at `(line1, col0)`."""
        norm_target = os.path.abspath(target_path)
        best_chain: List[A.AstNode] = []

        def _walk(node: A.AstNode, chain: List[A.AstNode]) -> None:
            nonlocal best_chain
            in_file = node.filename is not None and os.path.abspath(node.filename) == norm_target
            next_chain = chain
            if in_file and pos_in_node(node, line1, col0):
                next_chain = chain + [node]
                if not best_chain or span_size(node) <= span_size(best_chain[-1]):
                    best_chain = next_chain
            for ch in WLint._iter_children(node):
                _walk(ch, next_chain)

        _walk(root, [])
        return best_chain

    # --- LSP Request Handlers ---

    def handle_message(self, msg: Dict[str, Any]) -> Optional[Dict[str, Any]]:
        method = msg.get("method")
        req_id = msg.get("id")
        params = msg.get("params") or {}

        if method == "initialize":
            return self._ok(req_id, {
                "capabilities": {
                    "textDocumentSync": {
                        "openClose": True,
                        "change": 1,  # Full
                        "save": {"includeText": True},
                    },
                    "hoverProvider": True,
                    "definitionProvider": True,
                    "documentSymbolProvider": True,
                    "codeActionProvider": {"codeActionKinds": ["quickfix"]},
                    "completionProvider": {
                        "triggerCharacters": [".", "\\"],
                    },
                    "inlayHintProvider": True,
                },
                "serverInfo": {"name": "wombat4-lsp", "version": "0.1.0"},
            })

        if method == "initialized":
            return None

        if method == "shutdown":
            self.shutdown_requested = True
            return self._ok(req_id, None)

        if method == "exit":
            return None

        if method == "workspace/didChangeConfiguration":
            settings = params.get("settings", {}).get("wombat", {})
            if "inlayHints" in settings and "ghostParens" in settings["inlayHints"]:
                self.ghost_parens = bool(settings["inlayHints"]["ghostParens"])
            return None

        if method == "textDocument/didOpen":
            td = params["textDocument"]
            st = self.analyze_document(td["uri"], td["text"], td.get("version", 0))
            self._emit_notification("textDocument/publishDiagnostics", {
                "uri": st.uri,
                "diagnostics": st.lsp_diagnostics,
            })
            return None

        if method == "textDocument/didChange":
            td = params["textDocument"]
            changes = params.get("contentChanges", [])
            if changes:
                new_text = changes[-1]["text"]
                st = self.analyze_document(td["uri"], new_text, td.get("version", 0))
                self._emit_notification("textDocument/publishDiagnostics", {
                    "uri": st.uri,
                    "diagnostics": st.lsp_diagnostics,
                })
            return None

        if method == "textDocument/didSave":
            td = params["textDocument"]
            uri = td["uri"]
            text = params.get("text")
            if text is None and uri in self.documents:
                text = self.documents[uri].text
            if text is not None:
                st = self.analyze_document(uri, text, run_tla=True)
                self._emit_notification("textDocument/publishDiagnostics", {
                    "uri": st.uri,
                    "diagnostics": st.lsp_diagnostics,
                })
            return None

        if method == "textDocument/didClose":
            uri = params["textDocument"]["uri"]
            self.documents.pop(uri, None)
            self._emit_notification("textDocument/publishDiagnostics", {"uri": uri, "diagnostics": []})
            return None

        if method == "textDocument/hover":
            return self._ok(req_id, self._handle_hover(params))

        if method == "textDocument/definition":
            return self._ok(req_id, self._handle_definition(params))

        if method == "textDocument/documentSymbol":
            return self._ok(req_id, self._handle_document_symbols(params))

        if method == "textDocument/codeAction":
            return self._ok(req_id, self._handle_code_actions(params))

        if method == "textDocument/completion":
            return self._ok(req_id, self._handle_completion(params))

        if method == "textDocument/inlayHint":
            return self._ok(req_id, self._handle_inlay_hints(params))

        if req_id is not None:
            return self._ok(req_id, None)
        return None

    def _ok(self, req_id: Any, result: Any) -> Dict[str, Any]:
        return {"jsonrpc": "2.0", "id": req_id, "result": result}

    # --- Hover ---

    def _handle_hover(self, params: Dict[str, Any]) -> Optional[Dict[str, Any]]:
        uri = params["textDocument"]["uri"]
        pos = params["position"]
        st = self.documents.get(uri)
        if st is None or st.ast is None:
            return None
        line1 = pos["line"] + 1
        col0 = pos["character"]
        chain = self._find_node_chain(st.ast, st.path, line1, col0)
        if not chain:
            return None

        leaf = chain[-1]
        md_lines: List[str] = []

        # 1. Identifier / binding info (inferred WType, Topos size, proof & TLA+ status)
        ident_name: Optional[str] = None
        if isinstance(leaf, (A.AstIdentifier, A.AstNewIdentifier, A.AstNewFreeIdentifier)):
            ident_name = leaf.identifier
        if ident_name and not ident_name.startswith("{"):
            type_disp: Optional[str] = None
            if st.run_result is not None and ident_name in st.run_result.env:
                wt = st.run_result.get(ident_name)
                type_disp = wt.display()
            if type_disp:
                md_lines.append(f"```wombat\n{ident_name} : {type_disp}\n```")
            else:
                md_lines.append(f"```wombat\n{ident_name}\n```")

            if st.size_result is not None and ident_name in st.size_result.binding_levels:
                lvl = st.size_result.binding_levels[ident_name]
                size_lbl = "Type (size 0)" if lvl == 0 else ("Class (size 1)" if lvl == 1 else f"Class↑+{lvl - 1} (size {lvl})")
                md_lines.append(f"**Topos size:** `{size_lbl}`")

            if st.proof_report is not None:
                for thm in st.proof_report.theorems:
                    if thm.name == ident_name:
                        status = "verified (0 `$TBS` holes)" if thm.complete else "verified (contains `$TBS` holes)"
                        md_lines.append(f"**Proof:** {status}")
                        break

            if st.tla_report is not None:
                for res in st.tla_report.results:
                    if res.property_name == ident_name:
                        tag = "OK" if res.ok else "VIOLATED"
                        md_lines.append(f"**TLA+ ({res.kind}):** `{tag}` — {res.message}")
                        break

        # 2. Enclosing operator precedence & exact `Parsed as:` grouping preview!
        expr_node: Optional[A.AstNode] = None
        for n in reversed(chain):
            if isinstance(n, (A.AstCall, A.AstEqual, A.AstSuccessTarget)):
                expr_node = n
                break
        if expr_node is not None:
            prec = _operator_prec_info(expr_node)
            if prec:
                md_lines.append(f"**Precedence:** {prec}")
            md_lines.append(f"**Parsed as:** `{WLint.format_parenthesized(expr_node)}`")

        if not md_lines:
            return None

        target = leaf if WLint._has_span(leaf) else (expr_node or leaf)
        rng = (
            make_range(target.start_line or line1, target.start_col or col0, target.end_line or line1, target.end_col or (col0 + 1))
            if target is not None
            else make_range(line1, col0, line1, col0 + 1)
        )
        return {
            "contents": {"kind": "markdown", "value": "\n\n".join(md_lines)},
            "range": rng,
        }

    # --- Go-to-Definition ---

    def _handle_definition(self, params: Dict[str, Any]) -> Optional[Dict[str, Any]]:
        uri = params["textDocument"]["uri"]
        pos = params["position"]
        st = self.documents.get(uri)
        if st is None or st.ast is None:
            return None
        line1 = pos["line"] + 1
        col0 = pos["character"]
        chain = self._find_node_chain(st.ast, st.path, line1, col0)
        if not chain:
            return None
        leaf = chain[-1]

        # Dot field lookup `obj.field`
        if isinstance(leaf, A.AstLiteral) and leaf.const.startswith("."):
            fname = leaf.const[1:]
            cands = [s for s in st.all_symbols_by_name.get(fname, []) if s.kind == SYM_KIND_FIELD]
            if cands:
                # Prefer field in current file first
                chosen = next((c for c in cands if c.filename == st.path), cands[0])
                return {
                    "uri": path_to_uri(chosen.filename),
                    "range": make_range(chosen.start_line, chosen.start_col, chosen.end_line, chosen.end_col),
                }
            return None

        if not isinstance(leaf, (A.AstIdentifier, A.AstNewIdentifier, A.AstNewFreeIdentifier)):
            return None
        name = leaf.identifier
        cands = st.all_symbols_by_name.get(name, [])
        if not cands:
            return None

        # Prefer innermost lexical scope matching `chain`, then top-level in current file, then imported `.wh`!
        enclosing_scopes = set(chain)
        local_matches = [c for c in cands if c.scope_node in enclosing_scopes]
        if local_matches:
            chosen = local_matches[-1]
        else:
            top_local = [c for c in cands if c.scope_node is None and c.filename == st.path]
            if top_local:
                chosen = top_local[0]
            else:
                top_any = [c for c in cands if c.scope_node is None]
                chosen = top_any[0] if top_any else cands[0]

        return {
            "uri": path_to_uri(chosen.filename),
            "range": make_range(chosen.start_line, chosen.start_col, chosen.end_line, chosen.end_col),
        }

    # --- Document Symbols (Outline) ---

    def _handle_document_symbols(self, params: Dict[str, Any]) -> List[Dict[str, Any]]:
        uri = params["textDocument"]["uri"]
        st = self.documents.get(uri)
        if st is None:
            return []

        def _to_lsp(sym: SymbolInfo) -> Dict[str, Any]:
            rng = make_range(sym.start_line, sym.start_col, sym.end_line, sym.end_col)
            item: Dict[str, Any] = {
                "name": sym.name,
                "kind": sym.kind,
                "range": rng,
                "selectionRange": rng,
            }
            if sym.detail:
                item["detail"] = sym.detail
            if sym.children:
                item["children"] = [_to_lsp(ch) for ch in sym.children]
            return item

        return [_to_lsp(s) for s in st.symbols]

    # --- Code Actions (1-Click Quick Fixes from `wlint`) ---

    def _handle_code_actions(self, params: Dict[str, Any]) -> List[Dict[str, Any]]:
        uri = params["textDocument"]["uri"]
        req_range = params["range"]
        st = self.documents.get(uri)
        if st is None:
            return []

        actions: List[Dict[str, Any]] = []
        for d in st.lint_diags:
            d_rng = make_range(d.start_line, d.start_col, d.end_line, d.end_col)
            if not ranges_overlap(req_range, d_rng):
                continue
            for fix in d.fixes:
                lsp_edits = [
                    {
                        "range": make_range(e.start_line, e.start_col, e.end_line, e.end_col),
                        "newText": e.new_text,
                    }
                    for e in fix.edits
                ]
                actions.append({
                    "title": f"[{d.code}] {fix.title}",
                    "kind": "quickfix",
                    "edit": {"changes": {uri: lsp_edits}},
                })
        return actions

    # --- Completions (`.` fields, `\` Unicode snippets, in-scope symbols & keywords) ---

    def _handle_completion(self, params: Dict[str, Any]) -> List[Dict[str, Any]]:
        uri = params["textDocument"]["uri"]
        pos = params["position"]
        st = self.documents.get(uri)
        if st is None:
            return []

        line_idx = pos["line"]
        col = pos["character"]
        prefix_line = st.lines[line_idx][:col] if 0 <= line_idx < len(st.lines) else ""

        # 1. Backslash Unicode/Math/TLA+ snippet completions (`\box` -> `□%`)
        bs_m = re.search(r"\\[a-zA-Z0-9]*$", prefix_line)
        if bs_m:
            typed = bs_m.group(0)
            start_col = col - len(typed)
            rep_rng = make_range(line_idx + 1, start_col, line_idx + 1, col)
            items: List[Dict[str, Any]] = []
            for trig, sym_txt, desc in UNICODE_SNIPPETS:
                if trig.startswith(typed):
                    items.append({
                        "label": f"{trig}  →  {sym_txt}",
                        "filterText": trig,
                        "kind": COMP_KIND_SNIPPET,
                        "detail": desc,
                        "textEdit": {"range": rep_rng, "newText": sym_txt},
                    })
            return items

        # 2. Dot field/property completions (`obj.` or `Bool.` or `Nat.`)
        dot_m = re.search(r"([a-zA-Z_][a-zA-Z0-9_%?']*)\.[a-zA-Z0-9_%?']*$", prefix_line)
        if dot_m:
            obj_name = dot_m.group(1)
            dot_items: List[Dict[str, Any]] = []
            seen: Set[str] = set()
            builtin_props: Dict[str, List[Tuple[str, str]]] = {
                "Bool": [("true", "Bool.true"), ("false", "Bool.false")],
                "Nat": [("zero", "Nat.zero"), ("succ", "Nat <=>> Nat"), ("fromConstant", "Constant -> Nat")],
                "String": [("fromConstant", "Constant -> String")],
                "Int": [("fromConstant", "Constant -> Int")],
                "Real": [("fromConstant", "Constant -> Real")],
            }
            if obj_name in builtin_props:
                for pname, pdet in builtin_props[obj_name]:
                    dot_items.append({"label": pname, "kind": COMP_KIND_FIELD, "detail": pdet})
                    seen.add(pname)
            # Check structure type fields directly or via inferred `WType`!
            if obj_name in st.struct_fields:
                for f in st.struct_fields[obj_name]:
                    if f.name not in seen:
                        dot_items.append({"label": f.name, "kind": COMP_KIND_FIELD, "detail": f.detail})
                        seen.add(f.name)
            if st.run_result is not None and obj_name in st.run_result.env:
                wt = st.run_result.get(obj_name)
                if isinstance(wt, T.StructureValueType):
                    for k, v in wt.values:
                        if k not in seen:
                            dot_items.append({"label": k, "kind": COMP_KIND_FIELD, "detail": v.display()})
                            seen.add(k)
                elif isinstance(wt, T.StructureType):
                    for k, v in wt.fields:
                        if k not in seen:
                            dot_items.append({"label": k, "kind": COMP_KIND_FIELD, "detail": v.display()})
                            seen.add(k)
                elif isinstance(wt, (T.AssignableType, T.AssignableRefType)):
                    for k, det in (("get", f"Read {wt.elem.display()}"), ("set", f"Write {wt.elem.display()}")):
                        if k not in seen:
                            dot_items.append({"label": k, "kind": COMP_KIND_FUNCTION, "detail": det})
                            seen.add(k)
            # Fallback: offer all known structure fields in the document
            if not dot_items:
                for flist in st.struct_fields.values():
                    for f in flist:
                        if f.name not in seen:
                            dot_items.append({"label": f.name, "kind": COMP_KIND_FIELD, "detail": f.detail})
                            seen.add(f.name)
            return dot_items

        # 3. General identifier, imported symbol & keyword completions
        comp_items: List[Dict[str, Any]] = []
        seen_names: Set[str] = set()
        for sym in st.symbols:
            if sym.name not in seen_names:
                seen_names.add(sym.name)
                comp_items.append({
                    "label": sym.name,
                    "kind": COMP_KIND_FUNCTION if sym.kind == SYM_KIND_FUNCTION else COMP_KIND_VARIABLE,
                    "detail": sym.detail or "local binding",
                })
        for name, slist in st.all_symbols_by_name.items():
            if name not in seen_names and not name.startswith("{"):
                seen_names.add(name)
                comp_items.append({
                    "label": name,
                    "kind": COMP_KIND_VARIABLE,
                    "detail": slist[0].detail or os.path.basename(slist[0].filename),
                })
        for kw, desc in CORE_KEYWORDS:
            if kw not in seen_names:
                seen_names.add(kw)
                comp_items.append({"label": kw, "kind": COMP_KIND_KEYWORD, "detail": desc})
        return comp_items

    # --- Inlay Hints ("Ghost Parentheses" around non-obvious precedence boundaries) ---

    def _handle_inlay_hints(self, params: Dict[str, Any]) -> List[Dict[str, Any]]:
        if not self.ghost_parens:
            return []
        uri = params["textDocument"]["uri"]
        req_range = params["range"]
        st = self.documents.get(uri)
        if st is None or st.ast is None:
            return []

        hints: List[Dict[str, Any]] = []
        marked: Set[Tuple[int, int, int, int]] = set()

        def _add_ghost_parens(child: A.AstNode, tooltip: str) -> None:
            if child.explicit_parens or not WLint._has_span(child):
                return
            assert child.start_line is not None and child.start_col is not None
            assert child.end_line is not None and child.end_col is not None
            key = (child.start_line, child.start_col, child.end_line, child.end_col)
            if key in marked:
                return
            child_rng = make_range(*key)
            if not ranges_overlap(req_range, child_rng):
                return
            marked.add(key)
            hints.append({
                "position": {"line": child.start_line - 1, "character": child.start_col},
                "label": "(",
                "tooltip": tooltip,
            })
            hints.append({
                "position": {"line": child.end_line - 1, "character": child.end_col},
                "label": ")",
                "tooltip": tooltip,
            })

        def _walk(node: A.AstNode) -> None:
            if node.filename and os.path.abspath(node.filename) == st.path:
                b_out = WLint._bin_operands(node)
                if b_out is not None:
                    op_out, lhs, rhs = b_out
                    if op_out in WLint.BINARY_WS_OPS:
                        sym_out = WLint.INFIX_DISPLAY[op_out]
                        for ch in (lhs, rhs):
                            if ch.explicit_parens:
                                continue
                            b_in = WLint._bin_operands(ch)
                            if b_in is not None and b_in[0] in WLint.BINARY_WS_OPS and b_in[0] != op_out:
                                sym_in = WLint.INFIX_DISPLAY[b_in[0]]
                                _add_ghost_parens(ch, f"'{sym_in}' binds tighter than '{sym_out}'")
            for ch in WLint._iter_children(node):
                _walk(ch)

        _walk(st.ast)
        return hints

    # --- Stdio Server Loop ---

    def serve_stdio(self, in_stream: BinaryIO, out_stream: BinaryIO) -> None:
        self._out_stream = out_stream
        while True:
            msg = read_lsp_message(in_stream)
            if msg is None:
                break
            resp = self.handle_message(msg)
            if resp is not None:
                write_lsp_message(out_stream, resp)
            if msg.get("method") == "exit":
                break


# ---------------------------------------------------------------------------
# JSON-RPC 2.0 Content-Length Framing
# ---------------------------------------------------------------------------

def read_lsp_message(stream: BinaryIO) -> Optional[Dict[str, Any]]:
    content_length: Optional[int] = None
    while True:
        line = stream.readline()
        if not line:
            return None
        if line in (b"\r\n", b"\n"):
            break
        decoded = line.decode("ascii", errors="ignore").strip()
        if decoded.lower().startswith("content-length:"):
            content_length = int(decoded.split(":", 1)[1].strip())
    if content_length is None:
        return None
    body = stream.read(content_length)
    if not body:
        return None
    return json.loads(body.decode("utf-8"))


def write_lsp_message(stream: BinaryIO, payload: Dict[str, Any]) -> None:
    raw = json.dumps(payload, ensure_ascii=False).encode("utf-8")
    header = f"Content-Length: {len(raw)}\r\n\r\n".encode("ascii")
    stream.write(header + raw)
    stream.flush()


def main() -> int:
    server = WombatLanguageServer()
    server.serve_stdio(sys.stdin.buffer, sys.stdout.buffer)
    return 0


if __name__ == "__main__":
    sys.exit(main())
