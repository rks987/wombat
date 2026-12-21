"""src/wcodegen.py -- Stage 0 Deterministic Wombat4 -> C99 Code Generator.

Compiles deterministic Wombat4 programs (functions, closures with captures,
recursion, `~`/`+` transactional branching, `Structure`, `DisjointUnion`,
`List`, `Map`, `FinSet`, `String`, `for`, `{'`/`{~'` streams, `new`/`local`/
`static`/`delete`/`withRegion`, and `wlib/std/{string,list,map,io}.wh`) into
portable, `-Wall -Wextra`-clean C99 linked against `runtime/wombat_rt.c`.
"""

from __future__ import annotations

import os
import re
import subprocess
import tempfile
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Set, Tuple

import compiler
import wast as A


ROOT_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
RUNTIME_DIR = os.path.join(ROOT_DIR, "runtime")
RUNTIME_C = os.path.join(RUNTIME_DIR, "wombat_rt.c")

# Operator identifiers matching `wlib/builtin.wh` and `wlib/wombat.wh`
OP_ADD = '{(75)["+"](75)}'
OP_SUB = '{(75)["-"](76)}'
OP_MUL = '{(80)["×"](80)}'
OP_DIV = '{(80)["/"](81)}'
OP_POW = '{(85)["^"](84)}'
OP_PIPE = '{(30)["|"](29)}'
OP_FALLBACK = '{(74)["~"](74)}'
OP_FALLBACK_SP = '{(74)["~" ](74)}'
OP_AT = '{["@"](95)}'
OP_COMMA = '{(40)["," repeating1 prepend](40)}'
OP_ONE_TUPLE = '{[","] (41)}'
OP_LIST_LIT = '{["["] () ["," repeating0 prepend] () ["]"]}'
OP_LIST_CONS = '{["["] () ["|"] () ["]"]}'
OP_EMPTY_LIST = '{["["] ["]"]}'
OP_UNIT = '{["("] [")"]}'
OP_NAMED_VAL = '{(72)["->"](71)}'
OP_SPECIFY_TYPE = '{(48)[":," repeating0 prepend]() [":"] (47)}'
OP_PRODUCT = '{(80)["*" repeating1 prepend](80)}'
OP_NEW = '{["new"](95)}'
OP_LOCAL = '{["local"](95)}'
OP_STATIC = '{["static"](95)}'
OP_ASSIGN = '{(19)[":="](18)}'
OP_ADD_ASSIGN = '{(19)["+:="](18)}'
OP_SUB_ASSIGN = '{(19)["-:="](18)}'
OP_MUL_ASSIGN = '{(19)["×:="](18)}'
OP_CMP_FAIL = '{(60)["<"|"<="|">"|">="|"≠" repeating1 prepend](60)}'
OP_CMP_BOOL = '{(60)["<?"|"<=?"|">?"|">=?"|"=?"|"=="|"≠?" repeating1 prepend](60)}'
OP_IN_FAIL = '{(60)["in"](60)}'
OP_IN_BOOL = '{(60)["in?"](60)}'
OP_APPROX_ADDSUB = '{(75)["+\'"|"-\'" repeating1 prepend](75)}'
OP_APPROX_MULDIV = '{(80)["×\'"|"/\'" repeating1 prepend](80)}'

# Declarations from `wlib/builtin.wh` that are purely type/spec-level and skipped during C codegen
_BUILTIN_SPEC_NAMES: Set[str] = {
    "Class", "Type", "Any", "StructureType", "QuotientType", "Empty", "Prop",
    "Atom", "Bool", "String", "Nat", "Int", "Rational", "Real", "FiniteFloat64",
    "Float64", "Interval", "TimeOrder", "Region", "Assignable", "Pointer",
    "List", "Stream", "ActionStream", "MultiSet", "Set", "Tuple", "Vector", "Dist",
    "Map", "FinSet", "RV", "Isa%", "ConvertsTo%", "UnionType", "Union",
    "IntersectionType", "Intersection", "And%", "and%", "Or%", "toOr", "Not%",
    "contradict", "Implies%", "toImplies%", "Iff%", "toForAll%", "toExists%",
    "Behavior", "StateProp", "StepProp", "TempProp", "Always%", "Eventually%",
    "EventuallyAlways%", "AlwaysEventually%", "LeadsTo%", "StepStutter", "StepStrict",
    "Enabled%", "WF%", "SF%", "Unique%", "NamedValue", "DisjointUnion",
    "Total", "Totalise", "Relation", "Equivalence", "Equality", "Eq%", "Neq%",
    "Decidable", "Distinguishable", "StructureHom", "StructureIso", "NewTypeData",
    "Magma", "Semigroup", "Monoid", "CommutativeMonoid", "Group", "AbelianGroup",
    "TotalOrder", "Combinable",
    "yield", "yieldFrom", "take", "takeStream", "delete", "isAlive", "withRegion", "regionNew",
    "emptyMap", "mapFromList", "emptyFinSet", "finSetFromList",
    "strLen", "charAt", "strSlice", "startsWith", "endsWith", "strContains",
    "indexOf", "strSplit", "strJoin", "strReplace", "strTrim", "charCode",
    "fromCharCode", "toString", "parseNat", "parseInt", "parseRat",
    "regexMatchAt", "regexMatchFull",
    "listMap", "listFilter", "listSum", "listAllTrue", "listRange", "listConcat",
    "listAppend", "listReverse", "listSlice", "listZip", "listContains",
    "pathDirname", "pathJoin", "readFile", "writeFile", "fileExists", "pathAbs",
    "print", "eprint", "cliArgs", "runCmd",
}

# Builtin functions mapped directly to `runtime/wombat_rt.h` C calls: name -> (c_func, arity)
# arity = 1 (single WVal), 2 (2-tuple), 3 (3-tuple), -1 (special)
BUILTIN_C_CALLS: Dict[str, Tuple[str, int]] = {
    "delete": ("w_delete_ref", 1),
    "isAlive": ("_builtin_is_alive", 1),
    "take": ("w_stream_take", 2),
    "takeStream": ("_builtin_take_stream", 2),
    "strLen": ("w_str_len", 1),
    "charAt": ("w_str_char_at", 2),
    "strSlice": ("w_str_slice", 3),
    "startsWith": ("w_str_starts_with", 2),
    "endsWith": ("w_str_ends_with", 2),
    "strContains": ("w_str_contains", 2),
    "indexOf": ("_builtin_index_of", -1),
    "strSplit": ("w_str_split", 2),
    "strJoin": ("w_str_join", 2),
    "strReplace": ("w_str_replace", 3),
    "strTrim": ("w_str_trim", 1),
    "charCode": ("w_str_char_code", 1),
    "fromCharCode": ("w_str_from_char_code", 1),
    "toString": ("w_to_string", 1),
    "parseNat": ("w_parse_nat", 1),
    "parseInt": ("w_parse_int", 1),
    "regexMatchAt": ("w_regex_match_at", 3),
    "regexMatchFull": ("w_regex_match_full", 3),
    "listMap": ("w_list_map", 2),
    "listFilter": ("w_list_filter", 2),
    "listSum": ("w_list_sum", 1),
    "listAllTrue": ("w_list_all_true", 1),
    "listRange": ("w_list_range", 1),
    "listConcat": ("w_list_concat", 2),
    "listAppend": ("w_list_append", 2),
    "listReverse": ("w_list_reverse", 1),
    "listSlice": ("w_list_slice", 3),
    "listZip": ("w_list_zip", 2),
    "listContains": ("w_list_contains", 2),
    "mapFromList": ("w_map_from_list", 1),
    "finSetFromList": ("w_finset_from_list", 1),
    "pathDirname": ("w_io_path_dirname", 1),
    "pathJoin": ("w_io_path_join", 2),
    "readFile": ("w_io_read_file", 1),
    "writeFile": ("w_io_write_file", 2),
    "fileExists": ("w_io_file_exists", 1),
    "pathAbs": ("w_io_path_abs", 1),
    "print": ("w_io_print", 1),
    "eprint": ("w_io_eprint", 1),
    "cliArgs": ("w_io_cli_args", 1),
    "runCmd": ("w_io_run_cmd", 1),
}

_TYPE_NAMES: Set[str] = {
    "Nat", "Int", "Rational", "Real", "Float64", "FiniteFloat64", "String",
    "Bool", "Unit", "Atom", "Prop", "Any", "Empty", "Type", "Class", "Region",
    "List", "Map", "FinSet", "Stream", "ActionStream", "Assignable", "Pointer", "Tuple",
}


def _unescape_wombat_str(inner: str) -> str:
    """Unescape Wombat4 string literal contents while preserving UTF-8 characters."""
    out: List[str] = []
    i = 0
    n = len(inner)
    while i < n:
        ch = inner[i]
        if ch == "\\" and i + 1 < n:
            nxt = inner[i + 1]
            if nxt == '"':
                out.append('"')
            elif nxt == "\\":
                out.append("\\")
            elif nxt == "n":
                out.append("\n")
            elif nxt == "r":
                out.append("\r")
            elif nxt == "t":
                out.append("\t")
            else:
                out.append("\\")
                out.append(nxt)
            i += 2
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _c_escape_str(s: str) -> str:
    out: List[str] = ['"']
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == "\t":
            out.append("\\t")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def _c_ident(name: str) -> str:
    clean = re.sub(r"[^a-zA-Z0-9_]", "_", name)
    if not clean or clean[0].isdigit():
        clean = "v_" + clean
    return clean


def _is_op(node: A.AstNode, op_id: str) -> bool:
    return (
        isinstance(node, A.AstCall)
        and isinstance(node.funct(), A.AstIdentifier)
        and node.funct().identifier == op_id
    )


def _is_fallback_op(node: A.AstNode) -> bool:
    return _is_op(node, OP_FALLBACK) or _is_op(node, OP_FALLBACK_SP)


def _contains_builtin_ref(node: A.AstNode) -> bool:
    if isinstance(node, A.AstIdentifier) and node.identifier == "$builtin":
        return True
    if isinstance(node, A.AstCall):
        return _contains_builtin_ref(node.funct()) or _contains_builtin_ref(node.param())
    if isinstance(node, A.AstEqual):
        return _contains_builtin_ref(node.lhs) or _contains_builtin_ref(node.rhs)
    if isinstance(node, A.AstTuple):
        return any(_contains_builtin_ref(m) for m in node.members)
    return False


def _binding_name(node: A.AstNode) -> Optional[str]:
    if isinstance(node, A.AstEqual):
        if isinstance(node.lhs, A.AstNewIdentifier):
            return node.lhs.identifier
        if _is_op(node.lhs, OP_SPECIFY_TYPE):
            param = node.lhs.param()
            if isinstance(param, A.AstTuple) and len(param.members) == 2:
                lhs_t = param.members[0]
                if isinstance(lhs_t, A.AstTuple) and len(lhs_t.members) == 1:
                    if isinstance(lhs_t.members[0], A.AstNewIdentifier):
                        return lhs_t.members[0].identifier
    return None


def _is_type_expr_node(node: A.AstNode, type_names: Set[str]) -> bool:
    if isinstance(node, A.AstIdentifier) and node.identifier in type_names:
        return True
    if isinstance(node, A.AstCall):
        fn = node.funct()
        if isinstance(fn, A.AstIdentifier) and fn.identifier in (
            "List", "Map", "FinSet", "Stream", "ActionStream", "Assignable", "Pointer", "Tuple",
            '{(70)["=>"](69)}', '{(70)["=>>"](69)}', '{(70)["~>"](69)}', '{(70)["~>>"](69)}',
        ):
            return True
    return False


def _is_pointer_type_ast(node: A.AstNode) -> bool:
    return (
        isinstance(node, A.AstCall)
        and isinstance(node.funct(), A.AstIdentifier)
        and node.funct().identifier == "Pointer"
    )


def _unpack_comma(node: A.AstNode) -> List[A.AstNode]:
    if _is_op(node, OP_COMMA):
        p = node.param()
        if isinstance(p, A.AstTuple):
            return list(p.members)
    if isinstance(node, A.AstTuple):
        return list(node.members)
    return [node]


@dataclass
class _FnContext:
    """State for emitting one C function body."""
    fn_name: str
    locals_map: Dict[str, str] = field(default_factory=dict)  # wombat_name -> C expr
    lines: List[str] = field(default_factory=list)
    tmp_counter: int = 0
    owner_var: str = "0"
    uses_local: bool = False
    yield_acc_var: Optional[str] = None  # non-None when emitting inside a stream generator

    def tmp(self, prefix: str = "t") -> str:
        self.tmp_counter += 1
        return f"_{prefix}{self.tmp_counter}"

    def emit(self, line: str) -> None:
        self.lines.append("    " + line)


class CCodegen:
    """Compiles a parsed Wombat4 AST (`AstClosure`) to standalone C99 source."""

    def __init__(self) -> None:
        self.fn_counter = 0
        self.fn_decls: List[str] = []
        self.fn_defs: List[str] = []
        self.globals: Dict[str, str] = {}  # wombat_name -> g_name
        self.struct_names: Set[str] = set()
        self.union_tags: Dict[str, Set[str]] = {}  # union_name -> set of `.tag`
        self.known_types: Set[str] = set(_TYPE_NAMES)
        self.builtin_wrappers: Dict[str, str] = {}

    def _new_fn_name(self, hint: str = "fn") -> str:
        self.fn_counter += 1
        return f"w_{_c_ident(hint)}_{self.fn_counter}"

    def _get_builtin_wrapper(self, name: str) -> str:
        """Emit a first-class C closure wrapper for a builtin function passed as a value."""
        if name in self.builtin_wrappers:
            return self.builtin_wrappers[name]
        wfn = f"w_wrap_{_c_ident(name)}"
        self.builtin_wrappers[name] = wfn
        c_fn, arity = BUILTIN_C_CALLS[name]
        self.fn_decls.append(f"static WRes {wfn}(WVal *env, WVal arg);")
        body: List[str] = [f"static WRes {wfn}(WVal *env, WVal arg) {{", "    (void)env;"]
        if arity == 1:
            if c_fn == "_builtin_is_alive":
                body.append("    return w_ok(w_is_alive(arg));")
            else:
                body.append(f"    return {c_fn}(arg);")
        elif arity == 2:
            body.append("    WRes _a0 = w_tuple_get(arg, 0); if (!_a0.ok) return _a0;")
            body.append("    WRes _a1 = w_tuple_get(arg, 1); if (!_a1.ok) return _a1;")
            if c_fn == "_builtin_take_stream":
                body.append("    return w_ok(w_stream_take_lazy(_a0.val, _a1.val));")
            else:
                body.append(f"    return {c_fn}(_a0.val, _a1.val);")
        elif arity == 3:
            body.append("    WRes _a0 = w_tuple_get(arg, 0); if (!_a0.ok) return _a0;")
            body.append("    WRes _a1 = w_tuple_get(arg, 1); if (!_a1.ok) return _a1;")
            body.append("    WRes _a2 = w_tuple_get(arg, 2); if (!_a2.ok) return _a2;")
            body.append(f"    return {c_fn}(_a0.val, _a1.val, _a2.val);")
        elif c_fn == "_builtin_index_of":
            body.append("    WRes _a0 = w_tuple_get(arg, 0); if (!_a0.ok) return _a0;")
            body.append("    WRes _a1 = w_tuple_get(arg, 1); if (!_a1.ok) return _a1;")
            body.append("    WRes _a2 = w_tuple_get(arg, 2);")
            body.append("    return w_str_index_of(_a0.val, _a1.val, _a2.ok ? _a2.val : w_int(0));")
        body.append("}")
        self.fn_defs.append("\n".join(body))
        return wfn

    def _is_bootstrap_stmt(self, st: A.AstNode) -> bool:
        if isinstance(st, A.AstForeach):
            return True
        if isinstance(st, A.AstTuple) and not st.members:
            return True
        if isinstance(st, A.AstEqual):
            if isinstance(st.lhs, (A.AstNewIdentifier, A.AstNewFreeIdentifier)) and st.lhs.identifier.startswith("{"):
                return True
            if _contains_builtin_ref(st.rhs):
                return True
            bname = _binding_name(st)
            if bname in _BUILTIN_SPEC_NAMES:
                return True
            # Parameterized spec defs like `Neq%(T)(...) = ...`
            if isinstance(st.lhs, A.AstCall) and isinstance(st.lhs.funct(), A.AstCall):
                return True
            if isinstance(st.lhs, A.AstCall) and isinstance(st.lhs.funct(), A.AstNewIdentifier):
                if st.lhs.funct().identifier in _BUILTIN_SPEC_NAMES:
                    return True
        if _is_op(st, OP_SPECIFY_TYPE):
            param = st.param()
            if isinstance(param, A.AstTuple) and len(param.members) == 2:
                lhs_t = param.members[0]
                if isinstance(lhs_t, A.AstTuple) and len(lhs_t.members) == 1:
                    cur = lhs_t.members[0]
                    while isinstance(cur, A.AstCall):
                        cur = cur.funct()
                    if isinstance(cur, (A.AstNewIdentifier, A.AstIdentifier)) and cur.identifier in _BUILTIN_SPEC_NAMES:
                        return True
        # `Neq%(T)(...) = ...` or `T convertsTo U by ...` or `T isa U by ...`
        if isinstance(st, A.AstCall) and isinstance(st.funct(), A.AstIdentifier):
            if st.funct().identifier in (
                '{(15)["isa"](15)["by"](15)}',
                '{(15)["convertsTo"](15)["by"](15)}',
                '{(15)["isEqual"](15)}',
                '{(15)["implementedBy"](15)}',
                '{(15)["fastOverride"](15)["by"](15)}',
                '{(15)["fastConvert"](15)["by"](15)}',
            ):
                return True
        return False

    def _register_type_decl(self, st: A.AstNode) -> bool:
        """Record user `Structure` and `DisjointUnion` declarations; return True if pure type decl."""
        if not isinstance(st, A.AstEqual):
            return False
        bname = _binding_name(st)
        if bname is None:
            return False
        if isinstance(st.rhs, A.AstStructureType):
            self.struct_names.add(bname)
            self.known_types.add(bname)
            return True
        if isinstance(st.rhs, A.AstCall) and isinstance(st.rhs.funct(), A.AstIdentifier) and st.rhs.funct().identifier == "DisjointUnion":
            tags: Set[str] = set()
            for m in _unpack_comma(st.rhs.param()):
                if _is_op(m, OP_NAMED_VAL):
                    p = m.param()
                    if isinstance(p, A.AstTuple) and len(p.members) == 2 and isinstance(p.members[0], A.AstLiteral):
                        tags.add(p.members[0].const)
            self.union_tags[bname] = tags
            self.known_types.add(bname)
            return True
        if _is_type_expr_node(st.rhs, self.known_types):
            self.known_types.add(bname)
            return True
        return False

    def _collect_free_vars(self, node: A.AstNode, bound: Set[str], avail_locals: Dict[str, str], out: List[str]) -> None:
        if isinstance(node, A.AstIdentifier):
            nm = node.identifier
            if nm not in bound and nm in avail_locals and nm not in out:
                out.append(nm)
            return
        if isinstance(node, A.AstSemicolon):
            b2 = set(bound)
            for s in node.stmts:
                bn = _binding_name(s)
                if bn:
                    b2.add(bn)
            for s in node.stmts:
                self._collect_free_vars(s, b2, avail_locals, out)
            return
        if isinstance(node, A.AstClosure):
            b2 = set(bound)
            self._collect_pat_names(node.domain, b2)
            self._collect_pat_names(node.codomain, b2)
            self._collect_free_vars(node.expr, b2, avail_locals, out)
            return
        if isinstance(node, A.AstStreamGen):
            self._collect_free_vars(node.expr, set(bound), avail_locals, out)
            return
        if isinstance(node, A.AstForLoop):
            self._collect_free_vars(node.stream_expr, bound, avail_locals, out)
            b2 = set(bound)
            self._collect_pat_names(node.pattern, b2)
            self._collect_free_vars(node.body, b2, avail_locals, out)
            return
        if isinstance(node, A.AstEqual):
            self._collect_free_vars(node.lhs, bound, avail_locals, out)
            self._collect_free_vars(node.rhs, bound, avail_locals, out)
            return
        if isinstance(node, A.AstTuple):
            for m in node.members:
                self._collect_free_vars(m, bound, avail_locals, out)
            return
        if isinstance(node, A.AstCall):
            self._collect_free_vars(node.funct(), bound, avail_locals, out)
            self._collect_free_vars(node.param(), bound, avail_locals, out)
            return
        if isinstance(node, A.AstSuccessTarget):
            self._collect_free_vars(node.expr, bound, avail_locals, out)
            return
        if isinstance(node, A.AstStructureType):
            self._collect_free_vars(node.body, bound, avail_locals, out)

    def _collect_pat_names(self, node: Optional[A.AstNode], out: Set[str]) -> None:
        if node is None:
            return
        if isinstance(node, (A.AstNewIdentifier, A.AstNewFreeIdentifier)):
            out.add(node.identifier)
            return
        if isinstance(node, A.AstTuple):
            for m in node.members:
                self._collect_pat_names(m, out)
        elif isinstance(node, A.AstCall):
            self._collect_pat_names(node.funct(), out)
            self._collect_pat_names(node.param(), out)

    def _uses_local(self, node: A.AstNode) -> bool:
        if isinstance(node, (A.AstClosure, A.AstStreamGen)):
            return False
        if _is_op(node, OP_LOCAL):
            return True
        if isinstance(node, A.AstCall):
            return self._uses_local(node.funct()) or self._uses_local(node.param())
        if isinstance(node, A.AstEqual):
            return self._uses_local(node.lhs) or self._uses_local(node.rhs)
        if isinstance(node, A.AstTuple):
            return any(self._uses_local(m) for m in node.members)
        if isinstance(node, A.AstSemicolon):
            return any(self._uses_local(s) for s in node.stmts)
        if isinstance(node, A.AstForLoop):
            return self._uses_local(node.stream_expr) or self._uses_local(node.body)
        if isinstance(node, A.AstSuccessTarget):
            return self._uses_local(node.expr)
        return False

    def _emit_pat_bind(self, pat: Optional[A.AstNode], val_expr: str, ctx: _FnContext) -> None:
        """Bind/match pattern `pat` against C `WVal` expression `val_expr`."""
        if pat is None or isinstance(pat, A.AstUnderscoreId):
            return
        if isinstance(pat, (A.AstNewIdentifier, A.AstNewFreeIdentifier)):
            cvar = ctx.tmp(_c_ident(pat.identifier))
            ctx.emit(f"WVal {cvar} = {val_expr}; (void){cvar};")
            ctx.locals_map[pat.identifier] = cvar
            return
        if _is_op(pat, OP_PRODUCT):
            p = pat.param()
            if isinstance(p, A.AstTuple):
                for i, m in enumerate(p.members):
                    t_i = ctx.tmp("pt")
                    ctx.emit(f"WRes {t_i} = w_tuple_get({val_expr}, {i}); if (!{t_i}.ok) return {t_i};")
                    self._emit_pat_bind(m, f"{t_i}.val", ctx)
                return
        if _is_op(pat, OP_COMMA) or isinstance(pat, A.AstTuple):
            members = _unpack_comma(pat)
            for i, m in enumerate(members):
                t_i = ctx.tmp("pt")
                ctx.emit(f"WRes {t_i} = w_tuple_get({val_expr}, {i}); if (!{t_i}.ok) return {t_i};")
                self._emit_pat_bind(m, f"{t_i}.val", ctx)
            return
        if _is_op(pat, OP_LIST_CONS):
            p = pat.param()
            if isinstance(p, A.AstTuple) and len(p.members) == 2:
                hd = ctx.tmp("hd")
                tl = ctx.tmp("tl")
                ur = ctx.tmp("uc")
                ctx.emit(f"WVal {hd}, {tl};")
                ctx.emit(f"WRes {ur} = w_list_uncons({val_expr}, &{hd}, &{tl}); if (!{ur}.ok) return {ur};")
                self._emit_pat_bind(p.members[0], hd, ctx)
                self._emit_pat_bind(p.members[1], tl, ctx)
                return
        if _is_op(pat, OP_SPECIFY_TYPE):
            p = pat.param()
            if isinstance(p, A.AstTuple) and len(p.members) == 2:
                lhs_t = p.members[0]
                if isinstance(lhs_t, A.AstTuple) and len(lhs_t.members) == 1:
                    self._emit_pat_bind(lhs_t.members[0], val_expr, ctx)
                    return
        # Type-decorated pattern: `Nat`n`, `Nat 0`, `List(Nat)`l`, `Region`r`
        if isinstance(pat, A.AstCall):
            fn = pat.funct()
            arg = pat.param()
            # `UnionName.tag `v` pattern
            if (
                isinstance(fn, A.AstCall)
                and isinstance(fn.funct(), A.AstIdentifier)
                and fn.funct().identifier in self.union_tags
                and isinstance(fn.param(), A.AstLiteral)
            ):
                tag = fn.param().const
                dv = ctx.tmp("vd")
                ctx.emit(f"WRes {dv} = w_deref({val_expr}); if (!{dv}.ok) return {dv};")
                ctx.emit(f'if ({dv}.val.tag != W_VARIANT || strcmp({dv}.val.as.var->tag, {_c_escape_str(tag)}) != 0) return w_fail("variant mismatch");')
                self._emit_pat_bind(arg, f"{dv}.val.as.var->payload", ctx)
                return
            if _is_type_expr_node(fn, self.known_types):
                if isinstance(arg, (A.AstNewIdentifier, A.AstNewFreeIdentifier, A.AstUnderscoreId)):
                    # Auto-deref if target type is non-Assignable/non-Pointer
                    val_use = val_expr
                    if not (isinstance(fn, A.AstCall) and isinstance(fn.funct(), A.AstIdentifier) and fn.funct().identifier in ("Assignable", "Pointer")):
                        dv = ctx.tmp("pd")
                        ctx.emit(f"WRes {dv} = w_deref({val_expr}); if (!{dv}.ok) return {dv};")
                        val_use = f"{dv}.val"
                    self._emit_pat_bind(arg, val_use, ctx)
                    return
                if isinstance(arg, A.AstLiteral):
                    lit_v = self._emit_expr(arg, ctx)
                    eq_r = ctx.tmp("peq")
                    ctx.emit(f"WRes {eq_r} = w_eq_or_fail({val_expr}, {lit_v}); if (!{eq_r}.ok) return {eq_r};")
                    return
        if isinstance(pat, A.AstLiteral):
            lit_v = self._emit_expr(pat, ctx)
            eq_r = ctx.tmp("peq")
            ctx.emit(f"WRes {eq_r} = w_eq_or_fail({val_expr}, {lit_v}); if (!{eq_r}.ok) return {eq_r};")
            return
        # Bare type name in domain header (e.g. `{ Nat =>> Nat : ... }`): no binding, just deref check
        if isinstance(pat, A.AstIdentifier) and pat.identifier in self.known_types:
            return
        # Otherwise equality match against an already-bound variable/expression
        rhs_v = self._emit_expr(pat, ctx)
        eq_r = ctx.tmp("peq")
        ctx.emit(f"WRes {eq_r} = w_eq_or_fail({val_expr}, {rhs_v}); if (!{eq_r}.ok) return {eq_r};")

    def _emit_closure(self, node: A.AstClosure, ctx: _FnContext, name_hint: str = "closure", self_name: Optional[str] = None) -> str:
        fn_name = self._new_fn_name(name_hint)
        bound: Set[str] = set()
        self._collect_pat_names(node.domain, bound)
        self._collect_pat_names(node.codomain, bound)
        free_vars: List[str] = []
        self._collect_free_vars(node.expr, bound, ctx.locals_map, free_vars)
        if self_name and self_name in free_vars:
            pass  # keep self_name in free_vars so recursive local closure captures itself

        sub_ctx = _FnContext(fn_name=fn_name)
        sub_ctx.uses_local = self._uses_local(node.expr)
        for idx, fv in enumerate(free_vars):
            sub_ctx.locals_map[fv] = f"env[{idx}]"
        sub_ctx.locals_map["$"] = "arg"
        sub_ctx.locals_map["$in"] = "arg"

        if sub_ctx.uses_local:
            sub_ctx.owner_var = "_frame_owner"
            sub_ctx.emit("uint32_t _frame_owner = w_new_owner(0, false);")

        self._emit_pat_bind(node.domain, "arg", sub_ctx)
        res_expr = self._emit_expr(node.expr, sub_ctx)

        # Auto-deref trailing Assignable if explicit non-Assignable codomain (e.g. `sum = { ... ~>> Nat : ... ; s }`)
        cod_is_non_ref = (
            node.codomain is not None
            and not (isinstance(node.codomain, A.AstCall) and isinstance(node.codomain.funct(), A.AstIdentifier) and node.codomain.funct().identifier in ("Assignable", "Pointer"))
        )
        if cod_is_non_ref:
            dv = sub_ctx.tmp("retd")
            sub_ctx.emit(f"WRes {dv} = w_deref({res_expr}); if (!{dv}.ok) {{ {'w_close_owner(_frame_owner); ' if sub_ctx.uses_local else ''}return {dv}; }}")
            res_expr = f"{dv}.val"

        if sub_ctx.uses_local:
            esc = sub_ctx.tmp("esc")
            sub_ctx.emit(f"WRes {esc} = w_check_no_escape_from_owner({res_expr}, _frame_owner);")
            sub_ctx.emit("w_close_owner(_frame_owner);")
            sub_ctx.emit(f"if (!{esc}.ok) return {esc};")

        sub_ctx.emit(f"return w_ok({res_expr});")
        self.fn_decls.append(f"static WRes {fn_name}(WVal *env, WVal arg);")
        body_lines = [f"static WRes {fn_name}(WVal *env, WVal arg) {{", "    (void)env; (void)arg;"] + sub_ctx.lines + ["}"]
        self.fn_defs.append("\n".join(body_lines))

        cl_var = ctx.tmp("cl")
        if not free_vars:
            ctx.emit(f"WVal {cl_var} = w_closure_new({fn_name}, 0, NULL, {_c_escape_str(name_hint)});")
        else:
            env_arr = ctx.tmp("env")
            ctx.emit(f"WVal {cl_var} = w_closure_new_empty({fn_name}, {len(free_vars)}, {_c_escape_str(name_hint)});")
            for idx, fv in enumerate(free_vars):
                if fv == self_name:
                    ctx.emit(f"{cl_var}.as.cl->env[{idx}] = {cl_var};")
                else:
                    ctx.emit(f"{cl_var}.as.cl->env[{idx}] = {ctx.locals_map[fv]};")
            _ = env_arr
        return cl_var

    def _emit_combine_closure(self, kind: str, left: A.AstNode, right: A.AstNode, ctx: _FnContext) -> str:
        lv = self._emit_expr(left, ctx)
        rv = self._emit_expr(right, ctx)
        fn_name = self._new_fn_name("fb" if kind == "~" else "comb")
        helper = "w_fallback" if kind == "~" else "w_combine_plus"
        self.fn_decls.append(f"static WRes {fn_name}(WVal *env, WVal arg);")
        self.fn_defs.append(
            f"static WRes {fn_name}(WVal *env, WVal arg) {{\n"
            f"    return {helper}(env[0], env[1], arg);\n"
            f"}}"
        )
        arr = ctx.tmp("cenv")
        cv = ctx.tmp("ccl")
        ctx.emit(f"WVal {arr}[2] = {{{lv}, {rv}}};")
        ctx.emit(f'WVal {cv} = w_closure_new({fn_name}, 2, {arr}, "{kind}");')
        return cv

    def _emit_alloc(self, arg_node: A.AstNode, lifetime_c: str, owner_expr: str, ctx: _FnContext) -> str:
        is_ptr = False
        has_init = False
        init_node: Optional[A.AstNode] = None

        # Two-arg form `new Nat 0` or `new Pointer(Nat) 10`
        if isinstance(arg_node, A.AstCall) and not _is_op(arg_node, OP_COMMA):
            fn = arg_node.funct()
            if _is_type_expr_node(fn, self.known_types):
                is_ptr = _is_pointer_type_ast(fn)
                has_init = True
                init_node = arg_node.param()
            elif _is_pointer_type_ast(arg_node):
                is_ptr = True
                has_init = False
            else:
                has_init = True
                init_node = arg_node
        elif _is_op(arg_node, OP_COMMA) or isinstance(arg_node, A.AstTuple):
            parts = _unpack_comma(arg_node)
            if len(parts) == 2 and _is_type_expr_node(parts[0], self.known_types):
                is_ptr = _is_pointer_type_ast(parts[0])
                has_init = True
                init_node = parts[1]
            else:
                has_init = True
                init_node = arg_node
        elif _is_type_expr_node(arg_node, self.known_types):
            is_ptr = _is_pointer_type_ast(arg_node)
            has_init = False
        else:
            has_init = True
            init_node = arg_node

        init_expr = self._emit_expr(init_node, ctx) if (has_init and init_node is not None) else "w_unit()"
        r = ctx.tmp("al")
        ctx.emit(
            f"WRes {r} = w_alloc({lifetime_c}, {owner_expr}, {'true' if has_init else 'false'}, {init_expr}, {'true' if is_ptr else 'false'}); "
            f"if (!{r}.ok) return {r};"
        )
        return f"{r}.val"

    def _emit_expr(self, node: A.AstNode, ctx: _FnContext, name_hint: str = "") -> str:
        # 1. Literals
        if isinstance(node, A.AstLiteral):
            raw = node.const
            if raw.startswith('"') and raw.endswith('"'):
                # Unescape Wombat string literal (preserving UTF-8!)
                val = _unescape_wombat_str(raw[1:-1])
                return f"w_str_new({_c_escape_str(val)}, {len(val.encode('utf-8'))})"
            if raw.startswith("."):
                return f"w_atom({_c_escape_str(raw)})"
            if re.fullmatch(r"[0-9]+", raw):
                return f"w_int({int(raw)}LL)"
            if re.fullmatch(r"[0-9]+\.[0-9]+", raw):
                return f"w_float({float(raw)!r})"
            return f"w_str_cstr({_c_escape_str(raw)})"

        # 2. Closure param `$` / `$in`
        if isinstance(node, A.AstClParam):
            return ctx.locals_map.get("$", "arg")

        # 3. Identifiers
        if isinstance(node, A.AstIdentifier):
            nm = node.identifier
            if nm == "unit" or nm == OP_UNIT:
                return "w_unit()"
            if nm == OP_EMPTY_LIST:
                return "w_list_empty()"
            if nm == "emptyMap":
                return "w_map_empty()"
            if nm == "emptyFinSet":
                return "w_finset_empty()"
            if nm in ("$Top", '{["⊤"]}'):
                return "w_unit()"
            if nm in ("$Bottom", '{["⊥"]}'):
                r = ctx.tmp("bot")
                ctx.emit(f'WRes {r} = w_fail("⊥"); return {r};')
                return "w_unit()"
            if nm in ctx.locals_map:
                return ctx.locals_map[nm]
            if nm in self.globals:
                return self.globals[nm]
            if nm in BUILTIN_C_CALLS:
                wfn = self._get_builtin_wrapper(nm)
                return f"w_closure_new({wfn}, 0, NULL, {_c_escape_str(nm)})"
            if nm in self.known_types:
                return f"w_type({_c_escape_str(nm)})"
            raise ValueError(f"wcodegen: unbound identifier '{nm}'")

        if isinstance(node, A.AstNewIdentifier):
            nm = node.identifier
            if nm in ctx.locals_map:
                return ctx.locals_map[nm]
            if nm in self.globals:
                return self.globals[nm]
            cvar = ctx.tmp(_c_ident(nm))
            ctx.emit(f"WVal {cvar} = w_unit();")
            ctx.locals_map[nm] = cvar
            return cvar

        if isinstance(node, A.AstUnderscoreId):
            return "w_unit()"

        # 4. Tuple
        if isinstance(node, A.AstTuple):
            if not node.members:
                return "w_unit()"
            vals = [self._emit_expr(m, ctx) for m in node.members]
            arr = ctx.tmp("ta")
            ctx.emit(f"WVal {arr}[{len(vals)}] = {{{', '.join(vals)}}};")
            return f"w_tuple_new({len(vals)}, {arr})"

        # 5. Semicolon block
        if isinstance(node, A.AstSemicolon):
            stmts = [s for s in node.stmts if not (isinstance(s, A.AstTuple) and not s.members)]
            if not stmts:
                return "w_unit()"
            last = "w_unit()"
            for s in stmts:
                last = self._emit_expr(s, ctx)
            return last

        # 6. Success target `| expr`
        if isinstance(node, A.AstSuccessTarget):
            v = self._emit_expr(node.expr, ctx)
            tv = ctx.tmp("st")
            ctx.emit(f"WVal {tv} = {v};")
            ctx.emit(f'if ({tv}.tag == W_BOOL && !{tv}.as.b) return w_fail("success target received Bool.false");')
            return tv

        # 7. Closure literal
        if isinstance(node, A.AstClosure):
            return self._emit_closure(node, ctx, name_hint=name_hint or "closure")

        # 8. Stream generator `{' ... }` / `{~' ... }`
        if isinstance(node, A.AstStreamGen):
            acc_r = ctx.tmp("sref")
            ctx.emit(f"WRes _sr_{acc_r} = w_alloc(W_LT_HEAP, 0, true, w_list_empty(), false); if (!_sr_{acc_r}.ok) return _sr_{acc_r};")
            ctx.emit(f"WVal {acc_r} = _sr_{acc_r}.val;")
            old_acc = ctx.yield_acc_var
            ctx.yield_acc_var = f"__REF__{acc_r}"
            self._emit_expr(node.expr, ctx)
            ctx.yield_acc_var = old_acc
            rd = ctx.tmp("srd")
            ctx.emit(f"WRes {rd} = w_read_ref({acc_r}); if (!{rd}.ok) return {rd};")
            return f"w_stream_from_list({rd}.val)"

        # 9. `for pat in iterable do body od`
        if isinstance(node, A.AstForLoop):
            it_v = self._emit_expr(node.stream_expr, ctx)
            body_cl = self._emit_for_body_closure(node, ctx, yield_acc_ref=ctx.yield_acc_var)
            fr = ctx.tmp("for")
            ctx.emit(f"WRes {fr} = w_for_each({it_v}, {body_cl}); if (!{fr}.ok) return {fr};")
            return f"{fr}.val"

        # 10. Equality / Binding `lhs = rhs`
        if isinstance(node, A.AstEqual):
            return self._emit_equal(node, ctx)

        # 11. Calls & Operators
        if isinstance(node, A.AstCall):
            return self._emit_call(node, ctx, name_hint=name_hint)

        raise ValueError(f"wcodegen: unsupported AST node {type(node).__name__}: {node}")

    def _emit_for_body_closure(self, node: A.AstForLoop, ctx: _FnContext, yield_acc_ref: Optional[str]) -> str:
        # Wrap `for` body as a closure taking the loop item
        if yield_acc_ref is not None and yield_acc_ref.startswith("__REF__"):
            ref_expr = yield_acc_ref[7:]
            fn_name = self._new_fn_name("for_body")
            bound: Set[str] = set()
            self._collect_pat_names(node.pattern, bound)
            free_vars: List[str] = []
            self._collect_free_vars(node.body, bound, ctx.locals_map, free_vars)
            sub_ctx = _FnContext(fn_name=fn_name)
            sub_ctx.owner_var = ctx.owner_var
            for idx, fv in enumerate(free_vars):
                sub_ctx.locals_map[fv] = f"env[{idx}]"
            y_idx = len(free_vars)
            sub_ctx.yield_acc_var = f"__REF__env[{y_idx}]"
            self._emit_pat_bind(node.pattern, "arg", sub_ctx)
            res = self._emit_expr(node.body, sub_ctx)
            sub_ctx.emit(f"return w_ok({res});")
            self.fn_decls.append(f"static WRes {fn_name}(WVal *env, WVal arg);")
            self.fn_defs.append("\n".join([f"static WRes {fn_name}(WVal *env, WVal arg) {{", "    (void)env; (void)arg;"] + sub_ctx.lines + ["}"]))
            cl_v = ctx.tmp("fcl")
            ctx.emit(f"WVal {cl_v} = w_closure_new_empty({fn_name}, {len(free_vars) + 1}, \"for_body\");")
            for idx, fv in enumerate(free_vars):
                ctx.emit(f"{cl_v}.as.cl->env[{idx}] = {ctx.locals_map[fv]};")
            ctx.emit(f"{cl_v}.as.cl->env[{y_idx}] = {ref_expr};")
            return cl_v

        fake_cl = A.AstClosure(expr=node.body, domain=node.pattern)
        return self._emit_closure(fake_cl, ctx, name_hint="for_body")

    def _emit_equal(self, node: A.AstEqual, ctx: _FnContext) -> str:
        # Fresh simple binding `` `x = rhs `` or `` `x : T = rhs ``
        bname = _binding_name(node)
        if bname is not None:
            if isinstance(node.rhs, A.AstClosure):
                if bname in self.globals and ctx.fn_name == "w_main":
                    cv = self._emit_closure(node.rhs, ctx, name_hint=bname)
                    ctx.emit(f"{self.globals[bname]} = {cv};")
                    return self.globals[bname]
                # Local recursive closure
                cvar = ctx.tmp(_c_ident(bname))
                ctx.locals_map[bname] = cvar
                cv = self._emit_closure(node.rhs, ctx, name_hint=bname, self_name=bname)
                ctx.emit(f"WVal {cvar} = {cv};")
                return cvar
            rhs_v = self._emit_expr(node.rhs, ctx, name_hint=bname)
            if bname in self.globals and ctx.fn_name == "w_main":
                ctx.emit(f"{self.globals[bname]} = {rhs_v};")
                return self.globals[bname]
            cvar = ctx.tmp(_c_ident(bname))
            ctx.emit(f"WVal {cvar} = {rhs_v}; (void){cvar};")
            ctx.locals_map[bname] = cvar
            return cvar

        # Tuple / list cons destructuring binding: `` (`a, `b) = rhs `` or `` [`h | `t] = rhs ``
        if _is_op(node.lhs, OP_COMMA) or isinstance(node.lhs, A.AstTuple) or _is_op(node.lhs, OP_LIST_CONS):
            rhs_v = self._emit_expr(node.rhs, ctx)
            rv = ctx.tmp("eqr")
            ctx.emit(f"WVal {rv} = {rhs_v};")
            self._emit_pat_bind(node.lhs, rv, ctx)
            return rv

        # Variant match on RHS: `$ = UnionName.tag `v` (or `x = UnionName.tag `v`)
        if (
            isinstance(node.rhs, A.AstCall)
            and isinstance(node.rhs.funct(), A.AstCall)
            and isinstance(node.rhs.funct().funct(), A.AstIdentifier)
            and node.rhs.funct().funct().identifier in self.union_tags
        ):
            lv = self._emit_expr(node.lhs, ctx)
            self._emit_pat_bind(node.rhs, lv, ctx)
            return lv

        # Value equality guard `lhs = rhs`
        lv = self._emit_expr(node.lhs, ctx)
        rv = self._emit_expr(node.rhs, ctx)
        er = ctx.tmp("eq")
        ctx.emit(f"WRes {er} = w_eq_or_fail({lv}, {rv}); if (!{er}.ok) return {er};")
        return f"{er}.val"

    def _emit_call(self, node: A.AstCall, ctx: _FnContext, name_hint: str = "") -> str:
        fn = node.funct()
        param = node.param()

        # 1. Special syntax: `new`, `local`, `static`
        if _is_op(node, OP_NEW):
            return self._emit_alloc(param, "W_LT_HEAP", "0", ctx)
        if _is_op(node, OP_LOCAL):
            return self._emit_alloc(param, "W_LT_LOCAL", ctx.owner_var, ctx)
        if _is_op(node, OP_STATIC):
            return self._emit_alloc(param, "W_LT_STATIC", "0", ctx)

        # 2. Assignment `:=`, `+:=`, `-:=`, `×:=`
        if _is_op(node, OP_ASSIGN):
            parts = _unpack_comma(param)
            lv = self._emit_expr(parts[0], ctx)
            rv = self._emit_expr(parts[1], ctx)
            r = ctx.tmp("wr")
            ctx.emit(f"WRes {r} = w_write_ref({lv}, {rv}); if (!{r}.ok) return {r};")
            return f"{r}.val"
        for op_id, sym in ((OP_ADD_ASSIGN, "+"), (OP_SUB_ASSIGN, "-"), (OP_MUL_ASSIGN, "*")):
            if _is_op(node, op_id):
                parts = _unpack_comma(param)
                lv = self._emit_expr(parts[0], ctx)
                rv = self._emit_expr(parts[1], ctx)
                r = ctx.tmp("cwr")
                ctx.emit(f'WRes {r} = w_compound_assign("{sym}", {lv}, {rv}); if (!{r}.ok) return {r};')
                return f"{r}.val"

        # 3. `@<Struct : f1 = v1; ...>` / `@⊤` / `@⊥`
        if _is_op(node, OP_AT):
            if isinstance(param, A.AstStructureType):
                tname = str(param.parent_expr) if param.parent_expr is not None else "Record"
                stmts = param.body.stmts if isinstance(param.body, A.AstSemicolon) else (param.body,)
                fnames: List[str] = []
                fvals: List[str] = []
                for st in stmts:
                    if isinstance(st, A.AstEqual):
                        if isinstance(st.lhs, (A.AstIdentifier, A.AstNewIdentifier)):
                            fnames.append(st.lhs.identifier)
                            fvals.append(self._emit_expr(st.rhs, ctx))
                na = ctx.tmp("sn")
                va = ctx.tmp("sv")
                if fnames:
                    ctx.emit(f"const char *{na}[{len(fnames)}] = {{{', '.join(_c_escape_str(n) for n in fnames)}}};")
                    ctx.emit(f"WVal {va}[{len(fvals)}] = {{{', '.join(fvals)}}};")
                    return f"w_struct_new({_c_escape_str(tname)}, {len(fnames)}, {na}, {va})"
                return f"w_struct_new({_c_escape_str(tname)}, 0, NULL, NULL)"
            if isinstance(param, A.AstIdentifier) and param.identifier in ("$Bottom", '{["⊥"]}'):
                r = ctx.tmp("bot")
                ctx.emit(f'WRes {r} = w_fail("@⊥"); return {r};')
                return "w_unit()"
            if isinstance(param, A.AstIdentifier) and param.identifier in ("$Top", '{["⊤"]}'):
                return "w_unit()"
            return self._emit_expr(param, ctx)

        # 4. Type constraint `x : T` -> evaluate `x` (compile-time checked by Python frontend)
        if _is_op(node, OP_SPECIFY_TYPE):
            if isinstance(param, A.AstTuple) and len(param.members) == 2:
                lhs_t = param.members[0]
                if isinstance(lhs_t, A.AstTuple) and len(lhs_t.members) == 1:
                    return self._emit_expr(lhs_t.members[0], ctx)

        # 5. Tuples & Lists
        if _is_op(node, OP_COMMA):
            parts = _unpack_comma(node)
            vals = [self._emit_expr(m, ctx) for m in parts]
            arr = ctx.tmp("ta")
            ctx.emit(f"WVal {arr}[{len(vals)}] = {{{', '.join(vals)}}};")
            return f"w_tuple_new({len(vals)}, {arr})"
        if _is_op(node, OP_ONE_TUPLE):
            v = self._emit_expr(param, ctx)
            arr = ctx.tmp("t1")
            ctx.emit(f"WVal {arr}[1] = {{{v}}};")
            return f"w_tuple_new(1, {arr})"
        if _is_op(node, OP_LIST_LIT):
            parts = list(param.members) if isinstance(param, A.AstTuple) else [param]
            vals = [self._emit_expr(m, ctx) for m in parts]
            arr = ctx.tmp("la")
            ctx.emit(f"WVal {arr}[{len(vals)}] = {{{', '.join(vals)}}};")
            return f"w_list_new({len(vals)}, {arr})"
        if _is_op(node, OP_LIST_CONS):
            parts = list(param.members) if isinstance(param, A.AstTuple) else []
            hv = self._emit_expr(parts[0], ctx)
            tv = self._emit_expr(parts[1], ctx)
            r = ctx.tmp("lc")
            ctx.emit(f"WRes {r} = w_list_cons({hv}, {tv}); if (!{r}.ok) return {r};")
            return f"{r}.val"

        # 6. Fallback `~` and Combine `+`
        if _is_fallback_op(node):
            parts = list(param.members) if isinstance(param, A.AstTuple) else []
            return self._emit_combine_closure("~", parts[0], parts[1], ctx)
        if _is_op(node, OP_ADD):
            parts = list(param.members) if isinstance(param, A.AstTuple) else []
            if isinstance(parts[0], A.AstClosure) or isinstance(parts[1], A.AstClosure):
                return self._emit_combine_closure("+", parts[0], parts[1], ctx)
            lv = self._emit_expr(parts[0], ctx)
            rv = self._emit_expr(parts[1], ctx)
            r = ctx.tmp("add")
            ctx.emit(f"WRes {r} = w_add({lv}, {rv}); if (!{r}.ok) return {r};")
            return f"{r}.val"
        for op_id, cfn in ((OP_SUB, "w_sub"), (OP_MUL, "w_mul"), (OP_DIV, "w_div"), (OP_POW, "w_pow")):
            if _is_op(node, op_id):
                parts = list(param.members) if isinstance(param, A.AstTuple) else []
                lv = self._emit_expr(parts[0], ctx)
                rv = self._emit_expr(parts[1], ctx)
                r = ctx.tmp("ar")
                ctx.emit(f"WRes {r} = {cfn}({lv}, {rv}); if (!{r}.ok) return {r};")
                return f"{r}.val"

        # 7. Approximate repeating arithmetic chains `a +' b -' c` / `a ×' b /' c`
        if _is_op(node, OP_APPROX_ADDSUB) or _is_op(node, OP_APPROX_MULDIV):
            ops_n, vals_n = param.members
            ops_m = list(ops_n.members) if isinstance(ops_n, A.AstTuple) else [ops_n]
            vals_m = list(vals_n.members) if isinstance(vals_n, A.AstTuple) else [vals_n]
            acc = self._emit_expr(vals_m[0], ctx)
            for op_n, val_n in zip(ops_m, vals_m[1:]):
                osym = op_n.const.strip('"') if isinstance(op_n, A.AstLiteral) else str(op_n)
                cfn = {"+'": "w_add", "-'": "w_sub", "×'": "w_mul", "/'": "w_div"}[osym]
                rv = self._emit_expr(val_n, ctx)
                r = ctx.tmp("ap")
                ctx.emit(f"WRes {r} = {cfn}({acc}, {rv}); if (!{r}.ok) return {r};")
                acc = f"{r}.val"
            return acc

        # 8. Pipe `x | f`
        if _is_op(node, OP_PIPE):
            parts = list(param.members) if isinstance(param, A.AstTuple) else []
            xv = self._emit_expr(parts[0], ctx)
            fv = self._emit_expr(parts[1], ctx)
            r = ctx.tmp("pipe")
            ctx.emit(f"WRes {r} = w_call({fv}, {xv}); if (!{r}.ok) return {r};")
            return f"{r}.val"

        # 9. Comparison chains (`<`, `<=`, `>`, `>=`, `≠` and `<?`, `==`, ...)
        if _is_op(node, OP_CMP_FAIL) or _is_op(node, OP_CMP_BOOL):
            as_bool = _is_op(node, OP_CMP_BOOL)
            ops_n, vals_n = param.members
            ops_m = list(ops_n.members) if isinstance(ops_n, A.AstTuple) else [ops_n]
            vals_m = list(vals_n.members) if isinstance(vals_n, A.AstTuple) else [vals_n]
            cvals = [self._emit_expr(v, ctx) for v in vals_m]
            if not as_bool:
                for i, op_n in enumerate(ops_m):
                    osym = op_n.const.strip('"') if isinstance(op_n, A.AstLiteral) else str(op_n)
                    r = ctx.tmp("cmp")
                    ctx.emit(f"WRes {r} = w_cmp_op({_c_escape_str(osym)}, {cvals[i]}, {cvals[i+1]}, false); if (!{r}.ok) return {r};")
                return cvals[0]
            res_b = ctx.tmp("cb")
            ctx.emit(f"bool {res_b} = true;")
            for i, op_n in enumerate(ops_m):
                osym = op_n.const.strip('"') if isinstance(op_n, A.AstLiteral) else str(op_n)
                r = ctx.tmp("cmp")
                ctx.emit(f"if ({res_b}) {{ WRes {r} = w_cmp_op({_c_escape_str(osym)}, {cvals[i]}, {cvals[i+1]}, true); if (!{r}.ok) return {r}; {res_b} = {r}.val.as.b; }}")
            return f"w_bool({res_b})"

        # 10. Membership `in` / `in?`
        if _is_op(node, OP_IN_FAIL) or _is_op(node, OP_IN_BOOL):
            parts = list(param.members) if isinstance(param, A.AstTuple) else []
            iv = self._emit_expr(parts[0], ctx)
            cv = self._emit_expr(parts[1], ctx)
            r = ctx.tmp("in")
            ctx.emit(f"WRes {r} = w_list_contains({cv}, {iv}); if (!{r}.ok) return {r};")
            if _is_op(node, OP_IN_FAIL):
                ctx.emit(f'if (!{r}.val.as.b) return w_fail("in check failed");')
                return iv
            return f"{r}.val"

        # 11. `yield(x)` / `yieldFrom(s)` inside stream generator
        if isinstance(fn, A.AstIdentifier) and fn.identifier == "yield":
            if ctx.yield_acc_var is None:
                ctx.emit('return w_fail("yield outside stream generator");')
                return "w_unit()"
            yv = self._emit_expr(param, ctx)
            if ctx.yield_acc_var.startswith("__REF__"):
                ref_e = ctx.yield_acc_var[7:]
                r1 = ctx.tmp("yr")
                r2 = ctx.tmp("ya")
                r3 = ctx.tmp("yw")
                ctx.emit(f"WRes {r1} = w_read_ref({ref_e}); if (!{r1}.ok) return {r1};")
                ctx.emit(f"WRes {r2} = w_list_append({r1}.val, {yv}); if (!{r2}.ok) return {r2};")
                ctx.emit(f"WRes {r3} = w_write_ref({ref_e}, {r2}.val); if (!{r3}.ok) return {r3};")
            else:
                r = ctx.tmp("ya")
                ctx.emit(f"WRes {r} = w_list_append({ctx.yield_acc_var}, {yv}); if (!{r}.ok) return {r};")
                ctx.emit(f"{ctx.yield_acc_var} = {r}.val;")
            return "w_unit()"

        if isinstance(fn, A.AstIdentifier) and fn.identifier == "yieldFrom":
            if ctx.yield_acc_var is None:
                ctx.emit('return w_fail("yieldFrom outside stream generator");')
                return "w_unit()"
            sv = self._emit_expr(param, ctx)
            rl = ctx.tmp("yfl")
            ctx.emit(f"WVal {rl} = {sv};")
            ctx.emit(f"if ({rl}.tag == W_STREAM) {{ WRes _tl = w_stream_to_list({rl}); if (!_tl.ok) return _tl; {rl} = _tl.val; }}")
            ref_e = ctx.yield_acc_var[7:]
            r1 = ctx.tmp("yfr")
            r2 = ctx.tmp("yfc")
            r3 = ctx.tmp("yfw")
            ctx.emit(f"WRes {r1} = w_read_ref({ref_e}); if (!{r1}.ok) return {r1};")
            ctx.emit(f"WRes {r2} = w_list_concat({r1}.val, {rl}); if (!{r2}.ok) return {r2};")
            ctx.emit(f"WRes {r3} = w_write_ref({ref_e}, {r2}.val); if (!{r3}.ok) return {r3};")
            return "w_unit()"

        # 12. `withRegion { `r : ... }` and `regionNew(r, ...)`
        if isinstance(fn, A.AstIdentifier) and fn.identifier == "withRegion":
            fv = self._emit_expr(param, ctx)
            r = ctx.tmp("reg")
            ctx.emit(f"WRes {r} = w_with_region({fv}, {ctx.owner_var}); if (!{r}.ok) return {r};")
            return f"{r}.val"

        if isinstance(fn, A.AstIdentifier) and fn.identifier == "regionNew":
            parts = _unpack_comma(param)
            rv = self._emit_expr(parts[0], ctx)
            if len(parts) == 3 and _is_type_expr_node(parts[1], self.known_types):
                is_p = _is_pointer_type_ast(parts[1])
                iv = self._emit_expr(parts[2], ctx)
                r = ctx.tmp("rn")
                ctx.emit(f"WRes {r} = w_region_new({rv}, true, {iv}, {'true' if is_p else 'false'}); if (!{r}.ok) return {r};")
                return f"{r}.val"
            if len(parts) == 2 and _is_type_expr_node(parts[1], self.known_types):
                is_p = _is_pointer_type_ast(parts[1])
                r = ctx.tmp("rn")
                ctx.emit(f"WRes {r} = w_region_new({rv}, false, w_unit(), {'true' if is_p else 'false'}); if (!{r}.ok) return {r};")
                return f"{r}.val"
            iv = self._emit_expr(parts[1], ctx)
            r = ctx.tmp("rn")
            ctx.emit(f"WRes {r} = w_region_new({rv}, true, {iv}, false); if (!{r}.ok) return {r};")
            return f"{r}.val"

        # 13. `Bool.true` / `Bool.false` and `DisjointUnion.tag(payload)`
        if isinstance(fn, A.AstIdentifier) and fn.identifier == "Bool" and isinstance(param, A.AstLiteral):
            if param.const == ".true":
                return "w_bool(true)"
            if param.const == ".false":
                return "w_bool(false)"
        if (
            isinstance(fn, A.AstCall)
            and isinstance(fn.funct(), A.AstIdentifier)
            and fn.funct().identifier in self.union_tags
            and isinstance(fn.param(), A.AstLiteral)
        ):
            uname = fn.funct().identifier
            tag = fn.param().const
            pv = self._emit_expr(param, ctx)
            return f"w_variant_new({_c_escape_str(uname)}, {_c_escape_str(tag)}, {pv})"

        # 14. Field / method access `obj .field`
        if isinstance(param, A.AstLiteral) and param.const.startswith("."):
            if isinstance(fn, A.AstIdentifier) and fn.identifier in self.union_tags:
                # First-class variant constructor `Union.tag`
                uname = fn.identifier
                tag = param.const
                vfn = self._new_fn_name(f"ctor_{uname}_{tag[1:]}")
                self.fn_decls.append(f"static WRes {vfn}(WVal *env, WVal arg);")
                self.fn_defs.append(
                    f"static WRes {vfn}(WVal *env, WVal arg) {{\n"
                    f"    (void)env;\n"
                    f"    return w_ok(w_variant_new({_c_escape_str(uname)}, {_c_escape_str(tag)}, arg));\n"
                    f"}}"
                )
                return f"w_closure_new({vfn}, 0, NULL, {_c_escape_str(uname + tag)})"
            ov = self._emit_expr(fn, ctx)
            r = ctx.tmp("fld")
            ctx.emit(f"WRes {r} = w_field_get({ov}, {_c_escape_str(param.const)}); if (!{r}.ok) return {r};")
            return f"{r}.val"

        # 15. Direct builtin function call (zero closure overhead!)
        if isinstance(fn, A.AstIdentifier) and fn.identifier in BUILTIN_C_CALLS and fn.identifier not in ctx.locals_map and fn.identifier not in self.globals:
            c_fn, arity = BUILTIN_C_CALLS[fn.identifier]
            parts = _unpack_comma(param)
            if arity == 1:
                a0 = self._emit_expr(param, ctx)
                if c_fn == "_builtin_is_alive":
                    return f"w_is_alive({a0})"
                r = ctx.tmp("bi")
                ctx.emit(f"WRes {r} = {c_fn}({a0}); if (!{r}.ok) return {r};")
                return f"{r}.val"
            if arity == 2 and len(parts) == 2:
                a0 = self._emit_expr(parts[0], ctx)
                a1 = self._emit_expr(parts[1], ctx)
                if c_fn == "_builtin_take_stream":
                    return f"w_stream_take_lazy({a0}, {a1})"
                r = ctx.tmp("bi")
                ctx.emit(f"WRes {r} = {c_fn}({a0}, {a1}); if (!{r}.ok) return {r};")
                return f"{r}.val"
            if arity == 3 and len(parts) == 3:
                a0 = self._emit_expr(parts[0], ctx)
                a1 = self._emit_expr(parts[1], ctx)
                a2 = self._emit_expr(parts[2], ctx)
                r = ctx.tmp("bi")
                ctx.emit(f"WRes {r} = {c_fn}({a0}, {a1}, {a2}); if (!{r}.ok) return {r};")
                return f"{r}.val"
            if c_fn == "_builtin_index_of":
                a0 = self._emit_expr(parts[0], ctx)
                a1 = self._emit_expr(parts[1], ctx)
                a2 = self._emit_expr(parts[2], ctx) if len(parts) == 3 else "w_int(0)"
                r = ctx.tmp("bi")
                ctx.emit(f"WRes {r} = w_str_index_of({a0}, {a1}, {a2}); if (!{r}.ok) return {r};")
                return f"{r}.val"

        # 16. Type constructor call used as value (e.g. `Pointer(Nat)` inside `r.new(Pointer(Nat), 10)`)
        if isinstance(fn, A.AstIdentifier) and fn.identifier in ("Pointer", "Assignable", "List", "Map", "FinSet", "Stream", "ActionStream"):
            return f"w_type({_c_escape_str(fn.identifier)})"

        # 17. General procedure call `fn(arg)`
        fv = self._emit_expr(fn, ctx)
        av = self._emit_expr(param, ctx)
        r = ctx.tmp("call")
        ctx.emit(f"WRes {r} = w_call({fv}, {av}); if (!{r}.ok) return {r};")
        return f"{r}.val"

    def emit_program(self, ast: A.AstClosure) -> str:
        """Emit complete standalone C99 source for parsed top-level `AstClosure`."""
        top_stmts = ast.expr.stmts if isinstance(ast.expr, A.AstSemicolon) else (ast.expr,)
        user_stmts: List[A.AstNode] = []
        for st in top_stmts:
            if self._is_bootstrap_stmt(st):
                continue
            if self._register_type_decl(st):
                continue
            user_stmts.append(st)

        # Pre-declare all top-level bindings as C globals so recursion & mutual recursion work!
        for st in user_stmts:
            bname = _binding_name(st)
            if bname is not None and bname not in self.globals:
                self.globals[bname] = f"g_{_c_ident(bname)}"

        main_ctx = _FnContext(fn_name="w_main")
        last_val = "w_unit()"
        for st in user_stmts:
            last_val = self._emit_expr(st, main_ctx)
        main_ctx.emit(f"return w_ok({last_val});")

        parts: List[str] = [
            "/* Generated by Wombat4 Stage-0 C99 Codegen (src/wcodegen.py) */",
            '#include "wombat_rt.h"',
            "#include <string.h>",
            "",
        ]
        if self.globals:
            parts.append("/* Top-level globals */")
            for gvar in self.globals.values():
                parts.append(f"static WVal {gvar};")
            parts.append("")
        if self.fn_decls:
            parts.append("/* Lifted procedure prototypes */")
            parts.extend(self.fn_decls)
            parts.append("")
        if self.fn_defs:
            parts.append("/* Lifted procedure definitions */")
            parts.extend(self.fn_defs)
            parts.append("")
        parts.append("static WRes w_main(void) {")
        parts.extend(main_ctx.lines)
        parts.append("}")
        parts.append("")
        parts.append("int main(int argc, char **argv) {")
        parts.append("    w_rt_init(argc, argv);")
        parts.append("    WRes r = w_main();")
        parts.append("    if (!r.ok) {")
        parts.append('        fprintf(stderr, "wombat error: %s\\n", r.err ? r.err : "failure");')
        parts.append("        return 1;")
        parts.append("    }")
        parts.append("    if (r.val.tag != W_UNIT) {")
        parts.append("        w_fprint_val(stdout, r.val);")
        parts.append("        fputc('\\n', stdout);")
        parts.append("    }")
        parts.append("    return 0;")
        parts.append("}")
        parts.append("")
        return "\n".join(parts)


def emit_c_from_file(path: str) -> str:
    ast = compiler.parse_file(path)
    return CCodegen().emit_program(ast)


def emit_c_from_source(code: str, include_wombat_wh: bool = True) -> str:
    wombat_wh = os.path.abspath(os.path.join(ROOT_DIR, "wlib", "wombat.wh"))
    prefix = f"%/include {wombat_wh}\n" if include_wombat_wh else ""
    with tempfile.NamedTemporaryFile("w", suffix=".w", delete=False, encoding="utf-8") as tf:
        tf.write(prefix + code)
        tmp_path = tf.name
    try:
        return emit_c_from_file(tmp_path)
    finally:
        os.unlink(tmp_path)


def build_c_binary(
    c_source: str,
    out_bin: str,
    cc: str = "cc",
    opt_flag: str = "-O2",
    strict_warnings: bool = True,
) -> Tuple[int, str, str]:
    """Compile generated C99 source with `runtime/wombat_rt.c` into native executable `out_bin`."""
    with tempfile.NamedTemporaryFile("w", suffix=".c", delete=False, encoding="utf-8") as tf:
        tf.write(c_source)
        c_path = tf.name
    try:
        cmd = [cc, "-std=c99", opt_flag, f"-I{RUNTIME_DIR}"]
        if strict_warnings:
            cmd.extend(["-Wall", "-Wextra"])
        cmd.extend([c_path, RUNTIME_C, "-lm", "-o", out_bin])
        cp = subprocess.run(cmd, capture_output=True, text=True, check=False)
        return cp.returncode, cp.stdout, cp.stderr
    finally:
        os.unlink(c_path)
