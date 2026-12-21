# wops.py -- Builtin Procedure Propagators & High-Level Runner for Wombat4
#
# Provides bidirectional / lattice-narrowing propagators for every `$builtin.*`
# operation referenced in `wlib/builtin.wh`:
#   - Arithmetic (`+`, `-`, `×`, `/`, `^`) with exact Fraction normalization
#     and forward + backward narrowing (enabling `Nat(`m+1)` and `f/k : Nat`).
#   - Procedure piping (`|`), commutative combine (`+`), fallback (`~`), and
#     backwards reversal (`⁻¹` / `.rev`).
#   - Comparisons: fail-or-left (`<`, `<=`, `>`, `>=`, `≠`), Bool (`==`, `=?`,
#     `<?`, `<=?`, `>?`, `>=?`, `≠?`), and Prop (`=%`, `<=%`, `>=%`, `<%`, `>%`, `≠%`).
#   - Type combinators (`*`, `=>`, `=>>`, `<=>>`, `<<=>>`, `//`, `Union`,
#     `Intersection`, `DisjointUnion`, `List`, `Tuple`, `@`).
#   - Convenience helpers `compile_and_run_file`, `compile_and_run_source`,
#     and `invoke_proc` (supporting compile-time, forward, and backward calls!).

from __future__ import annotations

import itertools
import math
import os
import re
import subprocess
import tempfile
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

import compiler
import wast as A
import wtype as T
import wengine as E
import wga as GA
import wsym as SYM
import woct_e7 as WOE


# ---------------------------------------------------------------------------
# Helpers for unpacking 2-tuple / n-tuple argument cells
# ---------------------------------------------------------------------------

def _split_pair(eng: E.Engine, scope: E.Scope, arg_cell: E.Cell, name_l: str = "L", name_r: str = "R") -> Tuple[E.Cell, E.Cell]:
    """Create two child cells `(lc, rc)` bidirectionally wired to `arg_cell` as a 2-tuple."""
    lc = eng.new_cell(name_l)
    rc = eng.new_cell(name_r)
    eng.spawn(E.TupleProp(eng.next_prop_id(), scope, (lc, rc), arg_cell), [lc, rc, arg_cell])
    return lc, rc


def _deref_val(eng: E.Engine, scope: E.Scope, t: T.WType) -> T.WType:
    """Implicit Algol 68 dereferencing (`Assignable(X) convertsTo X`) for value-consuming ops."""
    if isinstance(t, T.AssignableRefType):
        val = eng.read_ref(t, scope)
        if val is None:
            if not scope.is_failed():
                eng.fail_scope(scope, f"read of uninitialized Assignable {t.display()}")
            return T.EMPTY
        return val if isinstance(val, T.WType) else getattr(val, "abstract_type", T.ANY)
    return t


def _check_not_approx_in_exact_op(eng: E.Engine, scope: E.Scope, op_sym: str, *types: T.WType) -> bool:
    """Reject Float64, Interval, and Dist in exact Monoid/Ring ops (`+`, `-`, `×`, `/`)."""
    for t in types:
        if t in (T.FLOAT64, T.FINITE_FLOAT64) or (isinstance(t, T.SingletonType) and t.base in (T.FLOAT64, T.FINITE_FLOAT64)):
            eng.fail_scope(
                scope,
                f"Float64 does not support exact '{op_sym}' (not associative); use approximate \"{op_sym}'\" instead",
            )
            return True
        if t is T.INTERVAL or isinstance(t, T.IntervalValueType):
            eng.fail_scope(
                scope,
                f"Interval does not support exact '{op_sym}'; use outward-rounded \"{op_sym}'\" instead",
            )
            return True
        if isinstance(t, (T.DistType, T.DistValueType)):
            eng.fail_scope(
                scope,
                f"Dist does not support naive '{op_sym}' (marginal distributions omit correlation); "
                f"use Dist.pushforward on a shared RV or explicit Dist.convolveAdd",
            )
            return True
    return False


def _coerce_numeric(t: T.WType) -> Optional[T.WType]:
    """If `t` is a numeric type/singleton or numeric ConstantType, return normalized numeric WType."""
    if isinstance(t, T.ConstantType):
        parsed = T.parse_constant(T.REAL, t.raw)
        return None if parsed is T.EMPTY else parsed
    if isinstance(t, T.SingletonType) and t.base in (T.NAT, T.INT, T.RATIONAL, T.REAL):
        return t
    if t in (T.NAT, T.INT, T.RATIONAL, T.REAL):
        return t
    if isinstance(t, T.FiniteSetType) and t.base in (T.NAT, T.INT, T.RATIONAL, T.REAL):
        return t
    if isinstance(t, T.SubsetType) and t.base in (T.NAT, T.INT, T.RATIONAL, T.REAL):
        return t.base
    return None


def _coerce_string(t: T.WType) -> Optional[T.WType]:
    if isinstance(t, T.ConstantType):
        parsed = T.parse_constant(T.STRING, t.raw)
        return None if parsed is T.EMPTY else parsed
    if t is T.STRING or (isinstance(t, T.SingletonType) and t.base is T.STRING):
        return t
    return None


def _num_val(t: Optional[T.WType]) -> Optional[Any]:
    if isinstance(t, T.SingletonType) and t.base in (T.NAT, T.INT, T.RATIONAL, T.REAL):
        return t.value
    return None


def _is_callable_type(t: T.WType) -> bool:
    return isinstance(t, (T.ProcValueType, T.ArrowType))


# ---------------------------------------------------------------------------
# Arithmetic & Combine Propagators (`+`, `-`, `×`, `/`, `^`, `~`)
# ---------------------------------------------------------------------------

def _wire_add_or_combine(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    lc, rc = _split_pair(eng, scope, arg_c, "addL", "addR")

    class _AddOrCombineProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            raw_l = e.read(lc, self.scope)
            raw_r = e.read(rc, self.scope)
            tl = _deref_val(e, self.scope, raw_l)
            tr = _deref_val(e, self.scope, raw_r)
            if self.scope.is_failed():
                self.done = True
                return
            if _check_not_approx_in_exact_op(e, self.scope, "+", tl, tr):
                self.done = True
                return
            to = e.read(res_c, self.scope)

            # 1. Procedure combine (`f + g`)
            if _is_callable_type(tl) and _is_callable_type(tr):
                dom = T.join(
                    tl.arrow.domain if isinstance(tl, T.ProcValueType) else tl.domain,
                    tr.arrow.domain if isinstance(tr, T.ProcValueType) else tr.domain,
                )
                cod = T.join(
                    tl.arrow.codomain if isinstance(tl, T.ProcValueType) else tl.codomain,
                    tr.arrow.codomain if isinstance(tr, T.ProcValueType) else tr.codomain,
                )
                comb = T.ProcValueType(
                    T.ArrowType(dom, cod, "=>"),
                    E.CombinedProcImpl(tl, tr, "+"),
                    "combine(+)",
                )
                e.narrow(res_c, comb, self.scope, "proc+")
                self.done = True
                return

            # 1b. Structural combine (`s1 + s2`, e.g. `Nat.addMonoid + String.addMonoid`)
            if isinstance(tl, T.StructureValueType) and isinstance(tr, T.StructureValueType):
                comb_s = E.combine_structure_values(tl, tr)
                if comb_s is None:
                    e.fail_scope(
                        self.scope,
                        f"cannot combine incompatible structures {tl.display()} and {tr.display()}",
                    )
                else:
                    e.narrow(res_c, comb_s, self.scope, "struct+")
                self.done = True
                return

            # 2. String concatenation
            sl = _coerce_string(tl)
            sr = _coerce_string(tr)
            if (sl is not None and (sr is not None or tr is T.ANY)) and (
                tl is T.STRING or (isinstance(tl, T.SingletonType) and tl.base is T.STRING)
                or tr is T.STRING or (isinstance(tr, T.SingletonType) and tr.base is T.STRING)
                or to is T.STRING or (isinstance(to, T.SingletonType) and to.base is T.STRING)
            ):
                if sl is not None and not isinstance(raw_l, T.AssignableRefType):
                    e.narrow(lc, sl, self.scope, "str+L")
                if sr is not None and not isinstance(raw_r, T.AssignableRefType):
                    e.narrow(rc, sr, self.scope, "str+R")
                e.narrow(res_c, T.STRING, self.scope, "str+")
                if isinstance(sl, T.SingletonType) and isinstance(sr, T.SingletonType):
                    e.narrow(res_c, T.SingletonType(T.STRING, sl.value + sr.value), self.scope, "str+val")
                    self.done = True
                return

            # 3. Numeric addition (forward AND backward!)
            nl = _coerce_numeric(tl)
            nr = _coerce_numeric(tr)
            no = _coerce_numeric(to)
            if nl is not None or nr is not None or no is not None:
                vl, vr, vo = _num_val(nl), _num_val(nr), _num_val(no)
                # Forward: concrete
                if vl is not None and vr is not None:
                    if isinstance(tl, T.ConstantType) and nl is not None:
                        e.narrow(lc, nl, self.scope, "num+litL")
                    if isinstance(tr, T.ConstantType) and nr is not None:
                        e.narrow(rc, nr, self.scope, "num+litR")
                    ans = T.make_number_singleton(vl + vr)
                    e.narrow(res_c, ans, self.scope, "num+fwd")
                    self.done = True
                    return
                # Backward: out - r -> l  (powers `Nat(`m+1)`!)
                if vo is not None and vr is not None:
                    ans = T.make_number_singleton(vo - vr)
                    e.narrow(lc, ans, self.scope, "num+bwdL")
                    self.done = True
                    return
                # Backward: out - l -> r
                if vo is not None and vl is not None:
                    ans = T.make_number_singleton(vo - vl)
                    e.narrow(rc, ans, self.scope, "num+bwdR")
                    self.done = True
                    return
                # Forward: abstract type inference (e.g. Real + Real -> Real, Nat + Nat -> Nat)
                if nl is not None and nr is not None:
                    bl = nl.base if isinstance(nl, T.SingletonType) else nl
                    br = nr.base if isinstance(nr, T.SingletonType) else nr
                    if bl in (T.NAT, T.INT, T.RATIONAL, T.REAL) and br in (T.NAT, T.INT, T.RATIONAL, T.REAL):
                        e.narrow(res_c, T.join(bl, br), self.scope, "num+type")

    eng.spawn(_AddOrCombineProp(eng.next_prop_id(), scope, "AddOrCombine"), [lc, rc, res_c])


def _wire_fallback_combine(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    lc, rc = _split_pair(eng, scope, arg_c, "fbL", "fbR")

    class _FallbackProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tl = e.read(lc, self.scope)
            tr = e.read(rc, self.scope)
            if _is_callable_type(tl) and _is_callable_type(tr):
                dom = T.join(
                    tl.arrow.domain if isinstance(tl, T.ProcValueType) else tl.domain,
                    tr.arrow.domain if isinstance(tr, T.ProcValueType) else tr.domain,
                )
                cod = T.join(
                    tl.arrow.codomain if isinstance(tl, T.ProcValueType) else tl.codomain,
                    tr.arrow.codomain if isinstance(tr, T.ProcValueType) else tr.codomain,
                )
                comb = T.ProcValueType(
                    T.ArrowType(dom, cod, "=>"),
                    E.CombinedProcImpl(tl, tr, "~"),
                    "combine(~)",
                )
                e.narrow(res_c, comb, self.scope, "proc~")
                self.done = True

    eng.spawn(_FallbackProp(eng.next_prop_id(), scope, "FallbackCombine"), [lc, rc, res_c])


def _wire_subtract(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    lc, rc = _split_pair(eng, scope, arg_c, "subL", "subR")

    class _SubProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tl = _deref_val(e, self.scope, e.read(lc, self.scope))
            tr = _deref_val(e, self.scope, e.read(rc, self.scope))
            if self.scope.is_failed() or _check_not_approx_in_exact_op(e, self.scope, "-", tl, tr):
                self.done = True
                return
            nl = _coerce_numeric(tl)
            nr = _coerce_numeric(tr)
            no = _coerce_numeric(e.read(res_c, self.scope))
            vl, vr, vo = _num_val(nl), _num_val(nr), _num_val(no)
            if vl is not None and vr is not None:
                if isinstance(tl, T.ConstantType) and nl is not None:
                    e.narrow(lc, nl, self.scope, "sub-litL")
                if isinstance(tr, T.ConstantType) and nr is not None:
                    e.narrow(rc, nr, self.scope, "sub-litR")
                e.narrow(res_c, T.make_number_singleton(vl - vr), self.scope, "sub-fwd")
                self.done = True
                return
            if vo is not None and vr is not None:
                e.narrow(lc, T.make_number_singleton(vo + vr), self.scope, "sub-bwdL")
                self.done = True
                return
            if vo is not None and vl is not None:
                e.narrow(rc, T.make_number_singleton(vl - vo), self.scope, "sub-bwdR")
                self.done = True
                return
            if nl is not None and nr is not None:
                bl = nl.base if isinstance(nl, T.SingletonType) else nl
                br = nr.base if isinstance(nr, T.SingletonType) else nr
                out_t = T.join(bl, br)
                if out_t is T.NAT:
                    out_t = T.INT
                e.narrow(res_c, out_t, self.scope, "sub-type")

    eng.spawn(_SubProp(eng.next_prop_id(), scope, "Subtract"), [lc, rc, res_c])


def _wire_multiply(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    lc, rc = _split_pair(eng, scope, arg_c, "mulL", "mulR")

    class _MulProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tl = _deref_val(e, self.scope, e.read(lc, self.scope))
            tr = _deref_val(e, self.scope, e.read(rc, self.scope))
            if self.scope.is_failed() or _check_not_approx_in_exact_op(e, self.scope, "×", tl, tr):
                self.done = True
                return
            nl = _coerce_numeric(tl)
            nr = _coerce_numeric(tr)
            no = _coerce_numeric(e.read(res_c, self.scope))
            vl, vr, vo = _num_val(nl), _num_val(nr), _num_val(no)
            if vl is not None and vr is not None:
                e.narrow(res_c, T.make_number_singleton(vl * vr), self.scope, "mul-fwd")
                self.done = True
                return
            if vo is not None and vr is not None and vr != 0:
                e.narrow(lc, T.make_number_singleton(Fraction(vo, vr)), self.scope, "mul-bwdL")
                self.done = True
                return
            if vo is not None and vl is not None and vl != 0:
                e.narrow(rc, T.make_number_singleton(Fraction(vo, vl)), self.scope, "mul-bwdR")
                self.done = True
                return
            if nl is not None and nr is not None:
                bl = nl.base if isinstance(nl, T.SingletonType) else nl
                br = nr.base if isinstance(nr, T.SingletonType) else nr
                e.narrow(res_c, T.join(bl, br), self.scope, "mul-type")

    eng.spawn(_MulProp(eng.next_prop_id(), scope, "Multiply"), [lc, rc, res_c])


def _wire_divide(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    lc, rc = _split_pair(eng, scope, arg_c, "divL", "divR")

    class _DivProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tl = _deref_val(e, self.scope, e.read(lc, self.scope))
            tr = _deref_val(e, self.scope, e.read(rc, self.scope))
            if self.scope.is_failed() or _check_not_approx_in_exact_op(e, self.scope, "/", tl, tr):
                self.done = True
                return
            nl = _coerce_numeric(tl)
            nr = _coerce_numeric(tr)
            no = _coerce_numeric(e.read(res_c, self.scope))
            vl, vr, vo = _num_val(nl), _num_val(nr), _num_val(no)
            if vl is not None and vr is not None:
                if vr == 0:
                    e.fail_scope(self.scope, "division by zero")
                    self.done = True
                    return
                e.narrow(res_c, T.make_number_singleton(Fraction(vl, vr)), self.scope, "div-fwd")
                self.done = True
                return
            if vo is not None and vr is not None and vr != 0:
                e.narrow(lc, T.make_number_singleton(vo * vr), self.scope, "div-bwdL")
                self.done = True
                return
            if nl is not None and nr is not None:
                bl = nl.base if isinstance(nl, T.SingletonType) else nl
                br = nr.base if isinstance(nr, T.SingletonType) else nr
                out_t = T.join(T.RATIONAL, T.join(bl, br))
                e.narrow(res_c, out_t, self.scope, "div-type")

    eng.spawn(_DivProp(eng.next_prop_id(), scope, "Divide"), [lc, rc, res_c])


def _wire_exponent(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    lc, rc = _split_pair(eng, scope, arg_c, "powL", "powR")

    class _PowProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            nl = _coerce_numeric(_deref_val(e, self.scope, e.read(lc, self.scope)))
            nr = _coerce_numeric(_deref_val(e, self.scope, e.read(rc, self.scope)))
            if self.scope.is_failed():
                self.done = True
                return
            vl, vr = _num_val(nl), _num_val(nr)
            if vl is not None and vr is not None and isinstance(vr, int):
                if vr < 0 and vl == 0:
                    e.fail_scope(self.scope, "0 to negative power")
                    self.done = True
                    return
                val = Fraction(vl) ** vr if vr < 0 else vl ** vr
                e.narrow(res_c, T.make_number_singleton(val), self.scope, "pow-fwd")
                self.done = True

    eng.spawn(_PowProp(eng.next_prop_id(), scope, "Exponent"), [lc, rc, res_c])


# ---------------------------------------------------------------------------
# Piping (`x | f`), Reversal (`f⁻¹`), Type Specification (`x : T`), `@S`
# ---------------------------------------------------------------------------

def _wire_pipe(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    xc, fc = _split_pair(eng, scope, arg_c, "pipeX", "pipeF")
    eng.spawn(E.CallProp(eng.next_prop_id(), scope, fc, xc, res_c, rev), [fc, xc, res_c])


def _wire_embed_rev(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _RevProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            ft = e.read(arg_c, self.scope)
            if isinstance(ft, T.ProcValueType):
                rev_arrow = T.ArrowType(ft.arrow.codomain, ft.arrow.domain, "=>")
                e.narrow(
                    res_c,
                    T.ProcValueType(rev_arrow, E.ReversedProcImpl(ft), f"{ft.name}⁻¹"),
                    self.scope,
                    "rev",
                )
                self.done = True

    eng.spawn(_RevProp(eng.next_prop_id(), scope, "EmbedRev"), [arg_c, res_c])


def _wire_specify_type(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    lhs_c, type_c = _split_pair(eng, scope, arg_c, "specVal", "specType")

    class _SpecifyProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tv = e.read(type_c, self.scope)
            if tv is T.ANY:
                return
            if isinstance(tv, T.SymbolicType):
                lv = e.read(lhs_c, self.scope)
                if isinstance(lv, T.TupleType) and len(lv.members) == 1:
                    e.narrow(res_c, lv.members[0], self.scope, "spec-sym")
                else:
                    e.narrow(res_c, lv, self.scope, "spec-sym")
                return
            target = tv.target if isinstance(tv, T.TypeValueType) else tv
            lv = e.read(lhs_c, self.scope)
            # `lhs_c` is a 1-tuple (or multi-tuple from `:,`)
            if isinstance(lv, T.TupleType):
                if e.ref_elem_types and any(m is T.ANY for m in lv.members):
                    return  # Wait for potential Assignable handle before narrowing lhs_c!
                narrowed_members: List[T.WType] = []
                any_deref = False
                for m in lv.members:
                    if isinstance(m, T.AssignableRefType) and not isinstance(target, (T.AssignableType, T.AssignableRefType)):
                        dm = _deref_val(e, self.scope, m)
                        if self.scope.is_failed():
                            self.done = True
                            return
                        nm = T.meet(dm, target)
                        any_deref = True
                    else:
                        nm = T.meet(m, target)
                    if nm is T.EMPTY:
                        e.fail_scope(self.scope, f"type constraint failed: {m.display()} : {target.display()}")
                        self.done = True
                        return
                    narrowed_members.append(nm)
                if not any_deref:
                    e.narrow(lhs_c, T.make_tuple_type(narrowed_members), self.scope, "spec-lhs")
                if narrowed_members:
                    e.narrow(res_c, narrowed_members[-1], self.scope, "spec-res")
                if all(T.is_singleton(m) for m in narrowed_members):
                    self.done = True
            elif lv is not T.ANY:
                if isinstance(lv, T.AssignableRefType) and not isinstance(target, (T.AssignableType, T.AssignableRefType)):
                    dlv = _deref_val(e, self.scope, lv)
                    if self.scope.is_failed():
                        self.done = True
                        return
                    nm = T.meet(dlv, target)
                    if nm is T.EMPTY:
                        e.fail_scope(self.scope, f"type constraint failed: {dlv.display()} : {target.display()}")
                        self.done = True
                        return
                    e.narrow(res_c, nm, self.scope, "spec-deref-res")
                    if T.is_singleton(nm):
                        self.done = True
                else:
                    nm = T.meet(lv, target)
                    if nm is T.EMPTY:
                        e.fail_scope(self.scope, f"type constraint failed: {lv.display()} : {target.display()}")
                        self.done = True
                        return
                    e.narrow(lhs_c, nm, self.scope, "spec-lhs")
                    e.narrow(res_c, nm, self.scope, "spec-res")
                    if T.is_singleton(nm):
                        self.done = True

    eng.spawn(_SpecifyProp(eng.next_prop_id(), scope, "SpecifyType"), [lhs_c, type_c, res_c])


def _wire_at(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """Singleton extraction `@T`: extracts the unique value of a singleton type or structure."""

    class _AtProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            at = e.read(arg_c, self.scope)
            if at is T.ANY:
                return
            target = at.target if isinstance(at, T.TypeValueType) else at
            if target is T.EMPTY or target is T.BOTTOM_PROP:
                e.fail_scope(self.scope, f"@{target.display()} has no inhabitant")
                self.done = True
                return
            if target is T.TOP_PROP:
                e.narrow(res_c, T.SingletonType(T.TOP_PROP, True), self.scope, "@⊤")
                self.done = True
                return
            if target is T.UNIT:
                e.narrow(res_c, T.UNIT, self.scope, "@Unit")
                self.done = True
                return
            if isinstance(target, T.SingletonType):
                e.narrow(res_c, target, self.scope, "@singleton")
                self.done = True
                return
            if isinstance(target, T.StructureType):
                # Narrow output immediately with the StructureType (outer-inwards!)
                e.narrow(res_c, target, self.scope, "@struct-type")
                if self.scope.is_failed():
                    self.done = True
                    return
                # If all fields are concrete singletons (or symbolic/Prop proofs), instantiate StructureValueType!
                if all(
                    T.is_singleton(ft) or isinstance(ft, T.SymbolicType) or ft is T.PROP
                    for _, ft in target.fields
                ):
                    sv = T.StructureValueType(target, target.fields)
                    e.narrow(res_c, sv, self.scope, "@struct-val")
                    self.done = True
                return
            if isinstance(target, T.SymbolicType):
                e.narrow(res_c, T.SymbolicType(f"@{target.name}"), self.scope, "@sym")
                self.done = True

    eng.spawn(_AtProp(eng.next_prop_id(), scope, "At"), [arg_c, res_c])


# ---------------------------------------------------------------------------
# Type Constructors: `*`, Arrows (`=>`, `=>>`, `<=>>`, ...), `//`, `Union`, `Intersection`
# ---------------------------------------------------------------------------

def _wire_product(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _ProductProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            at = e.read(arg_c, self.scope)
            if isinstance(at, T.TupleType):
                members: List[T.WType] = []
                for m in at.members:
                    if m is T.ANY:
                        return
                    members.append(m.target if isinstance(m, T.TypeValueType) else m)
                e.narrow(res_c, T.TypeValueType(T.make_tuple_type(members)), self.scope, "product")
                self.done = True

    eng.spawn(_ProductProp(eng.next_prop_id(), scope, "Product"), [arg_c, res_c])


def _make_arrow_wire(kind: str):
    def _wire(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        dc, cc = _split_pair(eng, scope, arg_c, "dom", "cod")

        class _ArrowProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                dt = e.read(dc, self.scope)
                ct = e.read(cc, self.scope)
                if dt is T.ANY or ct is T.ANY:
                    return
                dom = dt.target if isinstance(dt, T.TypeValueType) else dt
                cod = ct.target if isinstance(ct, T.TypeValueType) else ct
                e.narrow(res_c, T.TypeValueType(T.ArrowType(dom, cod, kind)), self.scope, f"arrow({kind})")
                self.done = True

        eng.spawn(_ArrowProp(eng.next_prop_id(), scope, f"Arrow({kind})"), [dc, cc, res_c])

    return _wire


def _wire_subset_type(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`T // [v1, v2]` -> FiniteSetType/SingletonType; `T // P` -> SubsetType(T, P)."""
    base_c, spec_c = _split_pair(eng, scope, arg_c, "subBase", "subSpec")

    class _SubsetTypeProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            bt = e.read(base_c, self.scope)
            st = e.read(spec_c, self.scope)
            if bt is T.ANY or st is T.ANY:
                return
            base = bt.target if isinstance(bt, T.TypeValueType) else bt
            # Finite list of values: `Nat // [0, 1]` or `Nat // [42]`
            if isinstance(st, T.SingletonType) and isinstance(st.base, T.ListType):
                vals: List[Any] = []
                for elem in st.value:
                    narrowed = T.meet(elem, base)
                    if narrowed is T.EMPTY:
                        e.fail_scope(self.scope, f"element {elem} not in {base.display()}")
                        self.done = True
                        return
                    if isinstance(narrowed, T.SingletonType):
                        vals.append(narrowed.value)
                    else:
                        return  # Wait for element to narrow
                fset = T.make_finite_set(base, vals)
                e.narrow(res_c, T.TypeValueType(fset), self.scope, "subset-finite")
                self.done = True
                return
            # Predicate closure: `Real // { : $ >=% 0 }`
            if isinstance(st, T.ProcValueType):
                sub = T.SubsetType(base, st, label=st.name)
                e.narrow(res_c, T.TypeValueType(sub), self.scope, "subset-pred")
                self.done = True
                return

    eng.spawn(_SubsetTypeProp(eng.next_prop_id(), scope, "SubsetType"), [base_c, spec_c, res_c])


def _wire_union_infix(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    lc, rc = _split_pair(eng, scope, arg_c, "unionL", "unionR")

    class _UnionProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            lt = e.read(lc, self.scope)
            rt = e.read(rc, self.scope)
            if lt is T.ANY or rt is T.ANY:
                return
            a = lt.target if isinstance(lt, T.TypeValueType) else lt
            b = rt.target if isinstance(rt, T.TypeValueType) else rt
            e.narrow(res_c, T.TypeValueType(T.join(a, b)), self.scope, "union")
            self.done = True

    eng.spawn(_UnionProp(eng.next_prop_id(), scope, "Union"), [lc, rc, res_c])


def _wire_inter_infix(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    lc, rc = _split_pair(eng, scope, arg_c, "interL", "interR")

    class _InterProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            lt = e.read(lc, self.scope)
            rt = e.read(rc, self.scope)
            if lt is T.ANY or rt is T.ANY:
                return
            a = lt.target if isinstance(lt, T.TypeValueType) else lt
            b = rt.target if isinstance(rt, T.TypeValueType) else rt
            e.narrow(res_c, T.TypeValueType(T.meet(a, b)), self.scope, "inter")
            self.done = True

    eng.spawn(_InterProp(eng.next_prop_id(), scope, "Intersection"), [lc, rc, res_c])


def _wire_new_type(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`$builtin.NewType`:
      - `NewType @< NewTypeData : Spec = S; Unique = u >` defines a rigid NewType whose `.$spec` is `S`.
      - `NewType < Base.$spec : derived... >` creates an extended spec wrapper for `isEqual`.
    """

    class _NewTypeProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            at = e.read(arg_c, self.scope)
            if at is T.ANY:
                return
            spec_struct: Optional[T.StructureType] = None
            if isinstance(at, T.StructureValueType):
                sp = at.get_field("Spec")
                if sp is T.STRUCTURE_TYPE_KIND or sp is T.ANY:
                    return  # Wait for `Spec = ...` to narrow!
                if isinstance(sp, T.TypeValueType) and isinstance(sp.target, T.StructureType):
                    spec_struct = sp.target
                elif isinstance(sp, T.StructureType):
                    spec_struct = sp
            elif isinstance(at, T.StructureType):
                sp = at.get_field("Spec")
                if sp is not None:
                    # This is a NewTypeData structure: wait until `Spec` narrows to a concrete StructureType!
                    if sp is T.STRUCTURE_TYPE_KIND or sp is T.ANY:
                        return
                    if isinstance(sp, T.TypeValueType) and isinstance(sp.target, T.StructureType):
                        spec_struct = sp.target
                    elif isinstance(sp, T.StructureType):
                        spec_struct = sp
                    else:
                        return
                else:
                    spec_struct = at
            elif isinstance(at, T.TypeValueType) and isinstance(at.target, T.StructureType):
                spec_struct = at.target
            else:
                return

            if spec_struct is None:
                return

            existing = e.read(res_c, self.scope)
            if isinstance(existing, T.TypeValueType) and not isinstance(existing.target, T.SymbolicType):
                target_type = existing.target
            else:
                # Fresh nominal NewType backed by spec_struct
                target_type = spec_struct
                e.narrow(res_c, T.TypeValueType(target_type), self.scope, "NewType")

            # Attach `.$spec` property onto target_type (substituting primitive carrier & existing ops!)
            bound_spec = spec_struct
            if isinstance(target_type, T.PrimType) and spec_struct.base_field is not None:
                fd = spec_struct.field_dict()
                fd[spec_struct.base_field] = T.TypeValueType(target_type)
                for fname in list(fd.keys()):
                    prop = e.lookup_type_property(target_type, f".{fname}")
                    if prop is not None:
                        fd[fname] = prop
                bound_spec = spec_struct.with_fields(fd)

            e.register_type_property(target_type, ".$spec", T.TypeValueType(bound_spec))
            # Expose all spec fields (e.g. `Nat.induct`, `Nat.succNotZero`) on `target_type`
            for fname, fval in bound_spec.fields:
                if fname != bound_spec.base_field and e.lookup_type_property(target_type, f".{fname}") is None:
                    e.register_type_property(target_type, f".{fname}", fval)
            self.done = True

    eng.spawn(_NewTypeProp(eng.next_prop_id(), scope, "NewType"), [arg_c, res_c])


def _wire_is_equal(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`$builtin.isEqual`: `A isEqual B` merges derived properties of `B` onto `A`."""
    lc, rc = _split_pair(eng, scope, arg_c, "eqL", "eqR")

    class _IsEqualProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            lt = e.read(lc, self.scope)
            rt = e.read(rc, self.scope)
            if lt is T.ANY or rt is T.ANY:
                return
            a = lt.target if isinstance(lt, T.TypeValueType) else lt
            b = rt.target if isinstance(rt, T.TypeValueType) else rt
            b_spec: Optional[T.StructureType] = None
            if isinstance(b, T.StructureType):
                b_spec = b
            else:
                sp = e.lookup_type_property(b, ".$spec")
                if isinstance(sp, T.TypeValueType) and isinstance(sp.target, T.StructureType):
                    b_spec = sp.target
            if b_spec is not None:
                for fname, fval in b_spec.fields:
                    if e.lookup_type_property(a, f".{fname}") is None:
                        e.register_type_property(a, f".{fname}", fval)
            e.narrow(res_c, T.TOP_PROP, self.scope, "isEqual")
            self.done = True

    eng.spawn(_IsEqualProp(eng.next_prop_id(), scope, "isEqual"), [lc, rc, res_c])


def _wire_converts_to(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`$builtin.convertsTo`: `A convertsTo B by f` registers a Universal Conversion Rule."""
    c_a = eng.new_cell("convA")
    c_b = eng.new_cell("convB")
    c_f = eng.new_cell("convF")
    eng.spawn(E.TupleProp(eng.next_prop_id(), scope, (c_a, c_b, c_f), arg_c), [c_a, c_b, c_f, arg_c])

    class _ConvertsToProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            ta = e.read(c_a, self.scope)
            tb = e.read(c_b, self.scope)
            tf = e.read(c_f, self.scope)
            if ta is T.ANY or tb is T.ANY or tf is T.ANY:
                return
            src = ta.target if isinstance(ta, T.TypeValueType) else ta
            dst = tb.target if isinstance(tb, T.TypeValueType) else tb
            if isinstance(tf, T.ProcValueType):
                e.register_conversion(src, dst, tf)
            e.narrow(res_c, T.TOP_PROP, self.scope, "convertsTo")
            self.done = True

    eng.spawn(_ConvertsToProp(eng.next_prop_id(), scope, "convertsTo"), [c_a, c_b, c_f, res_c])


def _wire_implemented_by(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`$builtin.implementedBy`: `NewType implementedBy Model` (or quotient tuple `(Raw, Equiv, proof)`)."""
    lc, rc = _split_pair(eng, scope, arg_c, "implType", "implModel")

    class _ImplByProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            lt = e.read(lc, self.scope)
            rt = e.read(rc, self.scope)
            if lt is T.ANY or rt is T.ANY:
                return
            is_quot = isinstance(rt, T.TupleType) and len(rt.members) >= 2
            if isinstance(rt, T.StructureValueType):
                rep_id = rt.struct_type.name
            elif isinstance(rt, T.StructureType):
                rep_id = rt.name
            elif is_quot and isinstance(rt, T.TupleType):
                first = rt.members[0]
                ft = first.target if isinstance(first, T.TypeValueType) else first
                rep_id = ft.name if isinstance(ft, T.StructureType) else ft.display()
            else:
                rep_id = rt.display()
            e.impl_registry.register_impl(lt, rep_id, rt, is_quotient=is_quot)
            e.narrow(res_c, T.TOP_PROP, self.scope, f"implementedBy:{rep_id}")
            self.done = True

    eng.spawn(_ImplByProp(eng.next_prop_id(), scope, "ImplementedBy"), [lc, rc, res_c])


def _wire_fast_override(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`$builtin.fastOverride`: `kernel fastOverride AbstractOp by proof`."""
    c_k = eng.new_cell("foKernel")
    c_op = eng.new_cell("foOp")
    c_pf = eng.new_cell("foProof")
    eng.spawn(E.TupleProp(eng.next_prop_id(), scope, (c_k, c_op, c_pf), arg_c), [c_k, c_op, c_pf, arg_c])

    class _FastOverrideProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tk = e.read(c_k, self.scope)
            to = e.read(c_op, self.scope)
            tp = e.read(c_pf, self.scope)
            if tk is T.ANY or to is T.ANY or tp is T.ANY:
                return
            if isinstance(tk, T.ProcValueType):
                op_name = to.name if isinstance(to, T.ProcValueType) else to.display()
                e.impl_registry.register_fast_override(tk, op_name, tp)
            e.narrow(res_c, T.TOP_PROP, self.scope, "fastOverride")
            self.done = True

    eng.spawn(_FastOverrideProp(eng.next_prop_id(), scope, "FastOverride"), [c_k, c_op, c_pf, res_c])


def _wire_fast_convert(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`$builtin.fastConvert`: `convProc fastConvert (SrcModel, DstModel) by homProof`."""
    c_fn = eng.new_cell("fcFn")
    c_pair = eng.new_cell("fcPair")
    c_pf = eng.new_cell("fcProof")
    eng.spawn(E.TupleProp(eng.next_prop_id(), scope, (c_fn, c_pair, c_pf), arg_c), [c_fn, c_pair, c_pf, arg_c])

    def _rep_name(t: T.WType) -> str:
        if isinstance(t, T.StructureValueType):
            return t.struct_type.name
        if isinstance(t, T.StructureType):
            return t.name
        if isinstance(t, T.TypeValueType):
            return _rep_name(t.target)
        return t.display()

    class _FastConvertProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tf = e.read(c_fn, self.scope)
            tp = e.read(c_pair, self.scope)
            tpf = e.read(c_pf, self.scope)
            if tf is T.ANY or tp is T.ANY or tpf is T.ANY:
                return
            if isinstance(tf, T.ProcValueType) and isinstance(tp, T.TupleType) and len(tp.members) == 2:
                src_rep = _rep_name(tp.members[0])
                dst_rep = _rep_name(tp.members[1])
                e.impl_registry.register_fast_convert(tf, src_rep, dst_rep, tpf)
            e.narrow(res_c, T.TOP_PROP, self.scope, "fastConvert")
            self.done = True

    eng.spawn(_FastConvertProp(eng.next_prop_id(), scope, "FastConvert"), [c_fn, c_pair, c_pf, res_c])


def _wire_named_value(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    kc, vc = _split_pair(eng, scope, arg_c, "nvKey", "nvVal")

    class _NVProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            kt = e.read(kc, self.scope)
            vt = e.read(vc, self.scope)
            if kt is T.ANY or vt is T.ANY:
                return
            if isinstance(kt, T.SingletonType) and kt.base is T.ATOM:
                e.narrow(res_c, T.SingletonType(T.UNIT, ("NamedValue", kt.value, vt)), self.scope, "->")
                self.done = True

    eng.spawn(_NVProp(eng.next_prop_id(), scope, "NamedValue"), [kc, vc, res_c])


def _wire_disjoint_union(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _DUProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            at = e.read(arg_c, self.scope)
            if at is T.ANY:
                return
            items = at.members if isinstance(at, T.TupleType) else (at,)
            variants: List[Tuple[str, T.WType]] = []
            for it in items:
                if isinstance(it, T.SingletonType) and isinstance(it.value, tuple) and len(it.value) == 3 and it.value[0] == "NamedValue":
                    _, tag, vt = it.value
                    variants.append((tag, vt.target if isinstance(vt, T.TypeValueType) else vt))
                else:
                    return
            e.narrow(res_c, T.TypeValueType(T.DisjointUnionType(tuple(variants))), self.scope, "DisjointUnion")
            self.done = True

    eng.spawn(_DUProp(eng.next_prop_id(), scope, "DisjointUnion"), [arg_c, res_c])


# ---------------------------------------------------------------------------
# Tuple & List Operators (`,`, `[a, b]`, `[h | t]`, `[]`)
# ---------------------------------------------------------------------------

def _wire_identity_tuple(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    # `a, b, c` already arrives as an AstTuple argument! Just equate arg_c <-> res_c!
    eng.spawn(E.EquateProp(eng.next_prop_id(), scope, arg_c, res_c), [arg_c, res_c])


def _wire_one_tuple(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    eng.spawn(E.TupleProp(eng.next_prop_id(), scope, (arg_c,), res_c), [arg_c, res_c])


def _is_concrete_list_elem(t: T.WType) -> bool:
    if isinstance(t, T.ConstantType):
        return True
    if isinstance(t, T.TupleType):
        return all(_is_concrete_list_elem(m) for m in t.members)
    return T.is_singleton(t)


def _wire_list_literal(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _ListLitProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            at = e.read(arg_c, self.scope)
            if at is T.ANY:
                return
            elems = at.members if isinstance(at, T.TupleType) else (at,)
            elem_t = T.join_all(elems)
            if not all(_is_concrete_list_elem(m) for m in elems):
                e.narrow(res_c, T.ListType(elem_t), self.scope, "list-lit-type")
                return
            e.narrow(res_c, T.SingletonType(T.ListType(elem_t), tuple(elems)), self.scope, "list-lit")
            self.done = True

    eng.spawn(_ListLitProp(eng.next_prop_id(), scope, "ListLit"), [arg_c, res_c])


def _wire_list_cons(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    hc, tc = _split_pair(eng, scope, arg_c, "head", "tail")

    class _ListConsProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            ht = e.read(hc, self.scope)
            tt = e.read(tc, self.scope)
            rt = e.read(res_c, self.scope)
            # Forward
            if ht is not T.ANY and isinstance(tt, T.SingletonType) and isinstance(tt.base, T.ListType):
                new_elems = (ht,) + tt.value
                elem_t = T.join(ht, tt.base.elem)
                e.narrow(res_c, T.SingletonType(T.ListType(elem_t), new_elems), self.scope, "cons-fwd")
                if T.is_singleton(ht):
                    self.done = True
                return
            # Backward destructuring: `[h | t] = [1, 2, 3]` -> `h = 1`, `t = [2, 3]`!
            if isinstance(rt, T.SingletonType) and isinstance(rt.base, T.ListType):
                if len(rt.value) == 0:
                    e.fail_scope(self.scope, "cannot destructure empty list [] as [h | t]")
                    self.done = True
                    return
                e.narrow(hc, rt.value[0], self.scope, "cons-bwdH")
                tail_elems = rt.value[1:]
                tail_t = T.join_all(tail_elems) if tail_elems else T.EMPTY
                e.narrow(tc, T.SingletonType(T.ListType(tail_t), tail_elems), self.scope, "cons-bwdT")
                self.done = True

    eng.spawn(_ListConsProp(eng.next_prop_id(), scope, "ListCons"), [hc, tc, res_c])


# ---------------------------------------------------------------------------
# Comparison Chains: Fail-or-Left (`<`, `>`, ...), Bool (`==`, `<?`, ...), Prop (`=%`, `>=%`, ...)
# ---------------------------------------------------------------------------

def _eval_cmp_pair(op: str, lv: Any, rv: Any) -> Optional[bool]:
    if op in ("=", "=?", "==", "=%"):
        return lv == rv
    if op in ("≠", "≠?", "≠%"):
        return lv != rv
    if op in ("<", "<?", "<%"):
        return lv < rv
    if op in ("<=", "<=?", "<=%"):
        return lv <= rv
    if op in (">", ">?", ">%"):
        return lv > rv
    if op in (">=", ">=?", ">=%"):
        return lv >= rv
    return None


def _extract_cfrac(t: T.WType) -> Optional[GA.CFrac]:
    if isinstance(t, T.ExactComplexValueType):
        return t.val
    fr = _to_exact_frac(t)
    if fr is not None:
        return GA.CFrac(fr)
    return None


def _cfrac_to_wtype(cf: GA.CFrac) -> T.WType:
    if cf.im == 0:
        return T.make_number_singleton(cf.re)
    return T.ExactComplexValueType(cf)


def _resolve_comparable_pair(lt: T.WType, rt: T.WType) -> Optional[Tuple[Any, Any]]:
    """Try to resolve two types to concrete Python values for comparison (resolving ConstantTypes)."""
    # Exact BosonicString oscillators & Virasoro operators (lift exact scalars / Q[i] to empty monomial!)
    if isinstance(lt, T.OscValueType) or isinstance(rt, T.OscValueType):
        if isinstance(lt, T.OscValueType) and isinstance(rt, T.OscValueType):
            return (lt.sig, lt.terms), (rt.sig, rt.terms)
        if isinstance(lt, T.OscValueType):
            cf = _extract_cfrac(rt)
            if cf is not None:
                return (lt.sig, lt.terms), (lt.sig, SYM.osc_scalar(cf))
        elif isinstance(rt, T.OscValueType):
            cf = _extract_cfrac(lt)
            if cf is not None:
                return (rt.sig, SYM.osc_scalar(cf)), (rt.sig, rt.terms)
        return None
    if isinstance(lt, T.VirValueType) or isinstance(rt, T.VirValueType):
        if isinstance(lt, T.VirValueType) and isinstance(rt, T.VirValueType):
            return (lt.c_charge, lt.terms), (rt.c_charge, rt.terms)
        if isinstance(lt, T.VirValueType):
            cf = _extract_cfrac(rt)
            if cf is not None:
                return (lt.c_charge, lt.terms), (lt.c_charge, SYM.vir_scalar(cf))
        elif isinstance(rt, T.VirValueType):
            cf = _extract_cfrac(lt)
            if cf is not None:
                return (rt.c_charge, SYM.vir_scalar(cf)), (rt.c_charge, rt.terms)
        return None
    # Exact complexified Clifford multivectors (lift exact scalars / Q[i] to grade-0!)
    if isinstance(lt, T.ExactMultivectorValueType) or isinstance(rt, T.ExactMultivectorValueType):
        if isinstance(lt, T.ExactMultivectorValueType) and isinstance(rt, T.ExactMultivectorValueType):
            return (lt.sig, lt.terms), (rt.sig, rt.terms)
        if isinstance(lt, T.ExactMultivectorValueType):
            cf = _extract_cfrac(rt)
            if cf is not None:
                rhs_t = () if cf.is_zero() else ((0, cf),)
                return (lt.sig, lt.terms), (lt.sig, rhs_t)
        elif isinstance(rt, T.ExactMultivectorValueType):
            cf = _extract_cfrac(lt)
            if cf is not None:
                lhs_t = () if cf.is_zero() else ((0, cf),)
                return (rt.sig, lhs_t), (rt.sig, rt.terms)
        return None
    # Exact Gaussian rationals Q[i]
    if isinstance(lt, T.ExactComplexValueType) or isinstance(rt, T.ExactComplexValueType):
        cl, cr = _extract_cfrac(lt), _extract_cfrac(rt)
        if cl is not None and cr is not None:
            return cl, cr
        return None
    # Numeric
    nl, nr = _coerce_numeric(lt), _coerce_numeric(rt)
    vl, vr = _num_val(nl), _num_val(nr)
    if vl is not None and vr is not None:
        return vl, vr
    # String
    sl, sr = _coerce_string(lt), _coerce_string(rt)
    if isinstance(sl, T.SingletonType) and isinstance(sr, T.SingletonType):
        return sl.value, sr.value
    # Bool / Atom / Unit / StructureValueType
    ok_l, pl = T.extract_python_value(lt)
    ok_r, pr = T.extract_python_value(rt)
    if ok_l and ok_r:
        return pl, pr
    return None


def _make_compare_wire(mode: str):
    """mode in ('fail', 'bool', 'prop')."""

    def _wire(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        ops_c, vals_c = _split_pair(eng, scope, arg_c, "cmpOps", "cmpVals")

        class _CompareProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                ot = e.read(ops_c, self.scope)
                vt = e.read(vals_c, self.scope)
                if ot is T.ANY or vt is T.ANY:
                    return
                op_items = ot.members if isinstance(ot, T.TupleType) else (ot,)
                raw_val_items = vt.members if isinstance(vt, T.TupleType) else (vt,)
                if len(raw_val_items) != len(op_items) + 1:
                    return
                val_items = tuple(_deref_val(e, self.scope, v) for v in raw_val_items)
                if self.scope.is_failed():
                    self.done = True
                    return
                any_deref = any(isinstance(v, T.AssignableRefType) for v in raw_val_items)
                if mode == "bool":
                    e.narrow(res_c, T.BOOL, self.scope, "cmp-bool-type")
                elif mode == "prop":
                    e.narrow(res_c, T.PROP, self.scope, "cmp-prop-type")

                all_resolved = True
                all_true = True
                for i, op_t in enumerate(op_items):
                    if isinstance(op_t, T.ConstantType):
                        op_str = op_t.raw.strip('"')
                    elif isinstance(op_t, T.SingletonType) and op_t.base is T.STRING:
                        op_str = op_t.value
                    else:
                        return
                    pair = _resolve_comparable_pair(val_items[i], val_items[i + 1])
                    if pair is None:
                        all_resolved = False
                        continue
                    ok = _eval_cmp_pair(op_str, pair[0], pair[1])
                    if ok is False:
                        all_true = False
                        break
                    if ok is None:
                        all_resolved = False

                if not all_true:
                    if mode == "fail":
                        e.fail_scope(self.scope, "comparison chain failed")
                    elif mode == "bool":
                        e.narrow(res_c, T.SingletonType(T.BOOL, False), self.scope, "cmp-false")
                    else:
                        e.narrow(res_c, T.BOTTOM_PROP, self.scope, "cmp-bottom")
                    self.done = True
                    return

                if all_resolved:
                    # Narrow coerced ConstantType tokens so enclosing TupleProps complete!
                    norm_ops = tuple(
                        T.SingletonType(T.STRING, o.raw.strip('"')) if isinstance(o, T.ConstantType) else o
                        for o in op_items
                    )
                    e.narrow(ops_c, T.make_tuple_type(norm_ops), self.scope, "cmp-ops-norm")
                    norm_vals = tuple(
                        (_coerce_numeric(v) or _coerce_string(v) or v) if isinstance(v, T.ConstantType) else v
                        for v in val_items
                    )
                    if not any_deref:
                        e.narrow(vals_c, T.make_tuple_type(norm_vals), self.scope, "cmp-vals-norm")
                    if mode == "fail":
                        e.narrow(res_c, norm_vals[0], self.scope, "cmp-ok")
                    elif mode == "bool":
                        e.narrow(res_c, T.SingletonType(T.BOOL, True), self.scope, "cmp-true")
                    else:
                        e.narrow(res_c, T.TOP_PROP, self.scope, "cmp-top")
                    self.done = True

        eng.spawn(_CompareProp(eng.next_prop_id(), scope, f"Cmp({mode})"), [ops_c, vals_c, res_c])

    return _wire


# ---------------------------------------------------------------------------
# Mutable State Actions (`new`, `local`, `static`, `delete`, `isAlive`, `withRegion`, `:=`, `+:=`, `-:=`, `×:=`)
# ---------------------------------------------------------------------------

def _make_alloc_wire(lifetime: str):
    """First-class `$builtin.newAssignable`/`localAssignable`/`staticAssignable`."""
    kw = "new" if lifetime == "heap" else lifetime

    def _wire(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        owner_id = scope.local_owner_id if lifetime == "local" else 0

        class _AllocProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                at = e.read(arg_c, self.scope)
                if at is T.ANY:
                    return
                if isinstance(at, T.TupleType) and len(at.members) == 2 and isinstance(at.members[0], T.TypeValueType):
                    elem_t = at.members[0].target
                    init_v = _deref_val(e, self.scope, at.members[1])
                    if self.scope.is_failed() or init_v is T.ANY:
                        return
                    ref: Optional[T.WType] = (
                        e.alloc_pointer(elem_t.elem, init_v, self.scope, lifetime=lifetime, owner_id=owner_id)
                        if isinstance(elem_t, T.PointerType)
                        else e.alloc_assignable(elem_t, init_v, self.scope, lifetime=lifetime, owner_id=owner_id)
                    )
                    if ref is not None:
                        e.narrow(res_c, ref, self.scope, f"{kw}-pair")
                    self.done = True
                    return
                if isinstance(at, T.TypeValueType):
                    ref2: Optional[T.WType] = (
                        e.alloc_pointer(at.target.elem, None, self.scope, lifetime=lifetime, owner_id=owner_id)
                        if isinstance(at.target, T.PointerType)
                        else e.alloc_assignable(at.target, None, self.scope, lifetime=lifetime, owner_id=owner_id)
                    )
                    if ref2 is not None:
                        e.narrow(res_c, ref2, self.scope, f"{kw}-type")
                    self.done = True
                    return
                if isinstance(at, T.PointerRefType):
                    ref_p = e.alloc_assignable(
                        T.PointerType(at.elem), at, self.scope, lifetime=lifetime, owner_id=owner_id
                    )
                    if ref_p is not None:
                        e.narrow(res_c, ref_p, self.scope, f"{kw}-ptr")
                    self.done = True
                    return
                if isinstance(at, T.SingletonType):
                    ref = e.alloc_assignable(at.base, at, self.scope, lifetime=lifetime, owner_id=owner_id)
                    if ref is not None:
                        e.narrow(res_c, ref, self.scope, f"{kw}-val")
                    self.done = True
                    return

        eng.spawn(_AllocProp(eng.next_prop_id(), scope, f"{kw}Assignable"), [arg_c, res_c])

    return _wire


def _wire_delete_ref(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`$builtin.deleteRef`: safely frees a heap `Assignable`/`Pointer` via generation bump."""
    class _DeleteProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            at = e.read(arg_c, self.scope)
            if at is T.ANY:
                return
            if not isinstance(at, (T.AssignableRefType, T.PointerRefType)):
                e.fail_scope(self.scope, f"delete requires a heap Assignable or Pointer handle, got {at.display()}")
                self.done = True
                return
            if e.delete_ref(at, self.scope):
                e.narrow(res_c, T.UNIT, self.scope, "delete-ok")
            self.done = True

    eng.spawn(_DeleteProp(eng.next_prop_id(), scope, "delete"), [arg_c, res_c])


def _wire_is_alive(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`$builtin.isAlive`: returns `Bool` indicating whether a handle's slot is still live."""
    class _IsAliveProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            at = e.read(arg_c, self.scope)
            if at is T.ANY:
                return
            if not isinstance(at, (T.AssignableRefType, T.PointerRefType)):
                e.fail_scope(self.scope, f"isAlive requires an Assignable or Pointer handle, got {at.display()}")
                self.done = True
                return
            e.narrow(res_c, T.SingletonType(T.BOOL, e.is_ref_alive(at, self.scope)), self.scope, "isAlive")
            self.done = True

    eng.spawn(_IsAliveProp(eng.next_prop_id(), scope, "isAlive"), [arg_c, res_c])


def _wire_with_region(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`$builtin.withRegion`: executes `{ `r : ... }` inside a scoped arena, allows cyclic/aliased
    region pointers inside the block, enforces non-escape on exit, and frees the arena in $O(1)$."""
    class _WithRegionProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            fn_t = e.read(arg_c, self.scope)
            if fn_t is T.ANY:
                return
            if not isinstance(fn_t, T.ProcValueType):
                e.fail_scope(self.scope, f"withRegion expects a closure taking a Region handle, got {fn_t.display()}")
                self.done = True
                return
            self.done = True
            reg_id = e.new_owner("region", self.scope.local_owner_id)
            reg_scope = e.new_scope(self.scope, name=f"region#{reg_id}")
            reg_scope.local_owner_id = reg_id
            cur_out = e.read(res_c, self.scope)
            reg_in = e.new_cell("region_handle", T.RegionHandleType(reg_id), reg_scope)
            body_out = e.new_cell("region_out", cur_out, reg_scope)
            E.wire_call_known(e, reg_scope, fn_t, reg_in, body_out)
            exit_prop = E.FrameExitProp(
                e.next_prop_id(), self.scope, reg_scope, reg_id, body_out, res_c, label="RegionExit"
            )
            if reg_scope.failed or not reg_scope.has_active_propagators():
                e.enqueue(exit_prop)

    eng.spawn(_WithRegionProp(eng.next_prop_id(), scope, "withRegion"), [arg_c, res_c])


def _wire_region_new(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`$builtin.regionNew`: allocates a region-owned slot `regionNew(r, T, init)` or `regionNew(r, T)`."""
    class _RegionNewFnProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            at = e.read(arg_c, self.scope)
            if at is T.ANY or not isinstance(at, T.TupleType) or len(at.members) < 2:
                return
            r_t = at.members[0]
            if r_t is T.ANY:
                return
            if not isinstance(r_t, T.RegionHandleType):
                e.fail_scope(self.scope, f"regionNew expects a Region handle first, got {r_t.display()}")
                self.done = True
                return
            reg_id = r_t.region_id
            if len(at.members) == 3 and isinstance(at.members[1], T.TypeValueType):
                elem_t = at.members[1].target
                init_v = at.members[2]
                if init_v is T.ANY:
                    return
                if isinstance(init_v, T.AssignableRefType) and not isinstance(elem_t, T.AssignableType):
                    init_v = e.read_ref(init_v, self.scope)
                    if init_v is None:
                        if not self.scope.is_failed():
                            e.fail_scope(self.scope, "read of uninitialized Assignable in regionNew")
                        self.done = True
                        return
                ref: Optional[T.WType] = (
                    e.alloc_pointer(elem_t.elem, init_v, self.scope, lifetime="region", owner_id=reg_id)
                    if isinstance(elem_t, T.PointerType)
                    else e.alloc_assignable(elem_t, init_v, self.scope, lifetime="region", owner_id=reg_id)
                )
                if ref is not None:
                    e.narrow(res_c, ref, self.scope, "regionNew-3")
                self.done = True
                return
            if len(at.members) == 2:
                second = at.members[1]
                if second is T.ANY:
                    return
                if isinstance(second, T.TypeValueType):
                    ref2: Optional[T.WType] = (
                        e.alloc_pointer(second.target.elem, None, self.scope, lifetime="region", owner_id=reg_id)
                        if isinstance(second.target, T.PointerType)
                        else e.alloc_assignable(second.target, None, self.scope, lifetime="region", owner_id=reg_id)
                    )
                    if ref2 is not None:
                        e.narrow(res_c, ref2, self.scope, "regionNew-type")
                    self.done = True
                    return
                if isinstance(second, T.PointerRefType):
                    ref_p = e.alloc_assignable(
                        T.PointerType(second.elem), second, self.scope, lifetime="region", owner_id=reg_id
                    )
                    if ref_p is not None:
                        e.narrow(res_c, ref_p, self.scope, "regionNew-ptr")
                    self.done = True
                    return
                if isinstance(second, T.SingletonType):
                    ref3 = e.alloc_assignable(second.base, second, self.scope, lifetime="region", owner_id=reg_id)
                    if ref3 is not None:
                        e.narrow(res_c, ref3, self.scope, "regionNew-val")
                    self.done = True
                    return

    eng.spawn(_RegionNewFnProp(eng.next_prop_id(), scope, "regionNew"), [arg_c, res_c])


def _wire_yield_outside(name: str):
    """Fallback if `yield` or `yieldFrom` is called outside a `{' ... }` / `{~' ... }` generator."""
    def _wire(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        class _BadYieldProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                e.fail_scope(
                    self.scope,
                    f"'{name}' can only be used inside a stream generator {{' ... }} or {{~' ... }}",
                )
                self.done = True
        eng.spawn(_BadYieldProp(eng.next_prop_id(), scope, name), [arg_c])
    return _wire


def _wire_take(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`$builtin.take`: eagerly pull at most `n` elements from a Stream/ActionStream/List into a List."""
    nc, sc = _split_pair(eng, scope, arg_c, "takeN", "takeS")

    class _TakeProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            nt = _deref_val(e, self.scope, e.read(nc, self.scope))
            st_val = e.read(sc, self.scope)
            if self.scope.is_failed():
                self.done = True
                return
            if nt is T.ANY or st_val is T.ANY:
                return
            n_num = _coerce_numeric(nt)
            nv = _num_val(n_num)
            if nv is None or not isinstance(nv, int) or nv < 0:
                if isinstance(nt, T.WType) and not isinstance(nt, T.ConstantType):
                    e.fail_scope(self.scope, f"take expects non-negative Nat count, got {nt.display()}")
                    self.done = True
                return
            it = E._to_iter_state(st_val)
            if it is None:
                if isinstance(st_val, (T.StreamType, T.ListType)):
                    return
                e.fail_scope(self.scope, f"take expects Stream, ActionStream, or List, got {st_val.display()}")
                self.done = True
                return
            iter_state, _, _ = it
            items: List[T.WType] = []
            for _ in range(nv):
                status, item, nxt = E.step_stream(e, self.scope, iter_state)
                if status == "error":
                    e.fail_scope(self.scope, f"stream error in take: {item}")
                    self.done = True
                    return
                if status == "done":
                    break
                items.append(item)
                iter_state = nxt
            elem_t = T.join_all(items) if items else T.EMPTY
            e.narrow(res_c, T.SingletonType(T.ListType(elem_t), tuple(items)), self.scope, "take")
            self.done = True

    eng.spawn(_TakeProp(eng.next_prop_id(), scope, "take"), [nc, sc, res_c])


def _wire_take_stream(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`$builtin.takeStream`: lazily wrap a Stream/ActionStream/List to yield at most `n` elements."""
    nc, sc = _split_pair(eng, scope, arg_c, "takeSN", "takeSS")

    class _TakeStreamProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            nt = _deref_val(e, self.scope, e.read(nc, self.scope))
            st_val = e.read(sc, self.scope)
            if self.scope.is_failed():
                self.done = True
                return
            if nt is T.ANY or st_val is T.ANY:
                return
            n_num = _coerce_numeric(nt)
            nv = _num_val(n_num)
            if nv is None or not isinstance(nv, int) or nv < 0:
                if isinstance(nt, T.WType) and not isinstance(nt, T.ConstantType):
                    e.fail_scope(self.scope, f"takeStream expects non-negative Nat count, got {nt.display()}")
                    self.done = True
                return
            it = E._to_iter_state(st_val)
            if it is None:
                if isinstance(st_val, (T.StreamType, T.ListType)):
                    return
                e.fail_scope(self.scope, f"takeStream expects Stream, ActionStream, or List, got {st_val.display()}")
                self.done = True
                return
            iter_state, iter_elem, iter_is_act = it
            wrapped = E._TakeIterState(nv, iter_state, iter_elem, iter_is_act)
            out_stream = T.StreamValueType(iter_elem, iter_is_act, e.next_stream_id(), wrapped, "takeStream")
            e.narrow(res_c, out_stream, self.scope, "takeStream")
            self.done = True

    eng.spawn(_TakeStreamProp(eng.next_prop_id(), scope, "takeStream"), [nc, sc, res_c])


def _resolve_val_arg(eng: E.Engine, scope: E.Scope, v: T.WType, prefer: Tuple[T.WType, ...] = (T.STRING, T.NAT, T.INT, T.REAL)) -> T.WType:
    """Deref Assignable and parse ConstantType against preferred ground types."""
    v = _deref_val(eng, scope, v)
    if isinstance(v, T.ConstantType):
        for cand in prefer:
            p = T.parse_constant(cand, v.raw)
            if p is not T.EMPTY:
                return p
    return v


def _wire_std_str_unary(op: str):
    def _wire(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        class _StrUnaryProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                v = _resolve_val_arg(e, self.scope, e.read(arg_c, self.scope))
                if self.scope.is_failed():
                    self.done = True
                    return
                if v is T.ANY or isinstance(v, T.ConstantType):
                    return
                if op == "toString":
                    if isinstance(v, T.SingletonType):
                        if v.base is T.BOOL:
                            txt = "true" if v.value else "false"
                        else:
                            txt = str(v.value)
                    else:
                        txt = v.display()
                    e.narrow(res_c, T.SingletonType(T.STRING, txt), self.scope, "toString")
                    self.done = True
                    return
                if op == "fromCharCode":
                    nv = _num_val(_coerce_numeric(v))
                    if nv is None or not isinstance(nv, int) or nv < 0 or nv > 0x10FFFF:
                        e.fail_scope(self.scope, f"fromCharCode expects Unicode code point Nat, got {v.display()}")
                    else:
                        e.narrow(res_c, T.SingletonType(T.STRING, chr(nv)), self.scope, "fromCharCode")
                    self.done = True
                    return
                sv = _coerce_string(v)
                if not (isinstance(sv, T.SingletonType) and isinstance(sv.value, str)):
                    e.fail_scope(self.scope, f"{op} expects String, got {v.display()}")
                    self.done = True
                    return
                s = sv.value
                if op == "strLen":
                    e.narrow(res_c, T.make_number_singleton(len(s)), self.scope, "strLen")
                elif op == "strTrim":
                    e.narrow(res_c, T.SingletonType(T.STRING, s.strip()), self.scope, "strTrim")
                elif op == "charCode":
                    if not s:
                        e.fail_scope(self.scope, "charCode on empty String")
                    else:
                        e.narrow(res_c, T.make_number_singleton(ord(s[0])), self.scope, "charCode")
                elif op == "parseNat":
                    if s.isdigit():
                        e.narrow(res_c, T.make_number_singleton(int(s), T.NAT), self.scope, "parseNat")
                    else:
                        e.fail_scope(self.scope, f"parseNat failed on {s!r}")
                elif op == "parseInt":
                    try:
                        n = int(s.strip())
                        e.narrow(res_c, T.make_number_singleton(n, T.INT if n < 0 else T.NAT), self.scope, "parseInt")
                    except ValueError:
                        e.fail_scope(self.scope, f"parseInt failed on {s!r}")
                elif op == "parseRat":
                    try:
                        fr = Fraction(s.strip())
                        e.narrow(res_c, T.make_number_singleton(fr), self.scope, "parseRat")
                    except ValueError:
                        e.fail_scope(self.scope, f"parseRat failed on {s!r}")
                elif op == "pathDirname":
                    e.narrow(res_c, T.SingletonType(T.STRING, os.path.dirname(s)), self.scope, "pathDirname")
                self.done = True
        eng.spawn(_StrUnaryProp(eng.next_prop_id(), scope, op), [arg_c, res_c])
    return _wire


def _wire_std_str_nary(op: str):
    def _wire(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        class _StrNaryProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                at = e.read(arg_c, self.scope)
                if at is T.ANY or not isinstance(at, T.TupleType):
                    return
                if any(m is T.ANY for m in at.members):
                    return
                args = [_resolve_val_arg(e, self.scope, m) for m in at.members]
                if self.scope.is_failed():
                    self.done = True
                    return
                if any(a is T.ANY or isinstance(a, T.ConstantType) for a in args):
                    return
                if op == "charAt" and len(args) == 2:
                    sv, iv = _coerce_string(args[0]), _num_val(_coerce_numeric(args[1]))
                    if isinstance(sv, T.SingletonType) and isinstance(iv, int):
                        if 0 <= iv < len(sv.value):
                            e.narrow(res_c, T.SingletonType(T.STRING, sv.value[iv]), self.scope, "charAt")
                        else:
                            e.fail_scope(self.scope, f"charAt index {iv} out of bounds (len {len(sv.value)})")
                        self.done = True
                    return
                if op == "strSlice" and len(args) == 3:
                    sv = _coerce_string(args[0])
                    a_i, b_i = _num_val(_coerce_numeric(args[1])), _num_val(_coerce_numeric(args[2]))
                    if isinstance(sv, T.SingletonType) and isinstance(a_i, int) and isinstance(b_i, int):
                        e.narrow(res_c, T.SingletonType(T.STRING, sv.value[a_i:b_i]), self.scope, "strSlice")
                        self.done = True
                    return
                if op in ("startsWith", "endsWith", "strContains") and len(args) == 2:
                    s1, s2 = _coerce_string(args[0]), _coerce_string(args[1])
                    if isinstance(s1, T.SingletonType) and isinstance(s2, T.SingletonType):
                        if op == "startsWith":
                            ok = s1.value.startswith(s2.value)
                        elif op == "endsWith":
                            ok = s1.value.endswith(s2.value)
                        else:
                            ok = s2.value in s1.value
                        e.narrow(res_c, T.SingletonType(T.BOOL, ok), self.scope, op)
                        self.done = True
                    return
                if op == "indexOf" and len(args) in (2, 3):
                    s1, s2 = _coerce_string(args[0]), _coerce_string(args[1])
                    start = _num_val(_coerce_numeric(args[2])) if len(args) == 3 else 0
                    if isinstance(s1, T.SingletonType) and isinstance(s2, T.SingletonType) and isinstance(start, int):
                        pos = s1.value.find(s2.value, start)
                        e.narrow(res_c, T.make_number_singleton(pos, T.INT if pos < 0 else T.NAT), self.scope, "indexOf")
                        self.done = True
                    return
                if op == "strSplit" and len(args) == 2:
                    s1, sep = _coerce_string(args[0]), _coerce_string(args[1])
                    if isinstance(s1, T.SingletonType) and isinstance(sep, T.SingletonType):
                        parts = list(s1.value) if sep.value == "" else s1.value.split(sep.value)
                        elems = tuple(T.SingletonType(T.STRING, p) for p in parts)
                        e.narrow(res_c, T.SingletonType(T.ListType(T.STRING), elems), self.scope, "strSplit")
                        self.done = True
                    return
                if op == "strJoin" and len(args) == 2:
                    sep = _coerce_string(args[0])
                    xs = args[1]
                    if isinstance(sep, T.SingletonType) and isinstance(xs, T.SingletonType) and isinstance(xs.base, T.ListType):
                        pieces: List[str] = []
                        for item in xs.value:
                            si = _coerce_string(item)
                            if not (isinstance(si, T.SingletonType) and isinstance(si.value, str)):
                                e.fail_scope(self.scope, f"strJoin expects List(String), got element {item.display()}")
                                self.done = True
                                return
                            pieces.append(si.value)
                        e.narrow(res_c, T.SingletonType(T.STRING, sep.value.join(pieces)), self.scope, "strJoin")
                        self.done = True
                    return
                if op == "strReplace" and len(args) == 3:
                    s1, old, new = _coerce_string(args[0]), _coerce_string(args[1]), _coerce_string(args[2])
                    if isinstance(s1, T.SingletonType) and isinstance(old, T.SingletonType) and isinstance(new, T.SingletonType):
                        e.narrow(res_c, T.SingletonType(T.STRING, s1.value.replace(old.value, new.value)), self.scope, "strReplace")
                        self.done = True
                    return
                if op == "pathJoin" and len(args) == 2:
                    s1, s2 = _coerce_string(args[0]), _coerce_string(args[1])
                    if isinstance(s1, T.SingletonType) and isinstance(s2, T.SingletonType):
                        e.narrow(res_c, T.SingletonType(T.STRING, os.path.join(s1.value, s2.value)), self.scope, "pathJoin")
                        self.done = True
                    return
                if op in ("regexMatchAt", "regexMatchFull") and len(args) == 3:
                    pat_s, txt_s = _coerce_string(args[0]), _coerce_string(args[1])
                    pos_i = _num_val(_coerce_numeric(args[2]))
                    if isinstance(pat_s, T.SingletonType) and isinstance(txt_s, T.SingletonType) and isinstance(pos_i, int):
                        try:
                            m = re.compile(pat_s.value).match(txt_s.value, pos_i)
                        except re.error as exc:
                            e.fail_scope(self.scope, f"invalid regex {pat_s.value!r}: {exc}")
                            self.done = True
                            return
                        if m is None:
                            e.fail_scope(self.scope, f"regex {pat_s.value!r} did not match at pos {pos_i}")
                            self.done = True
                            return
                        full_m = m.group(0)
                        tok_m = m.group("token") if "token" in m.re.groupindex else full_m
                        if op == "regexMatchAt":
                            e.narrow(res_c, T.SingletonType(T.STRING, tok_m), self.scope, "regexMatchAt")
                        else:
                            e.narrow(
                                res_c,
                                T.make_tuple_type([T.SingletonType(T.STRING, full_m), T.SingletonType(T.STRING, tok_m)]),
                                self.scope,
                                "regexMatchFull",
                            )
                        self.done = True
                    return
        eng.spawn(_StrNaryProp(eng.next_prop_id(), scope, op), [arg_c, res_c])
    return _wire


def _wire_std_list_extra(op: str):
    def _wire(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        class _ListExtraProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                at = e.read(arg_c, self.scope)
                if at is T.ANY:
                    return
                if op == "listReverse":
                    xv = _resolve_val_arg(e, self.scope, at)
                    if isinstance(xv, T.SingletonType) and isinstance(xv.base, T.ListType):
                        rev_items = tuple(_resolve_val_arg(e, self.scope, x) for x in reversed(xv.value))
                        et = T.join_all(rev_items) if rev_items else T.EMPTY
                        e.narrow(res_c, T.SingletonType(T.ListType(et), rev_items), self.scope, "listReverse")
                        self.done = True
                    return
                if not isinstance(at, T.TupleType) or any(m is T.ANY for m in at.members):
                    return
                args = [_resolve_val_arg(e, self.scope, m) for m in at.members]
                if self.scope.is_failed() or any(a is T.ANY or isinstance(a, T.ConstantType) for a in args):
                    return
                if op == "listAppend" and len(args) == 2:
                    xs, item = args
                    if isinstance(xs, T.SingletonType) and isinstance(xs.base, T.ListType):
                        items = tuple(_resolve_val_arg(e, self.scope, x) for x in xs.value) + (item,)
                        e.narrow(res_c, T.SingletonType(T.ListType(T.join_all(items)), items), self.scope, "listAppend")
                        self.done = True
                    return
                if op == "listSlice" and len(args) == 3:
                    xs = args[0]
                    a_i, b_i = _num_val(_coerce_numeric(args[1])), _num_val(_coerce_numeric(args[2]))
                    if isinstance(xs, T.SingletonType) and isinstance(xs.base, T.ListType) and isinstance(a_i, int) and isinstance(b_i, int):
                        sub = tuple(_resolve_val_arg(e, self.scope, x) for x in xs.value[a_i:b_i])
                        et = T.join_all(sub) if sub else T.EMPTY
                        e.narrow(res_c, T.SingletonType(T.ListType(et), sub), self.scope, "listSlice")
                        self.done = True
                    return
                if op == "listZip" and len(args) == 2:
                    a_l, b_l = args
                    if (
                        isinstance(a_l, T.SingletonType) and isinstance(a_l.base, T.ListType)
                        and isinstance(b_l, T.SingletonType) and isinstance(b_l.base, T.ListType)
                    ):
                        pairs = tuple(
                            T.make_tuple_type([_resolve_val_arg(e, self.scope, x), _resolve_val_arg(e, self.scope, y)])
                            for x, y in zip(a_l.value, b_l.value)
                        )
                        et = T.join_all(pairs) if pairs else T.EMPTY
                        e.narrow(res_c, T.SingletonType(T.ListType(et), pairs), self.scope, "listZip")
                        self.done = True
                    return
                if op == "listContains" and len(args) == 2:
                    xs, item = args
                    if isinstance(xs, T.SingletonType) and isinstance(xs.base, T.ListType):
                        norm_xs = tuple(_resolve_val_arg(e, self.scope, x) for x in xs.value)
                        e.narrow(res_c, T.SingletonType(T.BOOL, item in norm_xs), self.scope, "listContains")
                        self.done = True
                    return
        eng.spawn(_ListExtraProp(eng.next_prop_id(), scope, op), [arg_c, res_c])
    return _wire


def _wire_map_from_list(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _MapFromListProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            xv = _resolve_val_arg(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or xv is T.ANY:
                return
            if not (isinstance(xv, T.SingletonType) and isinstance(xv.base, T.ListType)):
                return
            entries: List[Tuple[T.WType, T.WType]] = []
            for item in xv.value:
                if not (isinstance(item, T.TupleType) and len(item.members) == 2):
                    e.fail_scope(self.scope, f"mapFromList expects List(K * V), got {item.display()}")
                    self.done = True
                    return
                k = _resolve_val_arg(e, self.scope, item.members[0])
                v = _resolve_val_arg(e, self.scope, item.members[1])
                replaced = False
                for idx, (ek, _) in enumerate(entries):
                    if ek == k:
                        entries[idx] = (k, v)
                        replaced = True
                        break
                if not replaced:
                    entries.append((k, v))
            kt = T.join_all([k for k, _ in entries]) if entries else T.EMPTY
            vt = T.join_all([v for _, v in entries]) if entries else T.EMPTY
            e.narrow(res_c, T.MapValueType(kt, vt, tuple(entries)), self.scope, "mapFromList")
            self.done = True
    eng.spawn(_MapFromListProp(eng.next_prop_id(), scope, "mapFromList"), [arg_c, res_c])


def _wire_finset_from_list(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _FinSetFromListProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            xv = _resolve_val_arg(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or xv is T.ANY:
                return
            if not (isinstance(xv, T.SingletonType) and isinstance(xv.base, T.ListType)):
                return
            items: List[T.WType] = []
            for item in xv.value:
                it = _resolve_val_arg(e, self.scope, item)
                if it not in items:
                    items.append(it)
            et = T.join_all(items) if items else T.EMPTY
            e.narrow(res_c, T.FinSetValueType(et, tuple(items)), self.scope, "finSetFromList")
            self.done = True
    eng.spawn(_FinSetFromListProp(eng.next_prop_id(), scope, "finSetFromList"), [arg_c, res_c])


def _wire_io_action(op: str):
    """Thin OS / File / Process I/O Action boundary (`~>` / `~>>`) ordered in `TimeOrder`."""
    def _wire(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        class _IoProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                at = e.read(arg_c, self.scope)
                if at is T.ANY:
                    return
                if op == "cliArgs":
                    elems = tuple(T.SingletonType(T.STRING, a) for a in e.cli_args)
                    t_s, t_e = e.tick_time()
                    self.scope.action_trace.append(E.StateSnapshot(t_s, t_e, "io.cliArgs", e.snapshot_store(self.scope)))
                    e.narrow(res_c, T.SingletonType(T.ListType(T.STRING), elems), self.scope, "io.cliArgs")
                    self.done = True
                    return
                if op in ("print", "eprint"):
                    v = _resolve_val_arg(e, self.scope, at)
                    if self.scope.is_failed() or v is T.ANY or isinstance(v, T.ConstantType):
                        return
                    txt = v.value if (isinstance(v, T.SingletonType) and v.base is T.STRING) else v.display()
                    t_s, t_e = e.tick_time()
                    if op == "print":
                        e.io_stdout.append(str(txt))
                        if e.echo_io:
                            print(txt)
                    else:
                        e.io_stderr.append(str(txt))
                        if e.echo_io:
                            import sys as _sys
                            print(txt, file=_sys.stderr)
                    self.scope.action_trace.append(E.StateSnapshot(t_s, t_e, f"io.{op}", e.snapshot_store(self.scope)))
                    e.narrow(res_c, T.UNIT, self.scope, f"io.{op}")
                    self.done = True
                    return
                if op in ("readFile", "fileExists", "pathAbs"):
                    sv = _coerce_string(_resolve_val_arg(e, self.scope, at))
                    if self.scope.is_failed():
                        self.done = True
                        return
                    if not (isinstance(sv, T.SingletonType) and isinstance(sv.value, str)):
                        return
                    p = sv.value
                    t_s, t_e = e.tick_time()
                    if op == "fileExists":
                        ok = os.path.exists(p)
                        self.scope.action_trace.append(E.StateSnapshot(t_s, t_e, f"io.fileExists({p})", e.snapshot_store(self.scope)))
                        e.narrow(res_c, T.SingletonType(T.BOOL, ok), self.scope, "io.fileExists")
                    elif op == "pathAbs":
                        ab = os.path.abspath(p)
                        self.scope.action_trace.append(E.StateSnapshot(t_s, t_e, f"io.pathAbs({p})", e.snapshot_store(self.scope)))
                        e.narrow(res_c, T.SingletonType(T.STRING, ab), self.scope, "io.pathAbs")
                    else:  # readFile
                        try:
                            with open(p, "r", encoding="utf-8") as fh:
                                data = fh.read()
                        except OSError as exc:
                            e.fail_scope(self.scope, f"readFile({p!r}) failed: {exc}")
                            self.done = True
                            return
                        self.scope.action_trace.append(E.StateSnapshot(t_s, t_e, f"io.readFile({p})", e.snapshot_store(self.scope)))
                        e.narrow(res_c, T.SingletonType(T.STRING, data), self.scope, "io.readFile")
                    self.done = True
                    return
                if op == "writeFile":
                    if not (isinstance(at, T.TupleType) and len(at.members) == 2):
                        return
                    if any(m is T.ANY for m in at.members):
                        return
                    p_s = _coerce_string(_resolve_val_arg(e, self.scope, at.members[0]))
                    c_s = _coerce_string(_resolve_val_arg(e, self.scope, at.members[1]))
                    if self.scope.is_failed():
                        self.done = True
                        return
                    if not (isinstance(p_s, T.SingletonType) and isinstance(c_s, T.SingletonType)):
                        return
                    try:
                        parent_dir = os.path.dirname(os.path.abspath(p_s.value))
                        if parent_dir:
                            os.makedirs(parent_dir, exist_ok=True)
                        with open(p_s.value, "w", encoding="utf-8") as fh:
                            fh.write(c_s.value)
                    except OSError as exc:
                        e.fail_scope(self.scope, f"writeFile({p_s.value!r}) failed: {exc}")
                        self.done = True
                        return
                    t_s, t_e = e.tick_time()
                    self.scope.action_trace.append(E.StateSnapshot(t_s, t_e, f"io.writeFile({p_s.value})", e.snapshot_store(self.scope)))
                    e.narrow(res_c, T.UNIT, self.scope, "io.writeFile")
                    self.done = True
                    return
                if op == "runCmd":
                    xv = _resolve_val_arg(e, self.scope, at)
                    if not (isinstance(xv, T.SingletonType) and isinstance(xv.base, T.ListType)):
                        return
                    argv: List[str] = []
                    for item in xv.value:
                        si = _coerce_string(item)
                        if not (isinstance(si, T.SingletonType) and isinstance(si.value, str)):
                            e.fail_scope(self.scope, f"runCmd expects List(String), got {item.display()}")
                            self.done = True
                            return
                        argv.append(si.value)
                    if not argv:
                        e.fail_scope(self.scope, "runCmd requires non-empty command list")
                        self.done = True
                        return
                    try:
                        cp = subprocess.run(argv, capture_output=True, text=True, check=False)
                    except OSError as exc:
                        e.fail_scope(self.scope, f"runCmd({argv[0]!r}) failed: {exc}")
                        self.done = True
                        return
                    if cp.stdout:
                        e.io_stdout.append(cp.stdout)
                    if cp.stderr:
                        e.io_stderr.append(cp.stderr)
                    t_s, t_e = e.tick_time()
                    self.scope.action_trace.append(E.StateSnapshot(t_s, t_e, f"io.runCmd({argv[0]})", e.snapshot_store(self.scope)))
                    rc_val = cp.returncode
                    e.narrow(res_c, T.make_number_singleton(rc_val, T.INT if rc_val < 0 else T.NAT), self.scope, "io.runCmd")
                    self.done = True
                    return
        eng.spawn(_IoProp(eng.next_prop_id(), scope, f"io.{op}"), [arg_c, res_c])
    return _wire


def _wire_assign(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """Algol 68 assignment action `x := v`."""
    lc, rc = _split_pair(eng, scope, arg_c, "asnL", "asnR")

    class _AssignProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            lt = e.read(lc, self.scope)
            rt = e.read(rc, self.scope)
            if lt is T.ANY or rt is T.ANY:
                return
            if not isinstance(lt, (T.AssignableRefType, T.PointerRefType)):
                if isinstance(lt, (T.AssignableType, T.PointerType)):
                    e.narrow(res_c, lt.elem, self.scope, "assign-type")
                    return
                e.fail_scope(self.scope, f"':=' requires Assignable or Pointer on left, got {lt.display()}")
                self.done = True
                return
            # Dereference RHS ONLY if assigning from an Assignable (never auto-deref a Pointer!)
            val: Any = rt
            if isinstance(rt, T.AssignableRefType) and not isinstance(lt.elem, T.AssignableType):
                val = e.read_ref(rt, self.scope)
                if val is None:
                    if not self.scope.is_failed():
                        e.fail_scope(self.scope, f"read of uninitialized Assignable {rt.display()}")
                    self.done = True
                    return
            written = e.write_ref(lt, val, self.scope)
            if written is not None:
                wout = written if isinstance(written, T.WType) else getattr(written, "abstract_type", T.ANY)
                e.narrow(res_c, wout, self.scope, "assign-ok")
            self.done = True

    eng.spawn(_AssignProp(eng.next_prop_id(), scope, "Assign(:=)"), [lc, rc, res_c])


def _make_compound_assign_wire(op_sym: str):
    """Atomic read-modify-write compound assignment (`+:=`, `-:=`, `×:=`)."""
    def _wire(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        lc, rc = _split_pair(eng, scope, arg_c, f"{op_sym}asnL", f"{op_sym}asnR")

        class _CompoundAssignProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                lt = e.read(lc, self.scope)
                rt = e.read(rc, self.scope)
                if lt is T.ANY or rt is T.ANY:
                    return
                if not isinstance(lt, (T.AssignableRefType, T.PointerRefType)):
                    if isinstance(lt, (T.AssignableType, T.PointerType)):
                        e.narrow(res_c, lt.elem, self.scope, f"{op_sym}:=-type")
                        return
                    e.fail_scope(self.scope, f"'{op_sym}:=' requires Assignable or Pointer on left, got {lt.display()}")
                    self.done = True
                    return
                cur_val = e.read_ref(lt, self.scope)
                if cur_val is None:
                    if not self.scope.is_failed():
                        e.fail_scope(self.scope, f"'{op_sym}:=' on uninitialized Assignable {lt.display()}")
                    self.done = True
                    return
                rhs_val = _deref_val(e, self.scope, rt)
                if self.scope.is_failed():
                    self.done = True
                    return
                # String concatenation for `+:=`
                if op_sym == "+":
                    sl = _coerce_string(cur_val) if isinstance(cur_val, T.WType) else None
                    sr = _coerce_string(rhs_val)
                    if isinstance(sl, T.SingletonType) and isinstance(sr, T.SingletonType):
                        new_val = T.SingletonType(T.STRING, sl.value + sr.value)
                        lbl = e.ref_labels.get(lt.ref_id) or f"#{lt.ref_id}"
                        written = e.write_ref(
                            lt, new_val, self.scope, action_label=f"{lbl} +:= {sr.display()}"
                        )
                        if written is not None:
                            e.narrow(res_c, written, self.scope, "str+:=")
                        self.done = True
                        return
                # Numeric compound update
                nl = _coerce_numeric(cur_val) if isinstance(cur_val, T.WType) else None
                nr = _coerce_numeric(rhs_val)
                vl, vr = _num_val(nl), _num_val(nr)
                if vl is None or vr is None:
                    if isinstance(cur_val, T.WType) and isinstance(rhs_val, T.WType):
                        e.fail_scope(
                            self.scope,
                            f"'{op_sym}:=' unsupported operands: {cur_val.display()} and {rhs_val.display()}",
                        )
                        self.done = True
                    return
                if op_sym == "+":
                    res_num = vl + vr
                elif op_sym == "-":
                    res_num = vl - vr
                elif op_sym == "×":
                    res_num = vl * vr
                else:
                    e.fail_scope(self.scope, f"unsupported compound assign '{op_sym}:='")
                    self.done = True
                    return
                new_val = T.make_number_singleton(res_num)
                lbl = e.ref_labels.get(lt.ref_id) or f"#{lt.ref_id}"
                written = e.write_ref(
                    lt, new_val, self.scope, action_label=f"{lbl} {op_sym}:= {nr.display()}"
                )
                if written is not None:
                    e.narrow(res_c, written, self.scope, f"{op_sym}:=")
                self.done = True

        eng.spawn(_CompoundAssignProp(eng.next_prop_id(), scope, f"CompoundAssign({op_sym}:=)"), [lc, rc, res_c])

    return _wire


# ---------------------------------------------------------------------------
# Approximate Arithmetic (`+'`, `×'` repeating; `-'`, `/'` binary), Interval & Dist/RV
# ---------------------------------------------------------------------------

def _round_down_f64(frac: Fraction) -> float:
    """Return greatest IEEE-754 float64 `f` such that `Fraction(f) <= frac`."""
    f = float(frac)
    if math.isinf(f):
        return f if f < 0 else math.nextafter(math.inf, 0.0)
    if Fraction(f) > frac:
        f = math.nextafter(f, -math.inf)
    return 0.0 if f == 0.0 else f


def _round_up_f64(frac: Fraction) -> float:
    """Return least IEEE-754 float64 `f` such that `Fraction(f) >= frac`."""
    f = float(frac)
    if math.isinf(f):
        return f if f > 0 else math.nextafter(-math.inf, 0.0)
    if Fraction(f) < frac:
        f = math.nextafter(f, math.inf)
    return 0.0 if f == 0.0 else f


def _extract_f64(t: T.WType) -> Optional[Any]:
    """Extract float (finite) or 'nan'/'posInf'/'negInf' sentinel from Float64 / numeric Constant."""
    if isinstance(t, T.SingletonType) and t.base in (T.FLOAT64, T.FINITE_FLOAT64):
        return t.value
    if isinstance(t, T.ConstantType):
        parsed = T.parse_constant(T.FLOAT64, t.raw)
        if isinstance(parsed, T.SingletonType):
            return parsed.value
    return None


def _to_exact_frac(t: T.WType) -> Optional[Fraction]:
    if isinstance(t, T.ConstantType):
        parsed = T.parse_constant(T.RATIONAL, t.raw)
        if isinstance(parsed, T.SingletonType):
            return Fraction(parsed.value)
        return None
    if isinstance(t, T.SingletonType):
        if t.base in (T.NAT, T.INT, T.RATIONAL):
            return Fraction(t.value)
        if t.base is T.REAL and isinstance(t.value, (int, Fraction, float)):
            return Fraction(t.value)
        if t.base is T.FINITE_FLOAT64:
            return Fraction(t.value)
    return None


def _f64_to_pyfloat(v: Any) -> float:
    if v == "nan":
        return math.nan
    if v == "posInf":
        return math.inf
    if v == "negInf":
        return -math.inf
    return float(v)


def _extract_choice_op_strs(ot: T.WType) -> Optional[List[str]]:
    """Decode the operator-choice tuple `(ConstantType('"+\'"'), ...)` from a choice-chain call."""
    op_items = ot.members if isinstance(ot, T.TupleType) else (ot,)
    out: List[str] = []
    for op_t in op_items:
        if isinstance(op_t, T.ConstantType):
            out.append(op_t.raw.strip('"'))
        elif isinstance(op_t, T.SingletonType) and op_t.base is T.STRING:
            out.append(str(op_t.value))
        else:
            return None
    return out


def _wire_approx_add_sub(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """Repeating non-associative choice chain `a +' b -' c +' d`:
    receives `(ops_tuple, vals_tuple)` at once!
    - Float64: exact sign flip on `-'` + Shewchuk exact summation (`math.fsum`) with ONE final rounding.
    - Interval: exact rational lower/upper accumulation across the full chain + ONE outward rounding.
    - Dist: rejected (marginals omit correlation).
    """
    ops_c, vals_c = _split_pair(eng, scope, arg_c, "aaddOps", "aaddVals")

    class _ApproxAddSubProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            ot = e.read(ops_c, self.scope)
            vt = e.read(vals_c, self.scope)
            if ot is T.ANY or vt is T.ANY:
                return
            op_strs = _extract_choice_op_strs(ot)
            if op_strs is None:
                return
            items = vt.members if isinstance(vt, T.TupleType) else (vt,)
            if len(items) != len(op_strs) + 1 or any(m is T.ANY for m in items):
                return
            deref_items = tuple(_deref_val(e, self.scope, m) for m in items)
            if self.scope.is_failed():
                self.done = True
                return
            # Reject bare Dist (marginals omit correlation!)
            if any(isinstance(m, (T.DistType, T.DistValueType)) for m in deref_items):
                e.fail_scope(
                    self.scope,
                    "Dist does not support \"+'\" / \"-'\" (marginals omit correlation); use Dist.pushforward on RV or Dist.convolveAdd",
                )
                self.done = True
                return
            # Outward-rounded Interval chain in a single rounding step!
            if all(isinstance(m, T.IntervalValueType) for m in deref_items):
                first = deref_items[0]
                assert isinstance(first, T.IntervalValueType)
                acc_lo = Fraction(first.lo)
                acc_hi = Fraction(first.hi)
                for op_s, iv in zip(op_strs, deref_items[1:]):
                    assert isinstance(iv, T.IntervalValueType)
                    if op_s == "+'":
                        acc_lo += Fraction(iv.lo)
                        acc_hi += Fraction(iv.hi)
                    else:  # "-'"
                        acc_lo -= Fraction(iv.hi)
                        acc_hi -= Fraction(iv.lo)
                e.narrow(
                    res_c,
                    T.IntervalValueType(_round_down_f64(acc_lo), _round_up_f64(acc_hi)),
                    self.scope,
                    "interval+'/-'",
                )
                self.done = True
                return
            # Float64 Shewchuk exact sum (`math.fsum`) across mixed +' / -' with ONE rounding!
            fvals = [_extract_f64(m) for m in deref_items]
            if all(v is not None for v in fvals):
                signed: List[Any] = [fvals[0]]
                for op_s, v in zip(op_strs, fvals[1:]):
                    if op_s == "-'":
                        if v == "posInf":
                            signed.append("negInf")
                        elif v == "negInf":
                            signed.append("posInf")
                        elif v == "nan":
                            signed.append("nan")
                        else:
                            signed.append(-float(v))
                    else:
                        signed.append(v)
                if any(v == "nan" for v in signed):
                    e.narrow(res_c, T.make_float64_singleton("nan"), self.scope, "f64+'/-'-nan")
                elif any(v == "posInf" for v in signed) and any(v == "negInf" for v in signed):
                    e.narrow(res_c, T.make_float64_singleton("nan"), self.scope, "f64+'/-'-inf-nan")
                elif any(v == "posInf" for v in signed):
                    e.narrow(res_c, T.make_float64_singleton("posInf"), self.scope, "f64+'/-'-posInf")
                elif any(v == "negInf" for v in signed):
                    e.narrow(res_c, T.make_float64_singleton("negInf"), self.scope, "f64+'/-'-negInf")
                else:
                    total = math.fsum(float(v) for v in signed)
                    e.narrow(res_c, T.make_float64_singleton(total), self.scope, "f64+'/-'-fsum")
                self.done = True
                return
            # Abstract type narrowing
            if all(m in (T.FLOAT64, T.FINITE_FLOAT64) or (isinstance(m, T.SingletonType) and m.base in (T.FLOAT64, T.FINITE_FLOAT64)) for m in deref_items):
                e.narrow(res_c, T.FLOAT64, self.scope, "f64+'/-'-type")
            elif all(m is T.INTERVAL or isinstance(m, T.IntervalValueType) for m in deref_items):
                e.narrow(res_c, T.INTERVAL, self.scope, "interval+'/-'-type")

    eng.spawn(_ApproxAddSubProp(eng.next_prop_id(), scope, "ApproxAddSub(+'/-')"), [ops_c, vals_c, res_c])


def _wire_approx_mul_div(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """Repeating non-associative choice chain `a ×' b /' c`:
    receives `(ops_tuple, vals_tuple)` at once!
    - Float64: exact rational product/quotient across the full chain + ONE final rounding.
    - Interval: exact rational corner tracking across the full chain + ONE outward rounding.
    - Dist: rejected.
    """
    ops_c, vals_c = _split_pair(eng, scope, arg_c, "amulOps", "amulVals")

    class _ApproxMulDivProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            ot = e.read(ops_c, self.scope)
            vt = e.read(vals_c, self.scope)
            if ot is T.ANY or vt is T.ANY:
                return
            op_strs = _extract_choice_op_strs(ot)
            if op_strs is None:
                return
            items = vt.members if isinstance(vt, T.TupleType) else (vt,)
            if len(items) != len(op_strs) + 1 or any(m is T.ANY for m in items):
                return
            deref_items = tuple(_deref_val(e, self.scope, m) for m in items)
            if self.scope.is_failed():
                self.done = True
                return
            if any(isinstance(m, (T.DistType, T.DistValueType)) for m in deref_items):
                e.fail_scope(
                    self.scope,
                    "Dist does not support \"×'\" / \"/'\" (marginals omit correlation); use Dist.pushforward on RV",
                )
                self.done = True
                return
            # Outward-rounded Interval product/quotient chain in a single rounding step!
            if all(isinstance(m, T.IntervalValueType) for m in deref_items):
                first = deref_items[0]
                assert isinstance(first, T.IntervalValueType)
                acc_lo = Fraction(first.lo)
                acc_hi = Fraction(first.hi)
                for op_s, iv in zip(op_strs, deref_items[1:]):
                    assert isinstance(iv, T.IntervalValueType)
                    lo2, hi2 = Fraction(iv.lo), Fraction(iv.hi)
                    if op_s == "×'":
                        corners = (acc_lo * lo2, acc_lo * hi2, acc_hi * lo2, acc_hi * hi2)
                    else:  # "/'"
                        if lo2 <= 0 <= hi2:
                            e.fail_scope(self.scope, f"Interval division by interval containing 0: {iv.display()}")
                            self.done = True
                            return
                        corners = (acc_lo / lo2, acc_lo / hi2, acc_hi / lo2, acc_hi / hi2)
                    acc_lo, acc_hi = min(corners), max(corners)
                e.narrow(
                    res_c,
                    T.IntervalValueType(_round_down_f64(acc_lo), _round_up_f64(acc_hi)),
                    self.scope,
                    "interval×'/'",
                )
                self.done = True
                return
            # Float64 exact-rational product/quotient with ONE final rounding!
            fvals = [_extract_f64(m) for m in deref_items]
            if all(v is not None for v in fvals):
                py_fs = [_f64_to_pyfloat(v) for v in fvals]
                has_zero_div = any(op_s == "/'" and x == 0.0 for op_s, x in zip(op_strs, py_fs[1:]))
                if any(math.isnan(x) for x in py_fs):
                    e.narrow(res_c, T.make_float64_singleton("nan"), self.scope, "f64×'/'-nan")
                elif any(math.isinf(x) for x in py_fs) or has_zero_div:
                    acc = py_fs[0]
                    for op_s, x in zip(op_strs, py_fs[1:]):
                        if op_s == "×'":
                            acc = acc * x
                        else:
                            if x == 0.0:
                                if acc == 0.0 or math.isnan(acc):
                                    acc = math.nan
                                else:
                                    acc = math.inf if acc > 0 else -math.inf
                            else:
                                acc = acc / x
                    e.narrow(res_c, T.make_float64_singleton(acc), self.scope, "f64×'/'-ieee")
                else:
                    exact = Fraction(py_fs[0])
                    for op_s, x in zip(op_strs, py_fs[1:]):
                        if op_s == "×'":
                            exact *= Fraction(x)
                        else:
                            exact /= Fraction(x)
                    try:
                        out_f = float(exact)
                    except OverflowError:
                        out_f = math.inf if exact > 0 else -math.inf
                    e.narrow(res_c, T.make_float64_singleton(out_f), self.scope, "f64×'/'-exact")
                self.done = True
                return
            # Abstract type narrowing
            if all(m in (T.FLOAT64, T.FINITE_FLOAT64) or (isinstance(m, T.SingletonType) and m.base in (T.FLOAT64, T.FINITE_FLOAT64)) for m in deref_items):
                e.narrow(res_c, T.FLOAT64, self.scope, "f64×'/'-type")
            elif all(m is T.INTERVAL or isinstance(m, T.IntervalValueType) for m in deref_items):
                e.narrow(res_c, T.INTERVAL, self.scope, "interval×'/'-type")

    eng.spawn(_ApproxMulDivProp(eng.next_prop_id(), scope, "ApproxMulDiv(×'/')"), [ops_c, vals_c, res_c])


# ---------------------------------------------------------------------------
# Scientific Wombat (`wlib/sciw.wh`) Arithmetic & Elementary Math Ops
# ---------------------------------------------------------------------------

def _wants_sciw_float_mode(items: Tuple[T.WType, ...]) -> bool:
    for m in items:
        if m in (T.FLOAT64, T.FINITE_FLOAT64):
            return True
        if isinstance(m, T.SingletonType) and m.base in (T.FLOAT64, T.FINITE_FLOAT64):
            return True
        if isinstance(m, T.ConstantType) and "." in m.raw and not m.raw.startswith('"') and not m.raw.startswith("."):
            return True
    return False


def _extract_sciw_f64(t: T.WType) -> Optional[Any]:
    """Convert any numeric WType (Float64, FiniteFloat64, Nat, Int, Rational, Real, numeric Constant) to float/sentinel."""
    fv = _extract_f64(t)
    if fv is not None:
        return fv
    fr = _to_exact_frac(t)
    if fr is not None:
        try:
            return float(fr)
        except OverflowError:
            return "posInf" if fr > 0 else "negInf"
    return None


def _eval_f64_add_sub_chain(op_strs: List[str], fvals: List[Any]) -> T.WType:
    signed: List[Any] = [fvals[0]]
    for op_s, v in zip(op_strs, fvals[1:]):
        if op_s in ("-", "-'"):
            if v == "posInf":
                signed.append("negInf")
            elif v == "negInf":
                signed.append("posInf")
            elif v == "nan":
                signed.append("nan")
            else:
                signed.append(-float(v))
        else:
            signed.append(v)
    if any(v == "nan" for v in signed):
        return T.make_float64_singleton("nan")
    if any(v == "posInf" for v in signed) and any(v == "negInf" for v in signed):
        return T.make_float64_singleton("nan")
    if any(v == "posInf" for v in signed):
        return T.make_float64_singleton("posInf")
    if any(v == "negInf" for v in signed):
        return T.make_float64_singleton("negInf")
    return T.make_float64_singleton(math.fsum(float(v) for v in signed))


def _eval_f64_mul_div_chain(op_strs: List[str], fvals: List[Any]) -> T.WType:
    py_fs = [_f64_to_pyfloat(v) for v in fvals]
    has_zero_div = any(op_s in ("/", "/'") and x == 0.0 for op_s, x in zip(op_strs, py_fs[1:]))
    if any(math.isnan(x) for x in py_fs):
        return T.make_float64_singleton("nan")
    if any(math.isinf(x) for x in py_fs) or has_zero_div:
        acc = py_fs[0]
        for op_s, x in zip(op_strs, py_fs[1:]):
            if op_s in ("*", "×'"):
                acc = acc * x
            else:
                if x == 0.0:
                    if acc == 0.0 or math.isnan(acc):
                        acc = math.nan
                    else:
                        acc = math.inf if acc > 0 else -math.inf
                else:
                    acc = acc / x
        return T.make_float64_singleton(acc)
    exact = Fraction(py_fs[0])
    for op_s, x in zip(op_strs, py_fs[1:]):
        if op_s in ("*", "×'"):
            exact *= Fraction(x)
        else:
            exact /= Fraction(x)
    try:
        out_f = float(exact)
    except OverflowError:
        out_f = math.inf if exact > 0 else -math.inf
    return T.make_float64_singleton(out_f)


def _wire_sciw_add_sub(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """Scientific Wombat `+`/`-` choice chain (`a + b - c`):
    - Proc/Structure combine (2-arg `+`)
    - String concatenation (`+`)
    - Outward-rounded Interval chains
    - Float64 (and Julia-style Int+Float64 promotion) via Shewchuk single-rounding `math.fsum`
    - Exact Nat/Int/Rational fallback (preserving `2 + 3 == 5 : Nat`)
    - Bare Dist still rejected honestly.
    """
    ops_c, vals_c = _split_pair(eng, scope, arg_c, "sciwAddOps", "sciwAddVals")

    class _SciwAddSubProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            ot = e.read(ops_c, self.scope)
            vt = e.read(vals_c, self.scope)
            if ot is T.ANY or vt is T.ANY:
                return
            op_strs = _extract_choice_op_strs(ot)
            if op_strs is None:
                return
            items = vt.members if isinstance(vt, T.TupleType) else (vt,)
            if len(items) != len(op_strs) + 1 or any(m is T.ANY for m in items):
                return
            deref_items = tuple(_deref_val(e, self.scope, m) for m in items)
            if self.scope.is_failed():
                self.done = True
                return
            # 1. Reject bare Dist
            if any(isinstance(m, (T.DistType, T.DistValueType)) for m in deref_items):
                e.fail_scope(
                    self.scope,
                    "Dist does not support '+' / '-' (marginals omit correlation); use Dist.pushforward on RV or Dist.convolveAdd",
                )
                self.done = True
                return
            # 2. Procedure / Structure combine (n-ary `+` chain)
            if all(s == "+" for s in op_strs):
                if all(_is_callable_type(m) for m in deref_items):
                    acc_p = deref_items[0]
                    for tr in deref_items[1:]:
                        dom = T.join(
                            acc_p.arrow.domain if isinstance(acc_p, T.ProcValueType) else acc_p.domain,
                            tr.arrow.domain if isinstance(tr, T.ProcValueType) else tr.domain,
                        )
                        cod = T.join(
                            acc_p.arrow.codomain if isinstance(acc_p, T.ProcValueType) else acc_p.codomain,
                            tr.arrow.codomain if isinstance(tr, T.ProcValueType) else tr.codomain,
                        )
                        acc_p = T.ProcValueType(T.ArrowType(dom, cod, "=>"), E.CombinedProcImpl(acc_p, tr, "+"), "combine(+)")
                    e.narrow(res_c, acc_p, self.scope, "sciw-proc+")
                    self.done = True
                    return
                if all(isinstance(m, T.StructureValueType) for m in deref_items):
                    acc_s = deref_items[0]
                    assert isinstance(acc_s, T.StructureValueType)
                    for tr in deref_items[1:]:
                        assert isinstance(tr, T.StructureValueType)
                        comb_s = E.combine_structure_values(acc_s, tr)
                        if comb_s is None:
                            e.fail_scope(self.scope, f"cannot combine incompatible structures {acc_s.display()} and {tr.display()}")
                            self.done = True
                            return
                        acc_s = comb_s
                    e.narrow(res_c, acc_s, self.scope, "sciw-struct+")
                    self.done = True
                    return
            # 3. String concatenation (all `+`)
            if all(s == "+" for s in op_strs):
                sco = [_coerce_string(m) for m in deref_items]
                if all(isinstance(s, T.SingletonType) and s.base is T.STRING for s in sco):
                    e.narrow(res_c, T.SingletonType(T.STRING, "".join(s.value for s in sco)), self.scope, "sciw-str+")
                    self.done = True
                    return
            # 4. Outward-rounded Interval chain
            if all(isinstance(m, T.IntervalValueType) for m in deref_items):
                first = deref_items[0]
                assert isinstance(first, T.IntervalValueType)
                acc_lo, acc_hi = Fraction(first.lo), Fraction(first.hi)
                for op_s, iv in zip(op_strs, deref_items[1:]):
                    assert isinstance(iv, T.IntervalValueType)
                    if op_s == "+":
                        acc_lo += Fraction(iv.lo)
                        acc_hi += Fraction(iv.hi)
                    else:
                        acc_lo -= Fraction(iv.hi)
                        acc_hi -= Fraction(iv.lo)
                e.narrow(res_c, T.IntervalValueType(_round_down_f64(acc_lo), _round_up_f64(acc_hi)), self.scope, "sciw-iv+-")
                self.done = True
                return
            # 4b. Torsors (`PointValueType`, `AffineScalarValueType`) & Dimensional `QuantityValueType`
            if any(isinstance(m, T.PointValueType) for m in deref_items):
                res_p, err = _torsor_point_add_sub(op_strs, deref_items)
                if err is not None:
                    e.fail_scope(self.scope, err)
                else:
                    assert res_p is not None
                    e.narrow(res_c, res_p, self.scope, "sciw-point+-")
                self.done = True
                return
            if any(isinstance(m, T.AffineScalarValueType) for m in deref_items):
                res_a, err = _torsor_affine_add_sub(op_strs, deref_items)
                if err is not None:
                    e.fail_scope(self.scope, err)
                else:
                    assert res_a is not None
                    e.narrow(res_c, res_a, self.scope, "sciw-affine+-")
                self.done = True
                return
            if any(isinstance(m, T.QuantityValueType) for m in deref_items):
                res_q, err = _qty_add_sub_chain(op_strs, deref_items)
                if err is not None:
                    e.fail_scope(self.scope, err)
                else:
                    assert res_q is not None
                    e.narrow(res_c, res_q, self.scope, "sciw-qty+-")
                self.done = True
                return
            # 4c. Tensor / Matrix / Vector chain (same shape AND same variance!)
            if any(isinstance(m, T.TensorValueType) for m in deref_items):
                if not all(isinstance(m, T.TensorValueType) for m in deref_items):
                    e.fail_scope(self.scope, "cannot add/subtract Tensor with non-Tensor")
                    self.done = True
                    return
                res_t, err = _tensor_add_sub_chain(op_strs, deref_items)  # type: ignore[arg-type]
                if err is not None:
                    e.fail_scope(self.scope, err)
                else:
                    assert res_t is not None
                    e.narrow(res_c, res_t, self.scope, "sciw-tensor+-")
                self.done = True
                return
            # 4c00. Exact BosonicString oscillators & Virasoro operators (`+` / `-`)
            if any(isinstance(m, T.OscValueType) for m in deref_items):
                oscs = [m for m in deref_items if isinstance(m, T.OscValueType)]
                sig_o = oscs[0].sig
                if any(m.sig != sig_o for m in oscs[1:]):
                    e.fail_scope(self.scope, "Cannot add/subtract oscillators from different BosonicString signatures")
                    self.done = True
                    return
                lifted_o: List[SYM.OscTerms] = []
                for m in deref_items:
                    if isinstance(m, T.OscValueType):
                        lifted_o.append(m.terms)
                    else:
                        cf = _extract_cfrac(m)
                        if cf is None:
                            e.fail_scope(self.scope, f"cannot add/subtract oscillator with {m.display()}")
                            self.done = True
                            return
                        lifted_o.append(SYM.osc_scalar(cf))
                e.narrow(res_c, T.OscValueType(sig_o, SYM.osc_add_sub(op_strs, lifted_o)), self.scope, "sciw-osc+-")
                self.done = True
                return
            if any(isinstance(m, T.VirValueType) for m in deref_items):
                virs = [m for m in deref_items if isinstance(m, T.VirValueType)]
                c_ch = virs[0].c_charge
                if any(m.c_charge != c_ch for m in virs[1:]):
                    e.fail_scope(self.scope, "Cannot add/subtract Virasoro operators with different central charges")
                    self.done = True
                    return
                lifted_v: List[SYM.VirTerms] = []
                for m in deref_items:
                    if isinstance(m, T.VirValueType):
                        lifted_v.append(m.terms)
                    else:
                        cf = _extract_cfrac(m)
                        if cf is None:
                            e.fail_scope(self.scope, f"cannot add/subtract Virasoro operator with {m.display()}")
                            self.done = True
                            return
                        lifted_v.append(SYM.vir_scalar(cf))
                e.narrow(res_c, T.VirValueType(c_ch, SYM.vir_add_sub(op_strs, lifted_v)), self.scope, "sciw-vir+-")
                self.done = True
                return
            # 4c0. Exact Complexified Clifford Algebra C ⊗ Cl(p,q,r) over Q[i]
            if any(isinstance(m, T.ExactMultivectorValueType) for m in deref_items):
                emvs = [m for m in deref_items if isinstance(m, T.ExactMultivectorValueType)]
                sig = emvs[0].sig
                if any(m.sig != sig for m in emvs[1:]):
                    e.fail_scope(self.scope, f"Cannot add/subtract exact multivectors from different algebras: {sig.display()}")
                    self.done = True
                    return
                lifted_e: List[GA.ExactTerms] = []
                for m in deref_items:
                    if isinstance(m, T.ExactMultivectorValueType):
                        lifted_e.append(m.terms)
                    else:
                        cf = _extract_cfrac(m)
                        if cf is None:
                            e.fail_scope(self.scope, f"cannot add/subtract exact Multivector with {m.display()}")
                            self.done = True
                            return
                        lifted_e.append(() if cf.is_zero() else ((0, cf),))
                e.narrow(res_c, T.ExactMultivectorValueType(sig, GA.ega_add_sub(op_strs, lifted_e)), self.scope, "sciw-ega+-")
                self.done = True
                return
            # 4c. Multivector (Geometric Algebra) `+`/`-` chain (lifts scalars automatically!)
            if any(isinstance(m, T.MultivectorValueType) for m in deref_items):
                mvs = [m for m in deref_items if isinstance(m, T.MultivectorValueType)]
                sig = mvs[0].sig
                if any(m.sig != sig for m in mvs[1:]):
                    e.fail_scope(self.scope, f"Cannot add/subtract multivectors from different Clifford algebras: {sig.display()} vs {mvs[1].sig.display()}")
                    self.done = True
                    return
                lifted: List[Tuple[Tuple[int, float], ...]] = []
                for m in deref_items:
                    if isinstance(m, T.MultivectorValueType):
                        lifted.append(m.terms)
                    else:
                        fv = _extract_sciw_f64(m)
                        if fv is None:
                            e.fail_scope(self.scope, f"cannot add/subtract Multivector with {m.display()}")
                            self.done = True
                            return
                        lifted.append(GA._clean_terms({0: _f64_to_pyfloat(fv)}))
                e.narrow(res_c, T.MultivectorValueType(sig, GA.ga_add_sub(sig, op_strs, lifted)), self.scope, "sciw-ga+-")
                self.done = True
                return
            # 4d. Exact Gaussian rational Q[i] `+`/`-` chain
            if any(isinstance(m, T.ExactComplexValueType) for m in deref_items):
                cvals = [_extract_cfrac(m) for m in deref_items]
                if all(c is not None for c in cvals):
                    acc_c = cvals[0]
                    assert acc_c is not None
                    for op_s, cv in zip(op_strs, cvals[1:]):
                        assert cv is not None
                        acc_c = (acc_c + cv) if op_s == "+" else (acc_c - cv)
                    e.narrow(res_c, _cfrac_to_wtype(acc_c), self.scope, "sciw-cfrac+-")
                    self.done = True
                    return
            # 5. Float64 / promoted numeric chain (Shewchuk single rounding!)
            if _wants_sciw_float_mode(deref_items):
                fvals = [_extract_sciw_f64(m) for m in deref_items]
                if all(v is not None for v in fvals):
                    e.narrow(res_c, _eval_f64_add_sub_chain(op_strs, fvals), self.scope, "sciw-f64+-")
                    self.done = True
                    return
                e.narrow(res_c, T.FLOAT64, self.scope, "sciw-f64+-type")
                return
            # 6. Exact integer/rational numeric chain (`2 + 3 == 5 : Nat`)
            fracs = [_to_exact_frac(m) for m in deref_items]
            if all(v is not None for v in fracs):
                acc_f = fracs[0]
                assert acc_f is not None
                for op_s, v in zip(op_strs, fracs[1:]):
                    assert v is not None
                    acc_f = (acc_f + v) if op_s == "+" else (acc_f - v)
                e.narrow(res_c, T.make_number_singleton(acc_f), self.scope, "sciw-exact+-")
                self.done = True
                return

    eng.spawn(_SciwAddSubProp(eng.next_prop_id(), scope, "SciwAddSub(+/-)"), [ops_c, vals_c, res_c])


def _wire_sciw_mul_div(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """Scientific Wombat `*`/`/` choice chain (`a * b / c`):
    - `Type * Type * ...` -> `TupleType` (preserves Wombat type signatures!)
    - Outward-rounded Interval chains
    - Float64 / promoted numeric chain with single final rounding
    - Exact Nat/Int/Rational fallback
    - Bare Dist still rejected honestly.
    """
    ops_c, vals_c = _split_pair(eng, scope, arg_c, "sciwMulOps", "sciwMulVals")

    class _SciwMulDivProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            ot = e.read(ops_c, self.scope)
            vt = e.read(vals_c, self.scope)
            if ot is T.ANY or vt is T.ANY:
                return
            op_strs = _extract_choice_op_strs(ot)
            if op_strs is None:
                return
            items = vt.members if isinstance(vt, T.TupleType) else (vt,)
            if len(items) != len(op_strs) + 1 or any(m is T.ANY for m in items):
                return
            deref_items = tuple(_deref_val(e, self.scope, m) for m in items)
            if self.scope.is_failed():
                self.done = True
                return
            # 1. Preserve Wombat tuple type product: `T1 * T2 * ...` -> `TypeValueType(TupleType(...))`
            if all(s == "*" for s in op_strs) and all(isinstance(m, T.TypeValueType) for m in deref_items):
                targets = tuple(m.target for m in deref_items)  # type: ignore[union-attr]
                e.narrow(res_c, T.TypeValueType(T.TupleType(targets)), self.scope, "sciw-type*")
                self.done = True
                return
            # 2. Reject bare Dist
            if any(isinstance(m, (T.DistType, T.DistValueType)) for m in deref_items):
                e.fail_scope(self.scope, "Dist does not support '*' / '/' (marginals omit correlation); use Dist.pushforward on RV")
                self.done = True
                return
            # 3. Outward-rounded Interval chain
            if all(isinstance(m, T.IntervalValueType) for m in deref_items):
                first = deref_items[0]
                assert isinstance(first, T.IntervalValueType)
                acc_lo, acc_hi = Fraction(first.lo), Fraction(first.hi)
                for op_s, iv in zip(op_strs, deref_items[1:]):
                    assert isinstance(iv, T.IntervalValueType)
                    lo2, hi2 = Fraction(iv.lo), Fraction(iv.hi)
                    if op_s == "*":
                        corners = (acc_lo * lo2, acc_lo * hi2, acc_hi * lo2, acc_hi * hi2)
                    else:
                        if lo2 <= 0 <= hi2:
                            e.fail_scope(self.scope, f"Interval division by interval containing 0: {iv.display()}")
                            self.done = True
                            return
                        corners = (acc_lo / lo2, acc_lo / hi2, acc_hi / lo2, acc_hi / hi2)
                    acc_lo, acc_hi = min(corners), max(corners)
                e.narrow(res_c, T.IntervalValueType(_round_down_f64(acc_lo), _round_up_f64(acc_hi)), self.scope, "sciw-iv*/")
                self.done = True
                return
            # 3b. Reject bare linear/scalar multiplication on affine Torsors (`Point`, `TempC`, `Epoch`)
            if any(isinstance(m, (T.PointValueType, T.AffineScalarValueType)) for m in deref_items):
                e.fail_scope(
                    self.scope,
                    "Linear/scalar '*' or '/' cannot act on an affine torsor (Point/TempC/Epoch); act on differences/Disp or use PGA3 Motor '>>>'",
                )
                self.done = True
                return
            # 3b2. Dimensional `QuantityValueType` multiplication & division
            if any(isinstance(m, T.QuantityValueType) for m in deref_items):
                res_q, err = _qty_mul_div_chain(op_strs, deref_items)
                if err is not None:
                    e.fail_scope(self.scope, err)
                else:
                    assert res_q is not None
                    e.narrow(res_c, res_q, self.scope, "sciw-qty*/")
                self.done = True
                return
            # 3c. Tensor / Matrix / Vector multiplication & scalar division chain
            if any(isinstance(m, T.TensorValueType) for m in deref_items):
                res_t, err = _tensor_mul_div_chain(op_strs, deref_items)
                if err is not None:
                    e.fail_scope(self.scope, err)
                else:
                    assert res_t is not None
                    e.narrow(res_c, res_t, self.scope, "sciw-tensor*/")
                self.done = True
                return
            # 3c00. Exact BosonicString oscillators & Virasoro operators (`*` & scalar `/`)
            if any(isinstance(m, T.OscValueType) for m in deref_items):
                oscs = [m for m in deref_items if isinstance(m, T.OscValueType)]
                sig_o = oscs[0].sig
                if any(m.sig != sig_o for m in oscs[1:]):
                    e.fail_scope(self.scope, "Cannot multiply oscillators from different BosonicString signatures")
                    self.done = True
                    return
                lifted_om: List[SYM.OscTerms] = []
                for m in deref_items:
                    if isinstance(m, T.OscValueType):
                        lifted_om.append(m.terms)
                    else:
                        cf = _extract_cfrac(m)
                        if cf is None:
                            e.fail_scope(self.scope, f"cannot multiply oscillator with {m.display()}")
                            self.done = True
                            return
                        lifted_om.append(SYM.osc_scalar(cf))
                acc_o = lifted_om[0]
                for op_s, rhs_o in zip(op_strs, lifted_om[1:]):
                    if op_s == "*":
                        acc_o = SYM.osc_mul(sig_o, acc_o, rhs_o)
                    else:
                        if len(rhs_o) == 1 and rhs_o[0][0] == () and not rhs_o[0][1].is_zero():
                            acc_o = SYM.osc_scale(acc_o, GA.CFRAC_ONE / rhs_o[0][1])
                        else:
                            e.fail_scope(self.scope, "Cannot divide oscillator by non-scalar operator")
                            self.done = True
                            return
                e.narrow(res_c, T.OscValueType(sig_o, acc_o), self.scope, "sciw-osc*/")
                self.done = True
                return
            if any(isinstance(m, T.VirValueType) for m in deref_items):
                virs = [m for m in deref_items if isinstance(m, T.VirValueType)]
                c_ch = virs[0].c_charge
                if any(m.c_charge != c_ch for m in virs[1:]):
                    e.fail_scope(self.scope, "Cannot multiply Virasoro operators with different central charges")
                    self.done = True
                    return
                lifted_vm: List[SYM.VirTerms] = []
                for m in deref_items:
                    if isinstance(m, T.VirValueType):
                        lifted_vm.append(m.terms)
                    else:
                        cf = _extract_cfrac(m)
                        if cf is None:
                            e.fail_scope(self.scope, f"cannot multiply Virasoro operator with {m.display()}")
                            self.done = True
                            return
                        lifted_vm.append(SYM.vir_scalar(cf))
                acc_v = lifted_vm[0]
                for op_s, rhs_v in zip(op_strs, lifted_vm[1:]):
                    if op_s == "*":
                        acc_v = SYM.vir_mul(c_ch, acc_v, rhs_v)
                    else:
                        if len(rhs_v) == 1 and rhs_v[0][0] == () and not rhs_v[0][1].is_zero():
                            acc_v = SYM.vir_scale(acc_v, GA.CFRAC_ONE / rhs_v[0][1])
                        else:
                            e.fail_scope(self.scope, "Cannot divide Virasoro operator by non-scalar operator")
                            self.done = True
                            return
                e.narrow(res_c, T.VirValueType(c_ch, acc_v), self.scope, "sciw-vir*/")
                self.done = True
                return
            # 3c0. Exact Complexified Clifford Algebra C ⊗ Cl(p,q,r) over Q[i]
            if any(isinstance(m, T.ExactMultivectorValueType) for m in deref_items):
                emvs = [m for m in deref_items if isinstance(m, T.ExactMultivectorValueType)]
                sig = emvs[0].sig
                if any(m.sig != sig for m in emvs[1:]):
                    e.fail_scope(self.scope, "Cannot multiply exact multivectors from different Clifford algebras")
                    self.done = True
                    return
                lifted_em: List[GA.ExactTerms] = []
                for m in deref_items:
                    if isinstance(m, T.ExactMultivectorValueType):
                        lifted_em.append(m.terms)
                    else:
                        cf = _extract_cfrac(m)
                        if cf is None:
                            e.fail_scope(self.scope, f"cannot multiply exact Multivector with {m.display()}")
                            self.done = True
                            return
                        lifted_em.append(() if cf.is_zero() else ((0, cf),))
                acc_em = lifted_em[0]
                for op_s, rhs_em in zip(op_strs, lifted_em[1:]):
                    if op_s == "*":
                        acc_em = GA.ega_gp(sig, acc_em, rhs_em)
                    else:
                        inv_er = GA.ega_inv(sig, rhs_em)
                        if inv_er is None:
                            e.fail_scope(self.scope, "Exact multivector divisor is not invertible")
                            self.done = True
                            return
                        acc_em = GA.ega_gp(sig, acc_em, inv_er)
                e.narrow(res_c, T.ExactMultivectorValueType(sig, acc_em), self.scope, "sciw-ega*/")
                self.done = True
                return
            # 3c. Multivector (Geometric Algebra) geometric product `*` & versor/scalar division `/`
            if any(isinstance(m, T.MultivectorValueType) for m in deref_items):
                mvs = [m for m in deref_items if isinstance(m, T.MultivectorValueType)]
                sig = mvs[0].sig
                if any(m.sig != sig for m in mvs[1:]):
                    e.fail_scope(self.scope, "Cannot multiply multivectors from different Clifford algebras")
                    self.done = True
                    return
                lifted_m: List[Tuple[Tuple[int, float], ...]] = []
                for m in deref_items:
                    if isinstance(m, T.MultivectorValueType):
                        lifted_m.append(m.terms)
                    else:
                        fv = _extract_sciw_f64(m)
                        if fv is None:
                            e.fail_scope(self.scope, f"cannot multiply Multivector with {m.display()}")
                            self.done = True
                            return
                        lifted_m.append(GA._clean_terms({0: _f64_to_pyfloat(fv)}))
                acc_mv = lifted_m[0]
                for op_s, rhs_mv in zip(op_strs, lifted_m[1:]):
                    if op_s == "*":
                        acc_mv = GA.ga_gp(sig, acc_mv, rhs_mv)
                    else:
                        inv_r = GA.ga_inv(sig, rhs_mv)
                        if inv_r is None:
                            e.fail_scope(self.scope, "Multivector divisor is not invertible")
                            self.done = True
                            return
                        acc_mv = GA.ga_gp(sig, acc_mv, inv_r)
                e.narrow(res_c, T.MultivectorValueType(sig, acc_mv), self.scope, "sciw-ga*/")
                self.done = True
                return
            # 3d. Exact Gaussian rational Q[i] `*`/`/` chain
            if any(isinstance(m, T.ExactComplexValueType) for m in deref_items):
                cvals = [_extract_cfrac(m) for m in deref_items]
                if all(c is not None for c in cvals):
                    acc_c = cvals[0]
                    assert acc_c is not None
                    for op_s, cv in zip(op_strs, cvals[1:]):
                        assert cv is not None
                        if op_s == "*":
                            acc_c = acc_c * cv
                        else:
                            if cv.is_zero():
                                e.fail_scope(self.scope, "complex division by zero")
                                self.done = True
                                return
                            acc_c = acc_c / cv
                    e.narrow(res_c, _cfrac_to_wtype(acc_c), self.scope, "sciw-cfrac*/")
                    self.done = True
                    return
            # 4. Float64 / promoted numeric chain (single final rounding!)
            if _wants_sciw_float_mode(deref_items):
                fvals = [_extract_sciw_f64(m) for m in deref_items]
                if all(v is not None for v in fvals):
                    e.narrow(res_c, _eval_f64_mul_div_chain(op_strs, fvals), self.scope, "sciw-f64*/")
                    self.done = True
                    return
                e.narrow(res_c, T.FLOAT64, self.scope, "sciw-f64*/-type")
                return
            # 5. Exact integer/rational chain
            fracs = [_to_exact_frac(m) for m in deref_items]
            if all(v is not None for v in fracs):
                acc_f = fracs[0]
                assert acc_f is not None
                for op_s, v in zip(op_strs, fracs[1:]):
                    assert v is not None
                    if op_s == "*":
                        acc_f *= v
                    else:
                        if v == 0:
                            e.fail_scope(self.scope, "division by zero")
                            self.done = True
                            return
                        acc_f /= v
                e.narrow(res_c, T.make_number_singleton(acc_f), self.scope, "sciw-exact*/")
                self.done = True
                return

    eng.spawn(_SciwMulDivProp(eng.next_prop_id(), scope, "SciwMulDiv(*//)"), [ops_c, vals_c, res_c])


def _wire_sciw_neg(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """Prefix unary `-x` in Scientific Wombat."""
    class _SciwNegProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or t is T.ANY:
                return
            if isinstance(t, T.IntervalValueType):
                e.narrow(res_c, T.IntervalValueType(-t.hi, -t.lo), self.scope, "sciw-neg-iv")
                self.done = True
                return
            if isinstance(t, T.TensorValueType):
                e.narrow(res_c, T.TensorValueType(t.shape, t.variance, tuple(-x for x in t.data)), self.scope, "sciw-neg-tensor")
                self.done = True
                return
            if isinstance(t, T.OscValueType):
                e.narrow(res_c, T.OscValueType(t.sig, SYM.osc_scale(t.terms, -GA.CFRAC_ONE)), self.scope, "sciw-neg-osc")
                self.done = True
                return
            if isinstance(t, T.VirValueType):
                e.narrow(res_c, T.VirValueType(t.c_charge, SYM.vir_scale(t.terms, -GA.CFRAC_ONE)), self.scope, "sciw-neg-vir")
                self.done = True
                return
            if isinstance(t, T.ExactMultivectorValueType):
                e.narrow(res_c, T.ExactMultivectorValueType(t.sig, GA.ega_scale(t.terms, -GA.CFRAC_ONE)), self.scope, "sciw-neg-ega")
                self.done = True
                return
            if isinstance(t, T.ExactComplexValueType):
                e.narrow(res_c, _cfrac_to_wtype(-t.val), self.scope, "sciw-neg-cfrac")
                self.done = True
                return
            if isinstance(t, T.MultivectorValueType):
                e.narrow(res_c, T.MultivectorValueType(t.sig, GA.ga_scale(t.terms, -1.0)), self.scope, "sciw-neg-ga")
                self.done = True
                return
            if isinstance(t, (T.PointValueType, T.AffineScalarValueType)):
                e.fail_scope(self.scope, f"Cannot negate affine torsor {t.display()} (no canonical origin)")
                self.done = True
                return
            if isinstance(t, T.QuantityValueType):
                if isinstance(t.val, float):
                    nv: Any = -t.val
                elif isinstance(t.val, T.TensorValueType):
                    nv = T.TensorValueType(t.val.shape, t.val.variance, tuple(-x for x in t.val.data))
                else:
                    nv = T.MultivectorValueType(t.val.sig, GA.ga_scale(t.val.terms, -1.0))
                e.narrow(res_c, T.QuantityValueType(t.dim, nv), self.scope, "sciw-neg-qty")
                self.done = True
                return
            if _wants_sciw_float_mode((t,)):
                fv = _extract_sciw_f64(t)
                if fv is not None:
                    if fv == "posInf":
                        e.narrow(res_c, T.make_float64_singleton("negInf"), self.scope, "sciw-neg-inf")
                    elif fv == "negInf":
                        e.narrow(res_c, T.make_float64_singleton("posInf"), self.scope, "sciw-neg-ninf")
                    elif fv == "nan":
                        e.narrow(res_c, T.make_float64_singleton("nan"), self.scope, "sciw-neg-nan")
                    else:
                        e.narrow(res_c, T.make_float64_singleton(-float(fv)), self.scope, "sciw-neg-f64")
                    self.done = True
                return
            fr = _to_exact_frac(t)
            if fr is not None:
                e.narrow(res_c, T.make_number_singleton(-fr), self.scope, "sciw-neg-exact")
                self.done = True

    eng.spawn(_SciwNegProp(eng.next_prop_id(), scope, "SciwNeg(-)"), [arg_c, res_c])


def _wire_sciw_pow(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """Scientific Wombat `a ^ b`: supports exact integer powers AND Float64 powers."""
    lc, rc = _split_pair(eng, scope, arg_c, "spowL", "spowR")

    class _SciwPowProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tl = _deref_val(e, self.scope, e.read(lc, self.scope))
            tr = _deref_val(e, self.scope, e.read(rc, self.scope))
            if self.scope.is_failed() or tl is T.ANY or tr is T.ANY:
                return
            if isinstance(tl, T.TensorValueType):
                nr = _coerce_numeric(tr)
                vr = _num_val(nr)
                if vr is not None and isinstance(vr, int):
                    res_p, err = _mat_pow(tl, vr)
                    if err is not None:
                        e.fail_scope(self.scope, err)
                    else:
                        assert res_p is not None
                        e.narrow(res_c, res_p, self.scope, "sciw-mat-pow")
                    self.done = True
                return
            if isinstance(tl, T.OscValueType):
                nr = _coerce_numeric(tr)
                vr = _num_val(nr)
                if vr is not None and isinstance(vr, int) and vr >= 0:
                    acc_op = SYM.osc_scalar(GA.CFRAC_ONE)
                    cur_op = tl.terms
                    ek = vr
                    while ek > 0:
                        if ek & 1:
                            acc_op = SYM.osc_mul(tl.sig, acc_op, cur_op)
                        ek >>= 1
                        if ek > 0:
                            cur_op = SYM.osc_mul(tl.sig, cur_op, cur_op)
                    e.narrow(res_c, T.OscValueType(tl.sig, acc_op), self.scope, "sciw-osc-pow")
                    self.done = True
                return
            if isinstance(tl, T.VirValueType):
                nr = _coerce_numeric(tr)
                vr = _num_val(nr)
                if vr is not None and isinstance(vr, int) and vr >= 0:
                    acc_vp = SYM.vir_scalar(GA.CFRAC_ONE)
                    cur_vp = tl.terms
                    ek = vr
                    while ek > 0:
                        if ek & 1:
                            acc_vp = SYM.vir_mul(tl.c_charge, acc_vp, cur_vp)
                        ek >>= 1
                        if ek > 0:
                            cur_vp = SYM.vir_mul(tl.c_charge, cur_vp, cur_vp)
                    e.narrow(res_c, T.VirValueType(tl.c_charge, acc_vp), self.scope, "sciw-vir-pow")
                    self.done = True
                return
            if isinstance(tl, T.ExactMultivectorValueType):
                nr = _coerce_numeric(tr)
                vr = _num_val(nr)
                if vr is not None and isinstance(vr, int):
                    out_ep = GA.ega_pow(tl.sig, tl.terms, vr)
                    if out_ep is None:
                        e.fail_scope(self.scope, "Exact multivector is not invertible for negative power")
                    else:
                        e.narrow(res_c, T.ExactMultivectorValueType(tl.sig, out_ep), self.scope, "sciw-ega-pow")
                    self.done = True
                return
            if isinstance(tl, T.ExactComplexValueType):
                nr = _coerce_numeric(tr)
                vr = _num_val(nr)
                if vr is not None and isinstance(vr, int):
                    if vr < 0 and tl.val.is_zero():
                        e.fail_scope(self.scope, "0 to negative power")
                        self.done = True
                        return
                    base_c = GA.CFRAC_ONE / tl.val if vr < 0 else tl.val
                    exp_c = -vr if vr < 0 else vr
                    acc_c = GA.CFRAC_ONE
                    cur_c = base_c
                    while exp_c > 0:
                        if exp_c & 1:
                            acc_c = acc_c * cur_c
                        exp_c >>= 1
                        if exp_c > 0:
                            cur_c = cur_c * cur_c
                    e.narrow(res_c, _cfrac_to_wtype(acc_c), self.scope, "sciw-cfrac-pow")
                    self.done = True
                return
            if isinstance(tl, T.MultivectorValueType):
                nr = _coerce_numeric(tr)
                vr = _num_val(nr)
                if vr is not None and isinstance(vr, int):
                    out_p = GA.ga_pow(tl.sig, tl.terms, vr)
                    if out_p is None:
                        e.fail_scope(self.scope, "Multivector is not invertible for negative power")
                    else:
                        e.narrow(res_c, T.MultivectorValueType(tl.sig, out_p), self.scope, "sciw-ga-pow")
                    self.done = True
                return
            if isinstance(tl, T.QuantityValueType):
                nr = _coerce_numeric(tr)
                vr = _num_val(nr)
                if vr is not None and isinstance(vr, int):
                    new_dim = tuple(d * vr for d in tl.dim)
                    if isinstance(tl.val, float):
                        try:
                            new_val: Any = tl.val ** vr
                        except ZeroDivisionError:
                            new_val = math.inf
                    elif isinstance(tl.val, T.TensorValueType):
                        p_t, err = _mat_pow(tl.val, vr)
                        if err is not None:
                            e.fail_scope(self.scope, err)
                            self.done = True
                            return
                        new_val = p_t
                    else:
                        p_m = GA.ga_pow(tl.val.sig, tl.val.terms, vr)
                        if p_m is None:
                            e.fail_scope(self.scope, "Multivector quantity not invertible for negative power")
                            self.done = True
                            return
                        new_val = T.MultivectorValueType(tl.val.sig, p_m)
                    e.narrow(res_c, _wrap_qty(new_dim, new_val), self.scope, "sciw-qty-pow")
                    self.done = True
                return
            if _wants_sciw_float_mode((tl, tr)):
                fl, fr = _extract_sciw_f64(tl), _extract_sciw_f64(tr)
                if fl is not None and fr is not None:
                    a, b = _f64_to_pyfloat(fl), _f64_to_pyfloat(fr)
                    try:
                        res_v = a ** b
                        out_f = math.nan if isinstance(res_v, complex) else float(res_v)
                    except ZeroDivisionError:
                        out_f = math.inf
                    except OverflowError:
                        out_f = math.inf
                    except ValueError:
                        out_f = math.nan
                    e.narrow(res_c, T.make_float64_singleton(out_f), self.scope, "sciw-pow-f64")
                    self.done = True
                return
            nl, nr = _coerce_numeric(tl), _coerce_numeric(tr)
            vl, vr = _num_val(nl), _num_val(nr)
            if vl is not None and vr is not None:
                if isinstance(vr, int):
                    if vr < 0 and vl == 0:
                        e.fail_scope(self.scope, "0 to negative power")
                        self.done = True
                        return
                    val = Fraction(vl) ** vr if vr < 0 else vl ** vr
                    e.narrow(res_c, T.make_number_singleton(val), self.scope, "sciw-pow-exact")
                else:
                    out_f = float(vl) ** float(vr)
                    e.narrow(res_c, T.make_float64_singleton(math.nan if isinstance(out_f, complex) else float(out_f)), self.scope, "sciw-pow-frac")
                self.done = True

    eng.spawn(_SciwPowProp(eng.next_prop_id(), scope, "SciwPow(^)"), [lc, rc, res_c])


def _make_unary_math_wire(name: str, fn: Any, preserve_exact_abs: bool = False):
    def _wire(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        class _MathUnaryProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
                if self.scope.is_failed() or t is T.ANY:
                    return
                if preserve_exact_abs and not _wants_sciw_float_mode((t,)):
                    fr = _to_exact_frac(t)
                    if fr is not None:
                        e.narrow(res_c, T.make_number_singleton(abs(fr)), self.scope, "math-abs-exact")
                        self.done = True
                        return
                if name == "exp" and isinstance(t, T.MultivectorValueType):
                    e.narrow(res_c, T.MultivectorValueType(t.sig, GA.ga_exp(t.sig, t.terms)), self.scope, "ga-exp")
                    self.done = True
                    return
                if name == "abs" and isinstance(t, T.MultivectorValueType):
                    e.narrow(res_c, T.make_float64_singleton(GA.ga_norm(t.sig, t.terms)), self.scope, "ga-abs")
                    self.done = True
                    return
                if isinstance(t, T.QuantityValueType):
                    if name == "abs":
                        if isinstance(t.val, float):
                            e.narrow(res_c, _wrap_qty(t.dim, abs(t.val)), self.scope, "qty-abs")
                        elif isinstance(t.val, T.MultivectorValueType):
                            e.narrow(res_c, _wrap_qty(t.dim, GA.ga_norm(t.val.sig, t.val.terms)), self.scope, "qty-abs-ga")
                        else:
                            e.narrow(res_c, _wrap_qty(t.dim, math.sqrt(math.fsum(x * x for x in t.val.data))), self.scope, "qty-abs-t")
                        self.done = True
                        return
                    if name == "sqrt" and isinstance(t.val, float):
                        if any((d % 2) != 0 for d in t.dim):
                            e.fail_scope(self.scope, f"sqrt requires even dimension exponents, got [{T.format_si_dim(t.dim)}]")
                        else:
                            half_dim = tuple(d // 2 for d in t.dim)
                            e.narrow(res_c, _wrap_qty(half_dim, math.sqrt(t.val) if t.val >= 0 else math.nan), self.scope, "qty-sqrt")
                        self.done = True
                        return
                    e.fail_scope(self.scope, f"Math function '{name}' requires a dimensionless argument, got [{T.format_si_dim(t.dim)}]")
                    self.done = True
                    return
                fv = _extract_sciw_f64(t)
                if fv is not None:
                    x = _f64_to_pyfloat(fv)
                    try:
                        out = fn(x)
                    except ValueError:
                        out = math.nan if (name != "log" or x < 0.0) else -math.inf
                    except OverflowError:
                        out = math.inf
                    e.narrow(res_c, T.make_float64_singleton(out), self.scope, f"math-{name}")
                    self.done = True

        eng.spawn(_MathUnaryProp(eng.next_prop_id(), scope, f"Math.{name}"), [arg_c, res_c])

    return _wire


def _wire_math_atan2(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    yc, xc = _split_pair(eng, scope, arg_c, "atan2Y", "atan2X")

    class _Atan2Prop(E.Propagator):
        def step(self, e: E.Engine) -> None:
            ty = _deref_val(e, self.scope, e.read(yc, self.scope))
            tx = _deref_val(e, self.scope, e.read(xc, self.scope))
            if self.scope.is_failed() or ty is T.ANY or tx is T.ANY:
                return
            fy, fx = _extract_sciw_f64(ty), _extract_sciw_f64(tx)
            if fy is not None and fx is not None:
                e.narrow(res_c, T.make_float64_singleton(math.atan2(_f64_to_pyfloat(fy), _f64_to_pyfloat(fx))), self.scope, "math-atan2")
                self.done = True

    eng.spawn(_Atan2Prop(eng.next_prop_id(), scope, "Math.atan2"), [yc, xc, res_c])


# ---------------------------------------------------------------------------
# Vectors, Matrices, and Rank-(p, q) Tensors (`wlib/spec/linalg.wh`, `sciw.wh`)
# ---------------------------------------------------------------------------

def _extract_int_val(t: T.WType) -> Optional[int]:
    if isinstance(t, T.ConstantType):
        p = T.parse_constant(T.INT, t.raw)
        if isinstance(p, T.SingletonType) and isinstance(p.value, int):
            return p.value
        return None
    if isinstance(t, T.SingletonType) and isinstance(t.value, int) and t.base in (T.NAT, T.INT):
        return t.value
    return None


def _extract_float_list(t: T.WType) -> Optional[List[float]]:
    if isinstance(t, T.SingletonType) and isinstance(t.base, T.ListType):
        out: List[float] = []
        for el in t.value:
            fv = _extract_sciw_f64(el) if isinstance(el, T.WType) else None
            if fv is None:
                return None
            out.append(_f64_to_pyfloat(fv))
        return out
    return None


def _tensor_add_sub_chain(
    op_strs: List[str],
    tensors: Tuple[T.TensorValueType, ...],
) -> Tuple[Optional[T.TensorValueType], Optional[str]]:
    shape = tensors[0].shape
    var = tensors[0].variance
    for t in tensors[1:]:
        if t.shape != shape:
            return None, f"Tensor shape mismatch in '+'/'-': {shape} vs {t.shape}"
        if t.variance != var:
            return None, f"Tensor variance mismatch in '+'/'-': {var} vs {t.variance}"
    n = len(tensors[0].data)
    out: List[float] = []
    for idx in range(n):
        terms = [tensors[0].data[idx]]
        for op_s, t in zip(op_strs, tensors[1:]):
            terms.append(t.data[idx] if op_s == "+" else -t.data[idx])
        out.append(math.fsum(terms))
    return T.TensorValueType(shape, var, tuple(out)), None


def _tensor_mul_pair(a: T.WType, b: T.WType) -> Tuple[Optional[T.WType], Optional[str]]:
    # Scalar * Tensor or Tensor * Scalar
    if isinstance(a, T.TensorValueType) and not isinstance(b, T.TensorValueType):
        fb = _extract_sciw_f64(b)
        if fb is None:
            return None, f"cannot multiply Tensor by {b.display()}"
        s = _f64_to_pyfloat(fb)
        return T.TensorValueType(a.shape, a.variance, tuple(x * s for x in a.data)), None
    if isinstance(b, T.TensorValueType) and not isinstance(a, T.TensorValueType):
        fa = _extract_sciw_f64(a)
        if fa is None:
            return None, f"cannot multiply {a.display()} by Tensor"
        s = _f64_to_pyfloat(fa)
        return T.TensorValueType(b.shape, b.variance, tuple(s * x for x in b.data)), None
    if not (isinstance(a, T.TensorValueType) and isinstance(b, T.TensorValueType)):
        # Both became scalars mid-chain (e.g. covec * vec * scalar)
        fa, fb = _extract_sciw_f64(a), _extract_sciw_f64(b)
        if fa is not None and fb is not None:
            return T.make_float64_singleton(_f64_to_pyfloat(fa) * _f64_to_pyfloat(fb)), None
        return None, f"cannot multiply {a.display()} and {b.display()}"

    # Matrix (m, k) * Matrix (k, p) -> Matrix (m, p)
    if a.rank == 2 and b.rank == 2:
        m, k1 = a.shape
        k2, p = b.shape
        if k1 != k2:
            return None, f"Matrix multiplication shape mismatch: {a.shape} * {b.shape}"
        if a.variance[1] == b.variance[0]:
            return None, f"Matrix multiplication variance mismatch: {a.variance} * {b.variance}"
        out = [
            math.fsum(a.data[i * k1 + r] * b.data[r * p + j] for r in range(k1))
            for i in range(m)
            for j in range(p)
        ]
        return T.TensorValueType((m, p), (a.variance[0], b.variance[1]), tuple(out)), None

    # Matrix (m, k) * Vec (k,) -> Vec (m,)
    if a.rank == 2 and b.rank == 1:
        m, k1 = a.shape
        k2 = b.shape[0]
        if k1 != k2:
            return None, f"Matrix-vector shape mismatch: {a.shape} * {b.shape}"
        if a.variance[1] == b.variance[0]:
            return None, f"Matrix-vector variance mismatch: {a.variance} * {b.variance}"
        out = [math.fsum(a.data[i * k1 + r] * b.data[r] for r in range(k1)) for i in range(m)]
        return T.TensorValueType((m,), (a.variance[0],), tuple(out)), None

    # Covec (k,) * Matrix (k, n) -> Covec (n,)
    if a.rank == 1 and b.rank == 2:
        k1 = a.shape[0]
        k2, n = b.shape
        if k1 != k2:
            return None, f"Covector-matrix shape mismatch: {a.shape} * {b.shape}"
        if a.variance[0] == b.variance[0]:
            return None, f"Covector-matrix variance mismatch: {a.variance} * {b.variance}"
        out = [math.fsum(a.data[r] * b.data[r * n + j] for r in range(k1)) for j in range(n)]
        return T.TensorValueType((n,), (b.variance[1],), tuple(out)), None

    # Covec (k,) * Vec (k,) -> Scalar (natural dual pairing!)
    if a.rank == 1 and b.rank == 1:
        if a.shape != b.shape:
            return None, f"Vector pairing shape mismatch: {a.shape} * {b.shape}"
        if a.variance[0] == b.variance[0]:
            return None, f"Cannot multiply two {a.variance[0]} vectors with '*'; use dot(u, v) / '·' or covec"
        return T.make_float64_singleton(math.fsum(x * y for x, y in zip(a.data, b.data))), None

    return None, f"Unsupported '*' for tensor ranks {a.rank} and {b.rank}; use '⊗', contract, or einsum"


def _tensor_mul_div_chain(
    op_strs: List[str],
    items: Tuple[T.WType, ...],
) -> Tuple[Optional[T.WType], Optional[str]]:
    acc: T.WType = items[0]
    for op_s, rhs in zip(op_strs, items[1:]):
        if op_s == "*":
            nxt, err = _tensor_mul_pair(acc, rhs)
            if err is not None:
                return None, err
            assert nxt is not None
            acc = nxt
        else:  # "/"
            if isinstance(rhs, T.TensorValueType):
                return None, "Cannot divide by a Tensor/Matrix with '/'; use A \\ b or A * inv(B)"
            fr = _extract_sciw_f64(rhs)
            if fr is None:
                return None, f"cannot divide Tensor by {rhs.display()}"
            s = _f64_to_pyfloat(fr)
            if isinstance(acc, T.TensorValueType):
                acc = T.TensorValueType(acc.shape, acc.variance, tuple(x / s for x in acc.data))
            else:
                fa = _extract_sciw_f64(acc)
                if fa is None:
                    return None, f"cannot divide {acc.display()} by {rhs.display()}"
                acc = T.make_float64_singleton(_f64_to_pyfloat(fa) / s)
    return acc, None


def _mat_eye(n: int) -> T.TensorValueType:
    data = tuple(1.0 if i == j else 0.0 for i in range(n) for j in range(n))
    return T.TensorValueType((n, n), ("up", "down"), data)


def _mat_solve(A: T.TensorValueType, B: T.TensorValueType) -> Tuple[Optional[T.TensorValueType], Optional[str]]:
    """Solve `A * X = B` via Gaussian elimination with partial pivoting."""
    if A.rank != 2 or A.shape[0] != A.shape[1]:
        return None, f"Linear solve A \\ b requires square Matrix A, got shape {A.shape}"
    n = A.shape[0]
    if B.rank == 1:
        if B.shape[0] != n:
            return None, f"Linear solve shape mismatch: A is {A.shape}, b is {B.shape}"
        k = 1
        rhs_cols = [[B.data[i]] for i in range(n)]
    elif B.rank == 2:
        if B.shape[0] != n:
            return None, f"Linear solve shape mismatch: A is {A.shape}, B is {B.shape}"
        k = B.shape[1]
        rhs_cols = [[B.data[i * k + j] for j in range(k)] for i in range(n)]
    else:
        return None, f"Linear solve RHS must be rank 1 or 2, got rank {B.rank}"

    M = [[A.data[i * n + j] for j in range(n)] + rhs_cols[i] for i in range(n)]
    for col in range(n):
        piv_row = max(range(col, n), key=lambda r: abs(M[r][col]))
        piv = M[piv_row][col]
        if abs(piv) < 1e-14:
            return None, "Singular matrix in linear solve / inv"
        if piv_row != col:
            M[col], M[piv_row] = M[piv_row], M[col]
        for r in range(col + 1, n):
            factor = M[r][col] / M[col][col]
            if factor != 0.0:
                for c in range(col, n + k):
                    M[r][c] -= factor * M[col][c]

    X = [[0.0] * k for _ in range(n)]
    for i in range(n - 1, -1, -1):
        diag = M[i][i]
        for j in range(k):
            s = math.fsum(M[i][c] * X[c][j] for c in range(i + 1, n))
            X[i][j] = (M[i][n + j] - s) / diag

    if B.rank == 1:
        return T.TensorValueType((n,), ("up",), tuple(X[i][0] for i in range(n))), None
    return T.TensorValueType((n, k), ("up", "down"), tuple(X[i][j] for i in range(n) for j in range(k))), None


def _mat_det(A: T.TensorValueType) -> Tuple[Optional[float], Optional[str]]:
    if A.rank != 2 or A.shape[0] != A.shape[1]:
        return None, f"det requires a square Matrix, got shape {A.shape}"
    n = A.shape[0]
    if n == 0:
        return 1.0, None
    M = [[A.data[i * n + j] for j in range(n)] for i in range(n)]
    sign = 1.0
    for col in range(n):
        piv_row = max(range(col, n), key=lambda r: abs(M[r][col]))
        piv = M[piv_row][col]
        if abs(piv) < 1e-15:
            return 0.0, None
        if piv_row != col:
            M[col], M[piv_row] = M[piv_row], M[col]
            sign = -sign
        for r in range(col + 1, n):
            factor = M[r][col] / M[col][col]
            if factor != 0.0:
                for c in range(col, n):
                    M[r][c] -= factor * M[col][c]
    prod = sign
    for i in range(n):
        prod *= M[i][i]
    return prod, None


def _mat_pow(A: T.TensorValueType, k: int) -> Tuple[Optional[T.TensorValueType], Optional[str]]:
    if A.rank != 2 or A.shape[0] != A.shape[1]:
        return None, f"Matrix power requires square Matrix, got shape {A.shape}"
    n = A.shape[0]
    if k == 0:
        return _mat_eye(n), None
    base = A
    exp_k = k
    if k < 0:
        inv_a, err = _mat_solve(A, _mat_eye(n))
        if err is not None:
            return None, err
        assert inv_a is not None
        base = inv_a
        exp_k = -k
    acc = _mat_eye(n)
    cur = base
    while exp_k > 0:
        if exp_k & 1:
            nxt, err = _tensor_mul_pair(acc, cur)
            if err is not None:
                return None, err
            assert isinstance(nxt, T.TensorValueType)
            acc = nxt
        exp_k >>= 1
        if exp_k > 0:
            nxt, err = _tensor_mul_pair(cur, cur)
            if err is not None:
                return None, err
            assert isinstance(nxt, T.TensorValueType)
            cur = nxt
    return acc, None


def _iter_shape_indices(shape: Tuple[int, ...]):
    if not shape:
        yield ()
        return
    for i in range(shape[0]):
        for rest in _iter_shape_indices(shape[1:]):
            yield (i,) + rest


def _tensor_contract(
    ten: T.TensorValueType,
    ax1: int,
    ax2: int,
) -> Tuple[Optional[T.WType], Optional[str]]:
    if ax1 == ax2 or not (0 <= ax1 < ten.rank and 0 <= ax2 < ten.rank):
        return None, f"contract axes ({ax1}, {ax2}) out of range for rank {ten.rank}"
    if ten.shape[ax1] != ten.shape[ax2]:
        return None, f"contract axis sizes disagree: {ten.shape[ax1]} vs {ten.shape[ax2]}"
    if ten.variance[ax1] == ten.variance[ax2]:
        return None, f"contract requires opposite variances (up vs down), got ({ten.variance[ax1]}, {ten.variance[ax2]}); use metric raiseIdx/lowerIdx"
    lo, hi = (ax1, ax2) if ax1 < ax2 else (ax2, ax1)
    dim = ten.shape[lo]
    out_shape = tuple(d for idx, d in enumerate(ten.shape) if idx not in (lo, hi))
    out_var = tuple(v for idx, v in enumerate(ten.variance) if idx not in (lo, hi))
    out_data: List[float] = []
    for rem_idx in _iter_shape_indices(out_shape):
        terms: List[float] = []
        for k in range(dim):
            full: List[int] = []
            ri = 0
            for ax in range(ten.rank):
                if ax == lo or ax == hi:
                    full.append(k)
                else:
                    full.append(rem_idx[ri])
                    ri += 1
            terms.append(ten.get_entry(tuple(full)))
        out_data.append(math.fsum(terms))
    if not out_shape:
        return T.make_float64_singleton(out_data[0]), None
    return T.TensorValueType(out_shape, out_var, tuple(out_data)), None


def _tensor_raise_or_lower(
    metric: T.TensorValueType,
    ten: T.TensorValueType,
    axis: int,
    want_var: str,
) -> Tuple[Optional[T.TensorValueType], Optional[str]]:
    expected_m_var = ("up", "up") if want_var == "up" else ("down", "down")
    expected_src_var = "down" if want_var == "up" else "up"
    if metric.rank != 2 or metric.shape[0] != metric.shape[1]:
        return None, f"Metric tensor must be square rank-2, got shape {metric.shape}"
    if metric.variance != expected_m_var:
        return None, f"Metric tensor for {'raiseIdx' if want_var == 'up' else 'lowerIdx'} must have variance {expected_m_var}, got {metric.variance}"
    if not (0 <= axis < ten.rank):
        return None, f"axis {axis} out of range for tensor of rank {ten.rank}"
    if ten.variance[axis] != expected_src_var:
        return None, f"axis {axis} already has variance '{ten.variance[axis]}', expected '{expected_src_var}'"
    n = metric.shape[0]
    if ten.shape[axis] != n:
        return None, f"Metric dimension {n} disagrees with tensor axis {axis} size {ten.shape[axis]}"
    out_var = tuple(want_var if ax == axis else v for ax, v in enumerate(ten.variance))
    out_data: List[float] = []
    for out_idx in _iter_shape_indices(ten.shape):
        i = out_idx[axis]
        terms: List[float] = []
        for j in range(n):
            src_idx = tuple(j if ax == axis else out_idx[ax] for ax in range(ten.rank))
            terms.append(metric.data[i * n + j] * ten.get_entry(src_idx))
        out_data.append(math.fsum(terms))
    return T.TensorValueType(ten.shape, out_var, tuple(out_data)), None


def _tensor_einsum(
    spec: str,
    tensors: List[T.TensorValueType],
) -> Tuple[Optional[T.WType], Optional[str]]:
    clean = spec.replace(" ", "")
    if "->" in clean:
        lhs_s, out_s = clean.split("->", 1)
    else:
        lhs_s = clean
        # Standard implicit einsum output: sorted labels appearing once
        counts: Dict[str, int] = {}
        for ch in lhs_s.replace(",", ""):
            counts[ch] = counts.get(ch, 0) + 1
        out_s = "".join(sorted(k for k, c in counts.items() if c == 1))
    in_subs = lhs_s.split(",") if lhs_s else []
    if len(in_subs) != len(tensors):
        return None, f"einsum expected {len(in_subs)} tensors for '{spec}', got {len(tensors)}"
    dim_map: Dict[str, int] = {}
    var_map: Dict[str, str] = {}
    for ti, (sub, ten) in enumerate(zip(in_subs, tensors)):
        if len(sub) != ten.rank:
            return None, f"einsum input #{ti} subscript '{sub}' does not match rank {ten.rank}"
        for ax, ch in enumerate(sub):
            d = ten.shape[ax]
            if ch in dim_map and dim_map[ch] != d:
                return None, f"einsum dimension mismatch on index '{ch}': {dim_map[ch]} vs {d}"
            dim_map[ch] = d
            if ch not in var_map:
                var_map[ch] = ten.variance[ax]
    for ch in out_s:
        if ch not in dim_map:
            return None, f"einsum output index '{ch}' does not appear in inputs"
    contract_labels = [ch for ch in dim_map if ch not in out_s]
    out_shape = tuple(dim_map[ch] for ch in out_s)
    out_var = tuple(var_map[ch] for ch in out_s)
    contract_shape = tuple(dim_map[ch] for ch in contract_labels)
    out_data: List[float] = []
    for o_vals in _iter_shape_indices(out_shape):
        env_idx: Dict[str, int] = dict(zip(out_s, o_vals))
        terms: List[float] = []
        for c_vals in _iter_shape_indices(contract_shape):
            for ch, val in zip(contract_labels, c_vals):
                env_idx[ch] = val
            prod = 1.0
            for sub, ten in zip(in_subs, tensors):
                prod *= ten.get_entry(tuple(env_idx[ch] for ch in sub))
            terms.append(prod)
        out_data.append(math.fsum(terms))
    if not out_shape:
        return T.make_float64_singleton(out_data[0]), None
    return T.TensorValueType(out_shape, out_var, tuple(out_data)), None


def _wire_vec_ctor(variance_tag: str):
    def _wire(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        class _VecProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                at = e.read(arg_c, self.scope)
                if at is T.ANY:
                    return
                vals = _extract_float_list(at)
                if vals is None:
                    return
                e.narrow(res_c, T.TensorValueType((len(vals),), (variance_tag,), tuple(vals)), self.scope, variance_tag)
                self.done = True
        eng.spawn(_VecProp(eng.next_prop_id(), scope, f"Ctor({variance_tag})"), [arg_c, res_c])
    return _wire


def _wire_mat_ctor(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _MatProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            at = e.read(arg_c, self.scope)
            if at is T.ANY:
                return
            if isinstance(at, T.SingletonType) and isinstance(at.base, T.ListType):
                rows_raw = at.value
                if not rows_raw:
                    e.fail_scope(self.scope, "mat requires at least one row")
                    self.done = True
                    return
                parsed_rows: List[List[float]] = []
                for row_w in rows_raw:
                    if not isinstance(row_w, T.WType):
                        return
                    rv = _extract_float_list(row_w)
                    if rv is None:
                        return
                    parsed_rows.append(rv)
                ncols = len(parsed_rows[0])
                if any(len(r) != ncols for r in parsed_rows):
                    e.fail_scope(self.scope, "mat rows must all have equal length")
                    self.done = True
                    return
                flat = tuple(x for r in parsed_rows for x in r)
                e.narrow(res_c, T.TensorValueType((len(parsed_rows), ncols), ("up", "down"), flat), self.scope, "mat")
                self.done = True
    eng.spawn(_MatProp(eng.next_prop_id(), scope, "mat"), [arg_c, res_c])


def _wire_eye(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _EyeProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or t is T.ANY:
                return
            n = _extract_int_val(t)
            if n is not None:
                if n < 0:
                    e.fail_scope(self.scope, f"eye size must be >= 0, got {n}")
                else:
                    e.narrow(res_c, _mat_eye(n), self.scope, "eye")
                self.done = True
    eng.spawn(_EyeProp(eng.next_prop_id(), scope, "eye"), [arg_c, res_c])


def _wire_zeros(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _ZerosProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            at = e.read(arg_c, self.scope)
            if at is T.ANY:
                return
            if isinstance(at, T.TupleType) and len(at.members) == 2:
                m, n = _extract_int_val(at.members[0]), _extract_int_val(at.members[1])
                if m is not None and n is not None:
                    e.narrow(res_c, T.TensorValueType((m, n), ("up", "down"), (0.0,) * (m * n)), self.scope, "zeros2")
                    self.done = True
                return
            if isinstance(at, T.SingletonType) and isinstance(at.base, T.ListType):
                dims = [_extract_int_val(el) for el in at.value]
                if all(d is not None for d in dims):
                    sh = tuple(d for d in dims if d is not None)
                    tot = 1
                    for d in sh:
                        tot *= d
                    var = ("up", "down") if len(sh) == 2 else ("up",) * len(sh)
                    e.narrow(res_c, T.TensorValueType(sh, var, (0.0,) * tot), self.scope, "zerosN")
                    self.done = True
                return
            n1 = _extract_int_val(at)
            if n1 is not None:
                e.narrow(res_c, T.TensorValueType((n1,), ("up",), (0.0,) * n1), self.scope, "zeros1")
                self.done = True
    eng.spawn(_ZerosProp(eng.next_prop_id(), scope, "zeros"), [arg_c, res_c])


def _wire_tensor_ctor(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`tensor(shapeList, varianceList, flatDataList)` -> `TensorValueType`."""
    class _TensorCtorProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            at = e.read(arg_c, self.scope)
            if not (isinstance(at, T.TupleType) and len(at.members) == 3):
                return
            sh_w, var_w, data_w = at.members
            if not (isinstance(sh_w, T.SingletonType) and isinstance(sh_w.base, T.ListType)):
                return
            if not (isinstance(var_w, T.SingletonType) and isinstance(var_w.base, T.ListType)):
                return
            dims = [_extract_int_val(el) for el in sh_w.value]
            if any(d is None for d in dims):
                return
            sh = tuple(d for d in dims if d is not None)
            vlist: List[str] = []
            for el in var_w.value:
                s = _coerce_string(el) if isinstance(el, T.WType) else None
                if not (isinstance(s, T.SingletonType) and s.base is T.STRING and s.value in ("up", "down")):
                    e.fail_scope(self.scope, f"tensor variance entries must be 'up' or 'down', got {el}")
                    self.done = True
                    return
                vlist.append(s.value)
            fdata = _extract_float_list(data_w)
            if fdata is None:
                return
            if len(sh) != len(vlist):
                e.fail_scope(self.scope, f"tensor shape length {len(sh)} != variance length {len(vlist)}")
                self.done = True
                return
            expected_n = 1
            for d in sh:
                expected_n *= d
            if len(fdata) != expected_n:
                e.fail_scope(self.scope, f"tensor data length {len(fdata)} != product of shape {sh} ({expected_n})")
                self.done = True
                return
            e.narrow(res_c, T.TensorValueType(sh, tuple(vlist), tuple(fdata)), self.scope, "tensor")
            self.done = True
    eng.spawn(_TensorCtorProp(eng.next_prop_id(), scope, "tensor"), [arg_c, res_c])


def _wire_linear_solve(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    lc, rc = _split_pair(eng, scope, arg_c, "solveA", "solveB")

    class _SolveProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            ta = _deref_val(e, self.scope, e.read(lc, self.scope))
            tb = _deref_val(e, self.scope, e.read(rc, self.scope))
            if self.scope.is_failed() or ta is T.ANY or tb is T.ANY:
                return
            if isinstance(ta, T.TensorValueType) and isinstance(tb, T.TensorValueType):
                sol, err = _mat_solve(ta, tb)
                if err is not None:
                    e.fail_scope(self.scope, err)
                else:
                    assert sol is not None
                    e.narrow(res_c, sol, self.scope, "solve")
                self.done = True
    eng.spawn(_SolveProp(eng.next_prop_id(), scope, "LinearSolve(\\)"), [lc, rc, res_c])


def _wire_transpose(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _TransProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or t is T.ANY:
                return
            if isinstance(t, T.TensorValueType):
                if t.rank != 2:
                    e.fail_scope(self.scope, f"transpose requires rank-2 Matrix, got rank {t.rank}")
                else:
                    m, n = t.shape
                    data = tuple(t.data[i * n + j] for j in range(n) for i in range(m))
                    e.narrow(res_c, T.TensorValueType((n, m), t.variance, data), self.scope, "transpose")
                self.done = True
    eng.spawn(_TransProp(eng.next_prop_id(), scope, "transpose"), [arg_c, res_c])


def _wire_trace(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _TraceProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or t is T.ANY:
                return
            if isinstance(t, T.TensorValueType):
                if t.rank != 2 or t.shape[0] != t.shape[1]:
                    e.fail_scope(self.scope, f"trace requires square Matrix, got shape {t.shape}")
                else:
                    n = t.shape[0]
                    e.narrow(res_c, T.make_float64_singleton(math.fsum(t.data[i * n + i] for i in range(n))), self.scope, "trace")
                self.done = True
    eng.spawn(_TraceProp(eng.next_prop_id(), scope, "trace"), [arg_c, res_c])


def _wire_det(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _DetProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or t is T.ANY:
                return
            if isinstance(t, T.TensorValueType):
                d, err = _mat_det(t)
                if err is not None:
                    e.fail_scope(self.scope, err)
                else:
                    assert d is not None
                    e.narrow(res_c, T.make_float64_singleton(d), self.scope, "det")
                self.done = True
    eng.spawn(_DetProp(eng.next_prop_id(), scope, "det"), [arg_c, res_c])


def _wire_inv(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _InvProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or t is T.ANY:
                return
            if isinstance(t, T.TensorValueType):
                if t.rank != 2 or t.shape[0] != t.shape[1]:
                    e.fail_scope(self.scope, f"inv requires square Matrix, got shape {t.shape}")
                    self.done = True
                    return
                sol, err = _mat_solve(t, _mat_eye(t.shape[0]))
                if err is not None:
                    e.fail_scope(self.scope, err)
                else:
                    assert sol is not None
                    e.narrow(res_c, sol, self.scope, "inv")
                self.done = True
                return
            if isinstance(t, T.ExactMultivectorValueType):
                inv_em = GA.ega_inv(t.sig, t.terms)
                if inv_em is None:
                    e.fail_scope(self.scope, f"Exact multivector {t.display()} is not invertible")
                else:
                    e.narrow(res_c, T.ExactMultivectorValueType(t.sig, inv_em), self.scope, "ega-inv")
                self.done = True
                return
            if isinstance(t, T.ExactComplexValueType):
                if t.val.is_zero():
                    e.fail_scope(self.scope, "Cannot invert zero complex number")
                else:
                    e.narrow(res_c, _cfrac_to_wtype(GA.CFRAC_ONE / t.val), self.scope, "cfrac-inv")
                self.done = True
                return
            if isinstance(t, T.MultivectorValueType):
                inv_m = GA.ga_inv(t.sig, t.terms)
                if inv_m is None:
                    e.fail_scope(self.scope, f"Multivector {t.display()} is not invertible")
                else:
                    e.narrow(res_c, T.MultivectorValueType(t.sig, inv_m), self.scope, "ga-inv")
                self.done = True
    eng.spawn(_InvProp(eng.next_prop_id(), scope, "inv"), [arg_c, res_c])


def _wire_dot(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    lc, rc = _split_pair(eng, scope, arg_c, "dotL", "dotR")

    class _DotProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tl = _deref_val(e, self.scope, e.read(lc, self.scope))
            tr = _deref_val(e, self.scope, e.read(rc, self.scope))
            if self.scope.is_failed() or tl is T.ANY or tr is T.ANY:
                return
            if isinstance(tl, T.TensorValueType) and isinstance(tr, T.TensorValueType):
                if tl.shape != tr.shape:
                    e.fail_scope(self.scope, f"dot shape mismatch: {tl.shape} vs {tr.shape}")
                else:
                    e.narrow(res_c, T.make_float64_singleton(math.fsum(x * y for x, y in zip(tl.data, tr.data))), self.scope, "dot")
                self.done = True
                return
            if isinstance(tl, T.QuantityValueType) or isinstance(tr, T.QuantityValueType):
                d1, v1 = (tl.dim, tl.val) if isinstance(tl, T.QuantityValueType) else (T.DIM_ZERO, tl)
                d2, v2 = (tr.dim, tr.val) if isinstance(tr, T.QuantityValueType) else (T.DIM_ZERO, tr)
                d_out = _dim_add(d1, d2)
                if isinstance(v1, T.TensorValueType) and isinstance(v2, T.TensorValueType):
                    if v1.shape != v2.shape:
                        e.fail_scope(self.scope, f"dot shape mismatch: {v1.shape} vs {v2.shape}")
                    else:
                        e.narrow(res_c, _wrap_qty(d_out, math.fsum(x * y for x, y in zip(v1.data, v2.data))), self.scope, "qty-dot")
                    self.done = True
                    return
                if isinstance(v1, T.MultivectorValueType) and isinstance(v2, T.MultivectorValueType):
                    if v1.sig != v2.sig:
                        e.fail_scope(self.scope, "GA inner product algebra mismatch")
                    else:
                        rt = GA.ga_inner(v1.sig, v1.terms, v2.terms)
                        if not rt:
                            e.narrow(res_c, _wrap_qty(d_out, 0.0), self.scope, "qty-ga-dot0")
                        elif len(rt) == 1 and rt[0][0] == 0:
                            e.narrow(res_c, _wrap_qty(d_out, rt[0][1]), self.scope, "qty-ga-dot-s")
                        else:
                            e.narrow(res_c, _wrap_qty(d_out, T.MultivectorValueType(v1.sig, rt)), self.scope, "qty-ga-dot-mv")
                    self.done = True
                    return
            if isinstance(tl, T.ExactMultivectorValueType) and isinstance(tr, T.ExactMultivectorValueType):
                if tl.sig != tr.sig:
                    e.fail_scope(self.scope, f"Exact GA inner product algebra mismatch: {tl.sig.display()} vs {tr.sig.display()}")
                else:
                    res_et = GA.ega_inner(tl.sig, tl.terms, tr.terms)
                    if not res_et:
                        e.narrow(res_c, T.make_number_singleton(0), self.scope, "ega-dot0")
                    elif len(res_et) == 1 and res_et[0][0] == 0:
                        e.narrow(res_c, _cfrac_to_wtype(res_et[0][1]), self.scope, "ega-dot-s")
                    else:
                        e.narrow(res_c, T.ExactMultivectorValueType(tl.sig, res_et), self.scope, "ega-dot-mv")
                self.done = True
                return
            if isinstance(tl, T.MultivectorValueType) and isinstance(tr, T.MultivectorValueType):
                if tl.sig != tr.sig:
                    e.fail_scope(self.scope, f"GA inner product algebra mismatch: {tl.sig.display()} vs {tr.sig.display()}")
                else:
                    res_terms = GA.ga_inner(tl.sig, tl.terms, tr.terms)
                    if not res_terms:
                        e.narrow(res_c, T.make_float64_singleton(0.0), self.scope, "ga-dot0")
                    elif len(res_terms) == 1 and res_terms[0][0] == 0:
                        e.narrow(res_c, T.make_float64_singleton(res_terms[0][1]), self.scope, "ga-dot-s")
                    else:
                        e.narrow(res_c, T.MultivectorValueType(tl.sig, res_terms), self.scope, "ga-dot-mv")
                self.done = True
    eng.spawn(_DotProp(eng.next_prop_id(), scope, "dot(·)"), [lc, rc, res_c])


def _wire_norm(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _NormProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or t is T.ANY:
                return
            if isinstance(t, T.TensorValueType):
                e.narrow(res_c, T.make_float64_singleton(math.sqrt(math.fsum(x * x for x in t.data))), self.scope, "norm")
                self.done = True
                return
            if isinstance(t, T.MultivectorValueType):
                e.narrow(res_c, T.make_float64_singleton(GA.ga_norm(t.sig, t.terms)), self.scope, "ga-norm")
                self.done = True
                return
            if isinstance(t, T.QuantityValueType):
                if isinstance(t.val, T.TensorValueType):
                    e.narrow(res_c, _wrap_qty(t.dim, math.sqrt(math.fsum(x * x for x in t.val.data))), self.scope, "qty-norm-t")
                elif isinstance(t.val, T.MultivectorValueType):
                    e.narrow(res_c, _wrap_qty(t.dim, GA.ga_norm(t.val.sig, t.val.terms)), self.scope, "qty-norm-ga")
                else:
                    e.narrow(res_c, _wrap_qty(t.dim, abs(float(t.val))), self.scope, "qty-norm-s")
                self.done = True
    eng.spawn(_NormProp(eng.next_prop_id(), scope, "norm"), [arg_c, res_c])


def _wire_tensor_outer(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """Repeating tensor product `A ⊗ B ⊗ C`."""
    class _OuterProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            at = e.read(arg_c, self.scope)
            if at is T.ANY:
                return
            items = at.members if isinstance(at, T.TupleType) else (at,)
            if any(m is T.ANY for m in items):
                return
            deref = tuple(_deref_val(e, self.scope, m) for m in items)
            if self.scope.is_failed():
                self.done = True
                return
            if not all(isinstance(m, T.TensorValueType) for m in deref):
                e.fail_scope(self.scope, "Tensor product '⊗' requires Tensor/Vec/Matrix operands")
                self.done = True
                return
            acc = deref[0]
            assert isinstance(acc, T.TensorValueType)
            for rhs in deref[1:]:
                assert isinstance(rhs, T.TensorValueType)
                acc = T.TensorValueType(
                    acc.shape + rhs.shape,
                    acc.variance + rhs.variance,
                    tuple(x * y for x in acc.data for y in rhs.data),
                )
            e.narrow(res_c, acc, self.scope, "tensor⊗")
            self.done = True
    eng.spawn(_OuterProp(eng.next_prop_id(), scope, "TensorOuter(⊗)"), [arg_c, res_c])


def _wire_contract(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _ContractProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            at = e.read(arg_c, self.scope)
            if not (isinstance(at, T.TupleType) and len(at.members) == 3):
                return
            t = _deref_val(e, self.scope, at.members[0])
            ax1 = _extract_int_val(at.members[1])
            ax2 = _extract_int_val(at.members[2])
            if isinstance(t, T.TensorValueType) and ax1 is not None and ax2 is not None:
                res, err = _tensor_contract(t, ax1, ax2)
                if err is not None:
                    e.fail_scope(self.scope, err)
                else:
                    assert res is not None
                    e.narrow(res_c, res, self.scope, "contract")
                self.done = True
    eng.spawn(_ContractProp(eng.next_prop_id(), scope, "contract"), [arg_c, res_c])


def _make_raise_lower_wire(want_var: str):
    def _wire(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        class _RLProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                at = e.read(arg_c, self.scope)
                if not (isinstance(at, T.TupleType) and len(at.members) == 3):
                    return
                g = _deref_val(e, self.scope, at.members[0])
                t = _deref_val(e, self.scope, at.members[1])
                ax = _extract_int_val(at.members[2])
                if isinstance(g, T.TensorValueType) and isinstance(t, T.TensorValueType) and ax is not None:
                    res, err = _tensor_raise_or_lower(g, t, ax, want_var)
                    if err is not None:
                        e.fail_scope(self.scope, err)
                    else:
                        assert res is not None
                        e.narrow(res_c, res, self.scope, f"metric-{want_var}")
                    self.done = True
        eng.spawn(_RLProp(eng.next_prop_id(), scope, f"metric-{want_var}"), [arg_c, res_c])
    return _wire


def _wire_einsum(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _EinsumProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            at = e.read(arg_c, self.scope)
            if not (isinstance(at, T.TupleType) and len(at.members) >= 2):
                return
            spec_w = _coerce_string(at.members[0])
            if not (isinstance(spec_w, T.SingletonType) and spec_w.base is T.STRING):
                return
            # Accept either `einsum("ij,jk->ik", A, B)` or `einsum("ij,jk->ik", [A, B])`
            if len(at.members) == 2 and isinstance(at.members[1], T.SingletonType) and isinstance(at.members[1].base, T.ListType):
                raw_ts = at.members[1].value
            else:
                raw_ts = at.members[1:]
            if any(m is T.ANY for m in raw_ts):
                return
            ts = [_deref_val(e, self.scope, m) for m in raw_ts if isinstance(m, T.WType)]
            if len(ts) != len(raw_ts) or not all(isinstance(t, T.TensorValueType) for t in ts):
                return
            res, err = _tensor_einsum(spec_w.value, ts)  # type: ignore[arg-type]
            if err is not None:
                e.fail_scope(self.scope, err)
            else:
                assert res is not None
                e.narrow(res_c, res, self.scope, "einsum")
            self.done = True
    eng.spawn(_EinsumProp(eng.next_prop_id(), scope, "einsum"), [arg_c, res_c])


def _make_symmetry_wire(antisym: bool):
    def _wire(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        class _SymProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
                if self.scope.is_failed() or t is T.ANY:
                    return
                if isinstance(t, T.TensorValueType):
                    if t.rank < 2 or len(set(t.shape)) != 1:
                        e.narrow(res_c, T.SingletonType(T.BOOL, False), self.scope, "sym-false")
                        self.done = True
                        return
                    sign = -1.0 if antisym else 1.0
                    ok = True
                    for idxs in _iter_shape_indices(t.shape):
                        v1 = t.get_entry(idxs)
                        for ax in range(t.rank - 1):
                            swapped = list(idxs)
                            swapped[ax], swapped[ax + 1] = swapped[ax + 1], swapped[ax]
                            v2 = t.get_entry(tuple(swapped))
                            if abs(v1 - sign * v2) > 1e-12:
                                ok = False
                                break
                        if not ok:
                            break
                    e.narrow(res_c, T.SingletonType(T.BOOL, ok), self.scope, "sym-check")
                    self.done = True
        eng.spawn(_SymProp(eng.next_prop_id(), scope, "isAntisym" if antisym else "isSym"), [arg_c, res_c])
    return _wire


# ---------------------------------------------------------------------------
# Geometric Algebra (Real Clifford Algebra Cl(p, q, r)) & Matrix/Tensor Bridge
# ---------------------------------------------------------------------------

def _wire_cl_ctor(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`Cl(p, q, r)` (or `Cl(p, q)` with `r = 0`) -> `TypeValueType(CliffordAlgType(...))`."""
    class _ClProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            at = e.read(arg_c, self.scope)
            if not isinstance(at, T.TupleType) or len(at.members) not in (2, 3):
                return
            vals = [_extract_int_val(m) for m in at.members]
            if any(v is None for v in vals):
                return
            p, q = vals[0], vals[1]
            r = vals[2] if len(vals) == 3 else 0
            assert p is not None and q is not None and r is not None
            if p < 0 or q < 0 or r < 0 or (p + q + r) > 26:
                e.fail_scope(self.scope, f"Invalid Clifford signature Cl({p}, {q}, {r})")
                self.done = True
                return
            e.narrow(res_c, T.TypeValueType(T.CliffordAlgType(GA.CliffordSig(p, q, r))), self.scope, "Cl")
            self.done = True
    eng.spawn(_ClProp(eng.next_prop_id(), scope, "Cl(p,q,r)"), [arg_c, res_c])


def _wire_clc_ctor(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`ClC(p, q, r)` (or `ClC(p, q)`) -> exact complexified Clifford algebra `C ⊗ Cl(p, q, r)` over Q[i]."""
    class _ClCProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            at = e.read(arg_c, self.scope)
            if not isinstance(at, T.TupleType) or len(at.members) not in (2, 3):
                return
            vals = [_extract_int_val(m) for m in at.members]
            if any(v is None for v in vals):
                return
            p, q = vals[0], vals[1]
            r = vals[2] if len(vals) == 3 else 0
            assert p is not None and q is not None and r is not None
            if p < 0 or q < 0 or r < 0 or (p + q + r) > 26:
                e.fail_scope(self.scope, f"Invalid exact Clifford signature ClC({p}, {q}, {r})")
                self.done = True
                return
            e.narrow(res_c, T.TypeValueType(T.CliffordAlgType(GA.CliffordSig(p, q, r), exact=True)), self.scope, "ClC")
            self.done = True
    eng.spawn(_ClCProp(eng.next_prop_id(), scope, "ClC(p,q,r)"), [arg_c, res_c])


def _make_ga_chain_wire(name: str, bin_fn: Any):
    """Repeating associative GA product (`∧` wedge, `∨` regressive/vee)."""
    def _wire(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        class _GAChainProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                at = e.read(arg_c, self.scope)
                if at is T.ANY:
                    return
                items = at.members if isinstance(at, T.TupleType) else (at,)
                if any(m is T.ANY for m in items):
                    return
                deref = tuple(_deref_val(e, self.scope, m) for m in items)
                if self.scope.is_failed():
                    self.done = True
                    return
                # Unwrap dimensional quantities (`(r * m) ∧ (F * N)` -> torque bivector in `N·m`!)
                acc_dim = T.DIM_ZERO
                unwrapped: List[T.WType] = []
                for m in deref:
                    if isinstance(m, T.QuantityValueType):
                        acc_dim = _dim_add(acc_dim, m.dim)
                        unwrapped.append(T.make_float64_singleton(m.val) if isinstance(m.val, float) else m.val)
                    else:
                        unwrapped.append(m)
                # Exact complexified multivector branch (`∧`)
                if name == "∧" and any(isinstance(m, T.ExactMultivectorValueType) for m in unwrapped):
                    emvs = [m for m in unwrapped if isinstance(m, T.ExactMultivectorValueType)]
                    sig = emvs[0].sig
                    if any(m.sig != sig for m in emvs[1:]):
                        e.fail_scope(self.scope, f"Exact GA operator '{name}' algebra mismatch")
                        self.done = True
                        return
                    lifted_e: List[GA.ExactTerms] = []
                    for m in unwrapped:
                        if isinstance(m, T.ExactMultivectorValueType):
                            lifted_e.append(m.terms)
                        else:
                            cf = _extract_cfrac(m)
                            if cf is None:
                                e.fail_scope(self.scope, f"invalid operand for '{name}': {m.display()}")
                                self.done = True
                                return
                            lifted_e.append(() if cf.is_zero() else ((0, cf),))
                    acc_e = lifted_e[0]
                    for rhs_e in lifted_e[1:]:
                        acc_e = GA.ega_wedge(sig, acc_e, rhs_e)
                    e.narrow(res_c, T.ExactMultivectorValueType(sig, acc_e), self.scope, f"ega-{name}")
                    self.done = True
                    return
                mvs = [m for m in unwrapped if isinstance(m, T.MultivectorValueType)]
                if not mvs:
                    e.fail_scope(self.scope, f"GA operator '{name}' requires Multivector operands")
                    self.done = True
                    return
                sig = mvs[0].sig
                if any(m.sig != sig for m in mvs[1:]):
                    e.fail_scope(self.scope, f"GA operator '{name}' algebra mismatch")
                    self.done = True
                    return
                lifted: List[Tuple[Tuple[int, float], ...]] = []
                for m in unwrapped:
                    if isinstance(m, T.MultivectorValueType):
                        lifted.append(m.terms)
                    else:
                        fv = _extract_sciw_f64(m)
                        if fv is None:
                            e.fail_scope(self.scope, f"invalid operand for '{name}': {m.display()}")
                            self.done = True
                            return
                        lifted.append(GA._clean_terms({0: _f64_to_pyfloat(fv)}))
                acc = lifted[0]
                for rhs in lifted[1:]:
                    acc = bin_fn(sig, acc, rhs)
                e.narrow(res_c, _wrap_qty(acc_dim, T.MultivectorValueType(sig, acc)), self.scope, f"ga-{name}")
                self.done = True
        eng.spawn(_GAChainProp(eng.next_prop_id(), scope, f"GA({name})"), [arg_c, res_c])
    return _wire


def _make_ga_binary_wire(name: str, bin_fn: Any):
    def _wire(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        lc, rc = _split_pair(eng, scope, arg_c, f"{name}L", f"{name}R")

        class _GABinProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                tl = _deref_val(e, self.scope, e.read(lc, self.scope))
                tr = _deref_val(e, self.scope, e.read(rc, self.scope))
                if self.scope.is_failed() or tl is T.ANY or tr is T.ANY:
                    return
                # PGA3 Motor acting directly on an affine 3D Point (`M >>> P` -> `Point`)!
                if name == ">>>" and isinstance(tl, T.MultivectorValueType) and isinstance(tr, T.PointValueType):
                    sig = tl.sig
                    if sig.p == 3 and sig.q == 0 and sig.r == 1 and tr.dim == 3:
                        p_mv = GA._clean_terms({14: 1.0, 13: -tr.coords[0], 11: tr.coords[1], 7: -tr.coords[2]})
                        moved = GA.ga_sandwich(sig, tl.terms, p_mv)
                        if moved is None:
                            e.fail_scope(self.scope, "PGA3 motor is not invertible")
                        else:
                            dm = dict(moved)
                            w = dm.get(14, 0.0)
                            if abs(w) < 1e-13:
                                e.fail_scope(self.scope, "PGA3 sandwich on Point yielded ideal (weight-0) point")
                            else:
                                e.narrow(
                                    res_c,
                                    T.PointValueType((-dm.get(13, 0.0) / w, dm.get(11, 0.0) / w, -dm.get(7, 0.0) / w)),
                                    self.scope,
                                    "pga3-motor-point",
                                )
                        self.done = True
                        return
                    e.fail_scope(self.scope, f"Motor '>>>' on Point({tr.dim}) requires PGA3 motor")
                    self.done = True
                    return
                # Rotor/Motor acting on a dimensional Multivector quantity (`R >>> (v * m/s)` preserves dimension!)
                if name == ">>>" and isinstance(tl, T.MultivectorValueType) and isinstance(tr, T.QuantityValueType) and isinstance(tr.val, T.MultivectorValueType):
                    if tl.sig != tr.val.sig:
                        e.fail_scope(self.scope, f"GA '>>>' algebra mismatch: {tl.sig.display()} vs {tr.val.sig.display()}")
                    else:
                        out_q = bin_fn(tl.sig, tl.terms, tr.val.terms)
                        if out_q is None:
                            e.fail_scope(self.scope, "GA '>>>' failed (non-invertible versor)")
                        else:
                            e.narrow(res_c, _wrap_qty(tr.dim, T.MultivectorValueType(tl.sig, out_q)), self.scope, "ga->>>-qty")
                    self.done = True
                    return
                if isinstance(tl, T.ExactMultivectorValueType) and isinstance(tr, T.ExactMultivectorValueType):
                    if tl.sig != tr.sig:
                        e.fail_scope(self.scope, f"Exact GA '{name}' algebra mismatch: {tl.sig.display()} vs {tr.sig.display()}")
                    else:
                        if name == "⌋":
                            out_e: Optional[GA.ExactTerms] = GA.ega_lcontract(tl.sig, tl.terms, tr.terms)
                        elif name == "⌊":
                            out_e = GA.ega_rcontract(tl.sig, tl.terms, tr.terms)
                        elif name == ">>>":
                            inv_v = GA.ega_inv(tl.sig, tl.terms)
                            out_e = None if inv_v is None else GA.ega_gp(tl.sig, GA.ega_gp(tl.sig, tl.terms, tr.terms), inv_v)
                        else:
                            out_e = None
                        if out_e is None:
                            e.fail_scope(self.scope, f"Exact GA '{name}' failed (non-invertible versor)")
                        else:
                            e.narrow(res_c, T.ExactMultivectorValueType(tl.sig, out_e), self.scope, f"ega-{name}")
                    self.done = True
                    return
                if isinstance(tl, T.MultivectorValueType) and isinstance(tr, T.MultivectorValueType):
                    if tl.sig != tr.sig:
                        e.fail_scope(self.scope, f"GA '{name}' algebra mismatch: {tl.sig.display()} vs {tr.sig.display()}")
                    else:
                        out = bin_fn(tl.sig, tl.terms, tr.terms)
                        if out is None:
                            e.fail_scope(self.scope, f"GA '{name}' failed (non-invertible versor)")
                        else:
                            e.narrow(res_c, T.MultivectorValueType(tl.sig, out), self.scope, f"ga-{name}")
                    self.done = True
        eng.spawn(_GABinProp(eng.next_prop_id(), scope, f"GA({name})"), [lc, rc, res_c])
    return _wire


def _make_ga_unary_wire(name: str, fn: Any, takes_sig: bool = False):
    def _wire(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        class _GAUnProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
                if self.scope.is_failed() or t is T.ANY:
                    return
                if isinstance(t, T.ExactMultivectorValueType):
                    if name == "reverse":
                        e.narrow(res_c, T.ExactMultivectorValueType(t.sig, GA.ega_reverse(t.terms)), self.scope, "ega-reverse")
                    elif name == "involute":
                        e.narrow(res_c, T.ExactMultivectorValueType(t.sig, GA.ega_involute(t.terms)), self.scope, "ega-involute")
                    elif name == "cliffordConj":
                        e.narrow(res_c, T.ExactMultivectorValueType(t.sig, GA.ega_reverse(GA.ega_involute(t.terms))), self.scope, "ega-cconj")
                    elif name == "scalar":
                        e.narrow(res_c, _cfrac_to_wtype(GA.ega_scalar(t.terms)), self.scope, "ega-scalar")
                    else:
                        e.fail_scope(self.scope, f"GA unary '{name}' not supported on exact multivector {t.sig.display()}")
                    self.done = True
                    return
                if isinstance(t, T.MultivectorValueType):
                    res = fn(t.sig, t.terms) if takes_sig else fn(t.terms)
                    if isinstance(res, (int, float)):
                        e.narrow(res_c, T.make_float64_singleton(float(res)), self.scope, f"ga-{name}")
                    else:
                        e.narrow(res_c, T.MultivectorValueType(t.sig, res), self.scope, f"ga-{name}")
                    self.done = True
        eng.spawn(_GAUnProp(eng.next_prop_id(), scope, f"GA({name})"), [arg_c, res_c])
    return _wire


def _wire_ga_grade(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    mc, kc = _split_pair(eng, scope, arg_c, "grM", "grK")

    class _GradeProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tm = _deref_val(e, self.scope, e.read(mc, self.scope))
            tk = _deref_val(e, self.scope, e.read(kc, self.scope))
            if self.scope.is_failed() or tm is T.ANY or tk is T.ANY:
                return
            k = _extract_int_val(tk)
            if isinstance(tm, T.ExactMultivectorValueType) and k is not None:
                e.narrow(res_c, T.ExactMultivectorValueType(tm.sig, GA.ega_grade(tm.terms, k)), self.scope, "ega-grade")
                self.done = True
                return
            if isinstance(tm, T.MultivectorValueType) and k is not None:
                e.narrow(res_c, T.MultivectorValueType(tm.sig, GA.ga_grade(tm.terms, k)), self.scope, "ga-grade")
                self.done = True
    eng.spawn(_GradeProp(eng.next_prop_id(), scope, "grade"), [mc, kc, res_c])


def _wire_ga_is_even(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _EvenProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or t is T.ANY:
                return
            if isinstance(t, T.ExactMultivectorValueType):
                ok = all((m.bit_count() & 1) == 0 for m, _ in t.terms)
                e.narrow(res_c, T.SingletonType(T.BOOL, ok), self.scope, "ega-isEven")
                self.done = True
                return
            if isinstance(t, T.MultivectorValueType):
                ok = all((m.bit_count() & 1) == 0 for m, _ in t.terms)
                e.narrow(res_c, T.SingletonType(T.BOOL, ok), self.scope, "ga-isEven")
                self.done = True
    eng.spawn(_EvenProp(eng.next_prop_id(), scope, "isEven"), [arg_c, res_c])


def _wire_ga_is_rotor(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _RotorProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or t is T.ANY:
                return
            if isinstance(t, T.MultivectorValueType):
                even_ok = all((m.bit_count() & 1) == 0 for m, _ in t.terms)
                prod = GA.ga_gp(t.sig, t.terms, GA.ga_reverse(t.terms))
                unit_ok = len(prod) == 1 and prod[0][0] == 0 and abs(prod[0][1] - 1.0) < 1e-10
                e.narrow(res_c, T.SingletonType(T.BOOL, even_ok and unit_ok), self.scope, "ga-isRotor")
                self.done = True
    eng.spawn(_RotorProp(eng.next_prop_id(), scope, "isRotor"), [arg_c, res_c])


# --- Matrix & Tensor <-> GA Bridge ---

def _extract_alg_sig(w: T.WType) -> Optional[GA.CliffordSig]:
    if isinstance(w, T.CliffordAlgType):
        return w.sig
    if isinstance(w, T.TypeValueType) and isinstance(w.target, T.CliffordAlgType):
        return w.target.sig
    return None


def _wire_ga_to_vec(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`toVec(mv)` -> extracts grade-1 vector components as `Vec(n)`."""
    class _ToVecProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or t is T.ANY:
                return
            if isinstance(t, T.MultivectorValueType):
                d = dict(t.terms)
                n = t.sig.dim
                coords = tuple(d.get(1 << i, 0.0) for i in range(n))
                e.narrow(res_c, T.TensorValueType((n,), ("up",), coords), self.scope, "ga-toVec")
                self.done = True
    eng.spawn(_ToVecProp(eng.next_prop_id(), scope, "toVec"), [arg_c, res_c])


def _wire_ga_from_vec(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`fromVec(alg, v)` -> lifts rank-1 `Vec(n)` into grade-1 `Multivector` of `alg`."""
    ac, vc = _split_pair(eng, scope, arg_c, "fvAlg", "fvVec")

    class _FromVecProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            ta = _deref_val(e, self.scope, e.read(ac, self.scope))
            tv = _deref_val(e, self.scope, e.read(vc, self.scope))
            if self.scope.is_failed() or ta is T.ANY or tv is T.ANY:
                return
            sig = _extract_alg_sig(ta)
            if sig is not None and isinstance(tv, T.TensorValueType):
                if tv.rank != 1 or tv.shape[0] != sig.dim:
                    e.fail_scope(self.scope, f"fromVec expected Vec({sig.dim}) for {sig.display()}, got shape {tv.shape}")
                else:
                    terms = GA._clean_terms({(1 << i): tv.data[i] for i in range(sig.dim)})
                    e.narrow(res_c, T.MultivectorValueType(sig, terms), self.scope, "ga-fromVec")
                self.done = True
    eng.spawn(_FromVecProp(eng.next_prop_id(), scope, "fromVec"), [ac, vc, res_c])


def _wire_outermorphism(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`outermorphism(A, M)` -> lifts square Matrix `A` across all grades of Multivector `M`."""
    mc, vc = _split_pair(eng, scope, arg_c, "omMat", "omMv")

    class _OMProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tm = _deref_val(e, self.scope, e.read(mc, self.scope))
            tv = _deref_val(e, self.scope, e.read(vc, self.scope))
            if self.scope.is_failed() or tm is T.ANY or tv is T.ANY:
                return
            if isinstance(tm, T.TensorValueType) and isinstance(tv, T.MultivectorValueType):
                if tm.rank != 2:
                    e.fail_scope(self.scope, f"outermorphism requires a rank-2 Matrix, got rank {tm.rank}")
                    self.done = True
                    return
                res = GA.ga_outermorphism(tv.sig, tm.shape[0], tm.shape[1], tm.data, tv.terms)
                if res is None:
                    e.fail_scope(self.scope, f"outermorphism dimension mismatch: Matrix {tm.shape} vs {tv.sig.display()} (dim {tv.sig.dim})")
                else:
                    e.narrow(res_c, T.MultivectorValueType(tv.sig, res), self.scope, "outermorphism")
                self.done = True
    eng.spawn(_OMProp(eng.next_prop_id(), scope, "outermorphism"), [mc, vc, res_c])


def _wire_ga_to_matrix(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`toMatrix(R)`:
    - Non-degenerate `Cl(p, q, 0)`: extracts the `n x n` matrix of `v |-> R >>> v`.
    - `PGA3 = Cl(3, 0, 1)`: extracts the `4 x 4` SE(3) homogeneous rigid-body matrix of motor `M`!
    """
    class _ToMatProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or t is T.ANY:
                return
            if isinstance(t, T.MultivectorValueType):
                sig = t.sig
                # PGA3 motor -> 4x4 SE(3) homogeneous rigid-body matrix
                if sig.p == 3 and sig.q == 0 and sig.r == 1:
                    # Basis ideal directions: e032 (-13), e013 (+11), e021 (-7); origin: e123 (+14)
                    basis_dirs = [((13, -1.0),), ((11, 1.0),), ((7, -1.0),)]
                    origin = ((14, 1.0),)
                    cols: List[Tuple[float, float, float, float]] = []
                    for bd in basis_dirs:
                        img = GA.ga_sandwich(sig, t.terms, bd)
                        if img is None:
                            e.fail_scope(self.scope, "toMatrix requires an invertible motor/versor")
                            self.done = True
                            return
                        dm = dict(img)
                        cols.append((-dm.get(13, 0.0), dm.get(11, 0.0), -dm.get(7, 0.0), 0.0))
                    o_img = GA.ga_sandwich(sig, t.terms, origin)
                    if o_img is None:
                        e.fail_scope(self.scope, "toMatrix requires an invertible motor/versor")
                        self.done = True
                        return
                    do = dict(o_img)
                    w = do.get(14, 1.0)
                    cols.append((-do.get(13, 0.0) / w, do.get(11, 0.0) / w, -do.get(7, 0.0) / w, 1.0))
                    flat = tuple(cols[c][r] for r in range(4) for c in range(4))
                    e.narrow(res_c, T.TensorValueType((4, 4), ("up", "down"), flat), self.scope, "pga3-toMatrix")
                    self.done = True
                    return
                n = sig.dim
                cols_n: List[List[float]] = []
                for j in range(n):
                    img = GA.ga_sandwich(sig, t.terms, ((1 << j, 1.0),))
                    if img is None:
                        e.fail_scope(self.scope, "toMatrix requires an invertible rotor/versor")
                        self.done = True
                        return
                    dm = dict(img)
                    cols_n.append([dm.get(1 << i, 0.0) for i in range(n)])
                flat_n = tuple(cols_n[c][r] for r in range(n) for c in range(n))
                e.narrow(res_c, T.TensorValueType((n, n), ("up", "down"), flat_n), self.scope, "ga-toMatrix")
                self.done = True
    eng.spawn(_ToMatProp(eng.next_prop_id(), scope, "toMatrix"), [arg_c, res_c])


def _wire_ga_from_matrix(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`fromMatrix(Q)` -> converts a `3x3` orthogonal `SO(3)` rotation matrix to a unit `VGA3` `Rotor`."""
    class _FromMatProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or t is T.ANY:
                return
            if isinstance(t, T.TensorValueType):
                if t.shape != (3, 3):
                    e.fail_scope(self.scope, f"fromMatrix expects a 3x3 SO(3) Matrix, got shape {t.shape}")
                    self.done = True
                    return
                # Verify orthogonality Q^T Q = I and det(Q) = +1
                qt_data = tuple(t.data[i * 3 + j] for j in range(3) for i in range(3))
                qt = T.TensorValueType((3, 3), ("up", "down"), qt_data)
                prod, _ = _tensor_mul_pair(qt, t)
                det_q, _ = _mat_det(t)
                assert isinstance(prod, T.TensorValueType) and det_q is not None
                eye3 = _mat_eye(3)
                orth_err = math.sqrt(math.fsum((a - b) ** 2 for a, b in zip(prod.data, eye3.data)))
                if orth_err > 1e-6 or abs(det_q - 1.0) > 1e-6:
                    e.fail_scope(self.scope, f"fromMatrix requires Q ∈ SO(3) (orth_err={orth_err:.2e}, det={det_q:.6f})")
                    self.done = True
                    return
                rot = GA.ga_rotor_from_so3(t.data)
                if rot is None:
                    e.fail_scope(self.scope, "fromMatrix failed to extract rotor")
                else:
                    e.narrow(res_c, T.MultivectorValueType(GA.VGA3, rot), self.scope, "ga-fromMatrix")
                self.done = True
    eng.spawn(_FromMatProp(eng.next_prop_id(), scope, "fromMatrix"), [arg_c, res_c])


def _wire_ga_to_left_matrix(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`toLeftMatrix(M)` -> exact `2^n x 2^n` left-multiplication matrix representation `L_M`."""
    class _ToLMatProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or t is T.ANY:
                return
            if isinstance(t, T.MultivectorValueType):
                N = t.sig.num_blades
                lm = GA.ga_left_matrix(t.sig, t.terms)
                flat = tuple(lm[i][j] for i in range(N) for j in range(N))
                e.narrow(res_c, T.TensorValueType((N, N), ("up", "down"), flat), self.scope, "toLeftMatrix")
                self.done = True
    eng.spawn(_ToLMatProp(eng.next_prop_id(), scope, "toLeftMatrix"), [arg_c, res_c])


def _wire_mv_to_tensor(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`multivectorToTensor(M, k)` -> lifts grade-`k` part of `M` into an antisymmetric rank-`k` `AltTensor`
    scaled by `1/k!` so `tensorToMultivector(multivectorToTensor(M, k), alg) == grade(M, k)`!
    """
    mc, kc = _split_pair(eng, scope, arg_c, "m2tM", "m2tK")

    class _M2TProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tm = _deref_val(e, self.scope, e.read(mc, self.scope))
            tk = _deref_val(e, self.scope, e.read(kc, self.scope))
            if self.scope.is_failed() or tm is T.ANY or tk is T.ANY:
                return
            k = _extract_int_val(tk)
            if isinstance(tm, T.MultivectorValueType) and k is not None:
                n = tm.sig.dim
                if k < 0 or k > n:
                    e.fail_scope(self.scope, f"grade {k} out of range for {tm.sig.display()}")
                    self.done = True
                    return
                if k == 0:
                    e.narrow(res_c, T.make_float64_singleton(GA.ga_scalar(tm.terms)), self.scope, "mv2ten0")
                    self.done = True
                    return
                grade_k = dict(GA.ga_grade(tm.terms, k))
                inv_fact = 1.0 / math.factorial(k)
                shape = (n,) * k
                var = ("up",) * k
                out_data: List[float] = []
                for idxs in _iter_shape_indices(shape):
                    if len(set(idxs)) < k:
                        out_data.append(0.0)
                        continue
                    mask = 0
                    for ix in idxs:
                        mask |= 1 << ix
                    coeff = grade_k.get(mask, 0.0)
                    if coeff == 0.0:
                        out_data.append(0.0)
                        continue
                    # Compute permutation parity of `idxs` relative to sorted ascending order
                    invs = 0
                    for a_i in range(k):
                        for b_i in range(a_i + 1, k):
                            if idxs[a_i] > idxs[b_i]:
                                invs += 1
                    sgn = -1.0 if (invs & 1) else 1.0
                    out_data.append(sgn * coeff * inv_fact)
                e.narrow(res_c, T.TensorValueType(shape, var, tuple(out_data)), self.scope, "mv2ten")
                self.done = True
    eng.spawn(_M2TProp(eng.next_prop_id(), scope, "multivectorToTensor"), [mc, kc, res_c])


def _wire_tensor_to_mv(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`tensorToMultivector(T, alg)` -> canonical Clifford quotient projection `T(V) -> Cl(V, g)`:
    maps `Σ T_{i1..ik} e_{i1} * ... * e_{ik}` (exact inverse of `multivectorToTensor` on AltTensors!).
    """
    tc, ac = _split_pair(eng, scope, arg_c, "t2mT", "t2mAlg")

    class _T2MProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tt = _deref_val(e, self.scope, e.read(tc, self.scope))
            ta = _deref_val(e, self.scope, e.read(ac, self.scope))
            if self.scope.is_failed() or tt is T.ANY or ta is T.ANY:
                return
            sig = _extract_alg_sig(ta)
            if isinstance(tt, T.TensorValueType) and sig is not None:
                if any(d != sig.dim for d in tt.shape):
                    e.fail_scope(self.scope, f"tensorToMultivector shape {tt.shape} does not match {sig.display()} dim {sig.dim}")
                    self.done = True
                    return
                buckets: Dict[int, List[float]] = {}
                for idxs in _iter_shape_indices(tt.shape):
                    val = tt.get_entry(idxs)
                    if abs(val) <= 1e-15:
                        continue
                    cur: Tuple[Tuple[int, float], ...] = ((0, val),)
                    for ix in idxs:
                        cur = GA.ga_gp(sig, cur, ((1 << ix, 1.0),))
                    for m, c in cur:
                        buckets.setdefault(m, []).append(c)
                terms = GA._clean_terms({m: math.fsum(vs) for m, vs in buckets.items()})
                e.narrow(res_c, T.MultivectorValueType(sig, terms), self.scope, "ten2mv")
                self.done = True
    eng.spawn(_T2MProp(eng.next_prop_id(), scope, "tensorToMultivector"), [tc, ac, res_c])


# ---------------------------------------------------------------------------
# Exact Complexified Clifford Algebra, Lie Brackets & Witt Spinors (`lie.wh`)
# ---------------------------------------------------------------------------

_WITT_PAIR_STRUCT = T.StructureType(
    name="WittPair",
    lineage=("WittPair",),
    fields=(("plus", T.MULTIVECTOR), ("minus", T.MULTIVECTOR), ("H", T.MULTIVECTOR), ("v0", T.MULTIVECTOR)),
)


def _wire_comm(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """Associative Lie commutator `[A, B] = A*B - B*A` (exact on `ClC`, float on `Cl` and `Matrix`)."""
    lc, rc = _split_pair(eng, scope, arg_c, "commA", "commB")

    class _CommProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            ta = _deref_val(e, self.scope, e.read(lc, self.scope))
            tb = _deref_val(e, self.scope, e.read(rc, self.scope))
            if self.scope.is_failed() or ta is T.ANY or tb is T.ANY:
                return
            if isinstance(ta, T.OscValueType) and isinstance(tb, T.OscValueType):
                if ta.sig != tb.sig:
                    e.fail_scope(self.scope, "comm oscillator signature mismatch")
                else:
                    e.narrow(res_c, T.OscValueType(ta.sig, SYM.osc_comm(ta.sig, ta.terms, tb.terms)), self.scope, "osc-comm")
                self.done = True
                return
            if isinstance(ta, T.VirValueType) and isinstance(tb, T.VirValueType):
                if ta.c_charge != tb.c_charge:
                    e.fail_scope(self.scope, "comm Virasoro central charge mismatch")
                else:
                    e.narrow(res_c, T.VirValueType(ta.c_charge, SYM.vir_comm(ta.c_charge, ta.terms, tb.terms)), self.scope, "vir-comm")
                self.done = True
                return
            if isinstance(ta, T.ExactMultivectorValueType) and isinstance(tb, T.ExactMultivectorValueType):
                if ta.sig != tb.sig:
                    e.fail_scope(self.scope, f"comm algebra mismatch: {ta.sig.display()} vs {tb.sig.display()}")
                else:
                    e.narrow(res_c, T.ExactMultivectorValueType(ta.sig, GA.ega_comm(ta.sig, ta.terms, tb.terms)), self.scope, "ega-comm")
                self.done = True
                return
            if isinstance(ta, T.MultivectorValueType) and isinstance(tb, T.MultivectorValueType):
                if ta.sig != tb.sig:
                    e.fail_scope(self.scope, f"comm algebra mismatch: {ta.sig.display()} vs {tb.sig.display()}")
                else:
                    ab = GA.ga_gp(ta.sig, ta.terms, tb.terms)
                    ba = GA.ga_gp(ta.sig, tb.terms, ta.terms)
                    e.narrow(res_c, T.MultivectorValueType(ta.sig, GA.ga_add_sub(ta.sig, ["-"], [ab, ba])), self.scope, "ga-comm")
                self.done = True
                return
            if isinstance(ta, T.TensorValueType) and isinstance(tb, T.TensorValueType):
                ab, err1 = _tensor_mul_pair(ta, tb)
                ba, err2 = _tensor_mul_pair(tb, ta)
                if err1 or err2 or not isinstance(ab, T.TensorValueType) or not isinstance(ba, T.TensorValueType):
                    e.fail_scope(self.scope, err1 or err2 or "comm requires square compatible matrices")
                else:
                    diff, err3 = _tensor_add_sub_chain(["-"], (ab, ba))
                    if err3 or diff is None:
                        e.fail_scope(self.scope, err3 or "comm failed")
                    else:
                        e.narrow(res_c, diff, self.scope, "mat-comm")
                self.done = True
    eng.spawn(_CommProp(eng.next_prop_id(), scope, "comm"), [lc, rc, res_c])


def _wire_anticomm(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """Associative anticommutator `{A, B} = A*B + B*A` (CAR: `{γ+, γ-} = 1`)."""
    lc, rc = _split_pair(eng, scope, arg_c, "acommA", "acommB")

    class _ACommProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            ta = _deref_val(e, self.scope, e.read(lc, self.scope))
            tb = _deref_val(e, self.scope, e.read(rc, self.scope))
            if self.scope.is_failed() or ta is T.ANY or tb is T.ANY:
                return
            if isinstance(ta, T.ExactMultivectorValueType) and isinstance(tb, T.ExactMultivectorValueType):
                if ta.sig != tb.sig:
                    e.fail_scope(self.scope, f"anticomm algebra mismatch: {ta.sig.display()} vs {tb.sig.display()}")
                else:
                    e.narrow(res_c, T.ExactMultivectorValueType(ta.sig, GA.ega_anticomm(ta.sig, ta.terms, tb.terms)), self.scope, "ega-anticomm")
                self.done = True
                return
            if isinstance(ta, T.MultivectorValueType) and isinstance(tb, T.MultivectorValueType):
                if ta.sig != tb.sig:
                    e.fail_scope(self.scope, f"anticomm algebra mismatch: {ta.sig.display()} vs {tb.sig.display()}")
                else:
                    ab = GA.ga_gp(ta.sig, ta.terms, tb.terms)
                    ba = GA.ga_gp(ta.sig, tb.terms, ta.terms)
                    e.narrow(res_c, T.MultivectorValueType(ta.sig, GA.ga_add_sub(ta.sig, ["+"], [ab, ba])), self.scope, "ga-anticomm")
                self.done = True
    eng.spawn(_ACommProp(eng.next_prop_id(), scope, "anticomm"), [lc, rc, res_c])


def _wire_conj(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """Hermitian / complex-conjugate reverse `M^‡` on exact `ClC` multivectors, complex conjugate on `Q[i]`, reverse on float `Cl`."""
    class _ConjProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or t is T.ANY:
                return
            if isinstance(t, T.ExactMultivectorValueType):
                e.narrow(res_c, T.ExactMultivectorValueType(t.sig, GA.ega_conj(t.sig, t.terms)), self.scope, "ega-conj")
                self.done = True
                return
            if isinstance(t, T.ExactComplexValueType):
                e.narrow(res_c, _cfrac_to_wtype(t.val.conj()), self.scope, "cfrac-conj")
                self.done = True
                return
            if isinstance(t, T.MultivectorValueType):
                e.narrow(res_c, T.MultivectorValueType(t.sig, GA.ga_reverse(t.terms)), self.scope, "ga-conj")
                self.done = True
                return
            fr = _to_exact_frac(t)
            if fr is not None:
                e.narrow(res_c, T.make_number_singleton(fr), self.scope, "num-conj")
                self.done = True
    eng.spawn(_ConjProp(eng.next_prop_id(), scope, "conj"), [arg_c, res_c])


def _wire_is_zero(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """Exact zero predicate `isZero(x)` for exact/float multivectors, complex numbers, tensors, scalars."""
    class _IsZeroProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or t is T.ANY:
                return
            if isinstance(t, T.OscValueType):
                e.narrow(res_c, T.SingletonType(T.BOOL, len(t.terms) == 0), self.scope, "osc-isZero")
                self.done = True
                return
            if isinstance(t, T.VirValueType):
                e.narrow(res_c, T.SingletonType(T.BOOL, len(t.terms) == 0), self.scope, "vir-isZero")
                self.done = True
                return
            if isinstance(t, T.ExactMultivectorValueType):
                e.narrow(res_c, T.SingletonType(T.BOOL, len(t.terms) == 0), self.scope, "ega-isZero")
                self.done = True
                return
            if isinstance(t, T.ExactComplexValueType):
                e.narrow(res_c, T.SingletonType(T.BOOL, t.val.is_zero()), self.scope, "cfrac-isZero")
                self.done = True
                return
            if isinstance(t, T.MultivectorValueType):
                e.narrow(res_c, T.SingletonType(T.BOOL, len(t.terms) == 0), self.scope, "ga-isZero")
                self.done = True
                return
            if isinstance(t, T.TensorValueType):
                e.narrow(res_c, T.SingletonType(T.BOOL, all(abs(x) <= 1e-13 for x in t.data)), self.scope, "ten-isZero")
                self.done = True
                return
            fr = _to_exact_frac(t)
            if fr is not None:
                e.narrow(res_c, T.SingletonType(T.BOOL, fr == 0), self.scope, "num-isZero")
                self.done = True
    eng.spawn(_IsZeroProp(eng.next_prop_id(), scope, "isZero"), [arg_c, res_c])


def _wire_witt_pair(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`wittPair(eA, eB)` -> Witt raising/lowering pair `{plus, minus, H, v0}` in `ClC(p,q,r)`."""
    ac, bc = _split_pair(eng, scope, arg_c, "wittA", "wittB")

    class _WittProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            ta = _deref_val(e, self.scope, e.read(ac, self.scope))
            tb = _deref_val(e, self.scope, e.read(bc, self.scope))
            if self.scope.is_failed() or ta is T.ANY or tb is T.ANY:
                return
            if isinstance(ta, T.ExactMultivectorValueType) and isinstance(tb, T.ExactMultivectorValueType):
                if ta.sig != tb.sig:
                    e.fail_scope(self.scope, f"wittPair algebra mismatch: {ta.sig.display()} vs {tb.sig.display()}")
                    self.done = True
                    return
                res = GA.ega_witt_pair(ta.sig, ta.terms, tb.terms)
                if res is None:
                    e.fail_scope(self.scope, "wittPair requires two orthogonal unit basis vectors (e^2 = ±1)")
                    self.done = True
                    return
                gp, gm, h_op, v0 = res
                sv = T.StructureValueType(
                    struct_type=_WITT_PAIR_STRUCT,
                    values=(
                        ("plus", T.ExactMultivectorValueType(ta.sig, gp)),
                        ("minus", T.ExactMultivectorValueType(ta.sig, gm)),
                        ("H", T.ExactMultivectorValueType(ta.sig, h_op)),
                        ("v0", T.ExactMultivectorValueType(ta.sig, v0)),
                    ),
                )
                e.narrow(res_c, sv, self.scope, "wittPair")
                self.done = True
    eng.spawn(_WittProp(eng.next_prop_id(), scope, "wittPair"), [ac, bc, res_c])


def _wire_eigenval(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`eigenval(Op, state)` -> exact eigenvalue `λ ∈ Q[i]` such that `Op * state == λ * state`, or fails if not an eigenstate."""
    oc, sc = _split_pair(eng, scope, arg_c, "eigOp", "eigState")

    class _EigProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            to = _deref_val(e, self.scope, e.read(oc, self.scope))
            ts = _deref_val(e, self.scope, e.read(sc, self.scope))
            if self.scope.is_failed() or to is T.ANY or ts is T.ANY:
                return
            if isinstance(to, T.ExactMultivectorValueType) and isinstance(ts, T.ExactMultivectorValueType):
                if to.sig != ts.sig:
                    e.fail_scope(self.scope, f"eigenval algebra mismatch: {to.sig.display()} vs {ts.sig.display()}")
                    self.done = True
                    return
                lam = GA.ega_eigenval(to.sig, to.terms, ts.terms)
                if lam is None:
                    e.fail_scope(self.scope, f"{ts.display()} is not an eigenstate of {to.display()}")
                else:
                    e.narrow(res_c, _cfrac_to_wtype(lam), self.scope, "eigenval")
                self.done = True
    eng.spawn(_EigProp(eng.next_prop_id(), scope, "eigenval"), [oc, sc, res_c])


def _wire_spinor_basis(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`spinorBasis([pair0, pair1, ...])` -> generates all `2^m` minimal-left-ideal spinor eigenstates."""
    class _SpinorBasisProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            at = e.read(arg_c, self.scope)
            if at is T.ANY:
                return
            if isinstance(at, T.SingletonType) and isinstance(at.base, T.ListType):
                pairs = at.value
                if not pairs:
                    e.fail_scope(self.scope, "spinorBasis requires at least one WittPair")
                    self.done = True
                    return
                sig: Optional[GA.CliffordSig] = None
                pluses: List[GA.ExactTerms] = []
                v0_acc: Optional[GA.ExactTerms] = None
                for p in pairs:
                    if not isinstance(p, T.StructureValueType):
                        return
                    pmap = dict(p.values)
                    gp_w = pmap.get("plus")
                    v0_w = pmap.get("v0")
                    if not (isinstance(gp_w, T.ExactMultivectorValueType) and isinstance(v0_w, T.ExactMultivectorValueType)):
                        e.fail_scope(self.scope, "spinorBasis expects a list of WittPair structures")
                        self.done = True
                        return
                    if sig is None:
                        sig = gp_w.sig
                        v0_acc = v0_w.terms
                    else:
                        if gp_w.sig != sig or v0_w.sig != sig:
                            e.fail_scope(self.scope, "spinorBasis WittPairs must belong to the same Clifford algebra")
                            self.done = True
                            return
                        assert v0_acc is not None
                        v0_acc = GA.ega_gp(sig, v0_acc, v0_w.terms)
                    pluses.append(gp_w.terms)
                assert sig is not None and v0_acc is not None
                m = len(pluses)
                if m > 12:
                    e.fail_scope(self.scope, f"spinorBasis supports up to 12 Witt pairs (4096 spinors), got {m}")
                    self.done = True
                    return
                states: List[T.ExactMultivectorValueType] = []
                for bits in range(1 << m):
                    st = v0_acc
                    for k in reversed(range(m)):
                        if (bits >> k) & 1:
                            st = GA.ega_gp(sig, pluses[k], st)
                    states.append(T.ExactMultivectorValueType(sig, st))
                e.narrow(res_c, T.SingletonType(T.ListType(T.MULTIVECTOR), tuple(states)), self.scope, "spinorBasis")
                self.done = True
    eng.spawn(_SpinorBasisProp(eng.next_prop_id(), scope, "spinorBasis"), [arg_c, res_c])


def _wire_brauer_weyl_outer(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`brauerWeylOuter(psi, phi)` -> exact Brauer-Weyl outer product `psi * conj(phi)`."""
    pc, qc = _split_pair(eng, scope, arg_c, "bwPsi", "bwPhi")

    class _BWProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tp = _deref_val(e, self.scope, e.read(pc, self.scope))
            tq = _deref_val(e, self.scope, e.read(qc, self.scope))
            if self.scope.is_failed() or tp is T.ANY or tq is T.ANY:
                return
            if isinstance(tp, T.ExactMultivectorValueType) and isinstance(tq, T.ExactMultivectorValueType):
                if tp.sig != tq.sig:
                    e.fail_scope(self.scope, f"brauerWeylOuter algebra mismatch: {tp.sig.display()} vs {tq.sig.display()}")
                else:
                    out = GA.ega_gp(tp.sig, tp.terms, GA.ega_conj(tq.sig, tq.terms))
                    e.narrow(res_c, T.ExactMultivectorValueType(tp.sig, out), self.scope, "brauerWeylOuter")
                self.done = True
    eng.spawn(_BWProp(eng.next_prop_id(), scope, "brauerWeylOuter"), [pc, qc, res_c])


def _wire_list_map(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`map(f, xs)` -> applies procedure `f` to each element of List `xs`."""
    fc, xc = _split_pair(eng, scope, arg_c, "mapF", "mapXs")

    class _MapProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tf = _deref_val(e, self.scope, e.read(fc, self.scope))
            tx = _deref_val(e, self.scope, e.read(xc, self.scope))
            if self.scope.is_failed() or tf is T.ANY or tx is T.ANY:
                return
            if isinstance(tf, T.ProcValueType) and isinstance(tx, T.SingletonType) and isinstance(tx.base, T.ListType):
                outs: List[T.WType] = []
                for idx, el in enumerate(tx.value):
                    if not isinstance(el, T.WType):
                        return
                    sub_sc = e.new_scope(self.scope, name=f"map[{idx}]")
                    in_c = e.new_cell("map_in", el, sub_sc)
                    out_c = e.new_cell("map_out")
                    E.wire_call_known(e, sub_sc, tf, in_c, out_c)
                    e.run_only(sub_sc)
                    if sub_sc.is_failed():
                        e.fail_scope(self.scope, f"map failed at index {idx}: {sub_sc.fail_reason}")
                        self.done = True
                        return
                    outs.append(e.read(out_c, sub_sc))
                elem_t = T.join_all(outs) if outs else T.EMPTY
                e.narrow(res_c, T.SingletonType(T.ListType(elem_t), tuple(outs)), self.scope, "list-map")
                self.done = True
    eng.spawn(_MapProp(eng.next_prop_id(), scope, "map"), [fc, xc, res_c])


def _wire_list_filter(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`filter(pred, xs)` -> keeps elements `x` of List `xs` with `pred(x) == Bool.true`."""
    fc, xc = _split_pair(eng, scope, arg_c, "fltF", "fltXs")

    class _FilterProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tf = _deref_val(e, self.scope, e.read(fc, self.scope))
            tx = _deref_val(e, self.scope, e.read(xc, self.scope))
            if self.scope.is_failed() or tf is T.ANY or tx is T.ANY:
                return
            if isinstance(tf, T.ProcValueType) and isinstance(tx, T.SingletonType) and isinstance(tx.base, T.ListType):
                kept: List[T.WType] = []
                for idx, el in enumerate(tx.value):
                    if not isinstance(el, T.WType):
                        return
                    sub_sc = e.new_scope(self.scope, name=f"filter[{idx}]")
                    in_c = e.new_cell("flt_in", el, sub_sc)
                    out_c = e.new_cell("flt_out")
                    E.wire_call_known(e, sub_sc, tf, in_c, out_c)
                    e.run_only(sub_sc)
                    if sub_sc.is_failed():
                        e.fail_scope(self.scope, f"filter predicate failed at index {idx}: {sub_sc.fail_reason}")
                        self.done = True
                        return
                    ov = e.read(out_c, sub_sc)
                    if isinstance(ov, T.SingletonType) and ov.base is T.BOOL:
                        if ov.value is True:
                            kept.append(el)
                    else:
                        e.fail_scope(self.scope, f"filter predicate must return Bool, got {ov.display()}")
                        self.done = True
                        return
                elem_t = T.join_all(kept) if kept else tx.base.elem
                e.narrow(res_c, T.SingletonType(T.ListType(elem_t), tuple(kept)), self.scope, "list-filter")
                self.done = True
    eng.spawn(_FilterProp(eng.next_prop_id(), scope, "filter"), [fc, xc, res_c])


def _wire_list_sum(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`sum(xs)` -> exact sum over Nat/Int/Rational/Q[i]/ClC or Shewchuk fsum over Float64."""
    class _SumProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tx = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or tx is T.ANY:
                return
            if isinstance(tx, T.SingletonType) and isinstance(tx.base, T.ListType):
                els = [el for el in tx.value if isinstance(el, T.WType)]
                if len(els) != len(tx.value):
                    return
                if not els:
                    e.narrow(res_c, T.make_number_singleton(0, T.NAT), self.scope, "sum-empty")
                    self.done = True
                    return
                if any(isinstance(m, T.ExactMultivectorValueType) for m in els):
                    emvs = [m for m in els if isinstance(m, T.ExactMultivectorValueType)]
                    sig = emvs[0].sig
                    if any(m.sig != sig for m in emvs[1:]):
                        e.fail_scope(self.scope, "sum algebra mismatch on exact multivectors")
                        self.done = True
                        return
                    lifted: List[GA.ExactTerms] = []
                    for m in els:
                        if isinstance(m, T.ExactMultivectorValueType):
                            lifted.append(m.terms)
                        else:
                            cf = _extract_cfrac(m)
                            if cf is None:
                                e.fail_scope(self.scope, f"sum cannot add {m.display()} to exact multivector")
                                self.done = True
                                return
                            lifted.append(() if cf.is_zero() else ((0, cf),))
                    res_t = GA.ega_add_sub(["+"] * (len(lifted) - 1), lifted) if len(lifted) > 1 else lifted[0]
                    e.narrow(res_c, T.ExactMultivectorValueType(sig, res_t), self.scope, "sum-ega")
                    self.done = True
                    return
                if any(isinstance(m, T.ExactComplexValueType) for m in els):
                    cvals = [_extract_cfrac(m) for m in els]
                    if all(c is not None for c in cvals):
                        acc_c = GA.CFRAC_ZERO
                        for c in cvals:
                            assert c is not None
                            acc_c = acc_c + c
                        e.narrow(res_c, _cfrac_to_wtype(acc_c), self.scope, "sum-cfrac")
                        self.done = True
                    return
                if _wants_sciw_float_mode(tuple(els)):
                    fvals = [_extract_sciw_f64(m) for m in els]
                    if all(v is not None for v in fvals):
                        e.narrow(res_c, T.make_float64_singleton(math.fsum(_f64_to_pyfloat(v) for v in fvals)), self.scope, "sum-f64")
                        self.done = True
                    return
                fracs = [_to_exact_frac(m) for m in els]
                if all(f is not None for f in fracs):
                    total = sum((f for f in fracs if f is not None), Fraction(0))
                    e.narrow(res_c, T.make_number_singleton(total), self.scope, "sum-exact")
                    self.done = True
    eng.spawn(_SumProp(eng.next_prop_id(), scope, "sum"), [arg_c, res_c])


def _wire_list_all_true(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`allTrue(xs)` -> `Bool.true` iff every element of List `xs` is `Bool.true`."""
    class _AllTrueProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tx = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or tx is T.ANY:
                return
            if isinstance(tx, T.SingletonType) and isinstance(tx.base, T.ListType):
                for el in tx.value:
                    if not (isinstance(el, T.SingletonType) and el.base is T.BOOL):
                        return
                ok = all(el.value is True for el in tx.value)
                e.narrow(res_c, T.SingletonType(T.BOOL, ok), self.scope, "allTrue")
                self.done = True
    eng.spawn(_AllTrueProp(eng.next_prop_id(), scope, "allTrue"), [arg_c, res_c])


def _wire_range(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`range(n)` -> `[0, 1, ..., n-1]`."""
    class _RangeProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tn = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or tn is T.ANY:
                return
            n = _extract_int_val(tn)
            if n is not None:
                if n < 0:
                    e.fail_scope(self.scope, f"range requires non-negative length, got {n}")
                else:
                    elems = tuple(T.make_number_singleton(i, T.NAT) for i in range(n))
                    e.narrow(res_c, T.SingletonType(T.ListType(T.NAT), elems), self.scope, "range")
                self.done = True
    eng.spawn(_RangeProp(eng.next_prop_id(), scope, "range"), [arg_c, res_c])


def _wire_all_commute(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`allCommute(listA, listB)` -> `Bool.true` iff `[a, b] == 0` for every `a ∈ listA, b ∈ listB`."""
    ac, bc = _split_pair(eng, scope, arg_c, "acA", "acB")

    class _AllCommProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            ta = _deref_val(e, self.scope, e.read(ac, self.scope))
            tb = _deref_val(e, self.scope, e.read(bc, self.scope))
            if self.scope.is_failed() or ta is T.ANY or tb is T.ANY:
                return
            if (
                isinstance(ta, T.SingletonType)
                and isinstance(ta.base, T.ListType)
                and isinstance(tb, T.SingletonType)
                and isinstance(tb.base, T.ListType)
            ):
                ok = True
                for a in ta.value:
                    if not isinstance(a, T.ExactMultivectorValueType):
                        return
                    for b in tb.value:
                        if not isinstance(b, T.ExactMultivectorValueType):
                            return
                        if a.sig != b.sig:
                            e.fail_scope(self.scope, "allCommute algebra mismatch")
                            self.done = True
                            return
                        if GA.ega_comm(a.sig, a.terms, b.terms):
                            ok = False
                            break
                    if not ok:
                        break
                e.narrow(res_c, T.SingletonType(T.BOOL, ok), self.scope, "allCommute")
                self.done = True
    eng.spawn(_AllCommProp(eng.next_prop_id(), scope, "allCommute"), [ac, bc, res_c])


# ---------------------------------------------------------------------------
# Exact Symbolic Bosonic String Oscillators, Virasoro Algebra & Lie Root Lattices
# ---------------------------------------------------------------------------

def _wire_bosonic_string(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`BosonicString(p, q)` -> `TypeValueType(OscAlgType(OscSig(p, q)))`."""
    pc, qc = _split_pair(eng, scope, arg_c, "bsP", "bsQ")

    class _BSProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tp = _deref_val(e, self.scope, e.read(pc, self.scope))
            tq = _deref_val(e, self.scope, e.read(qc, self.scope))
            if self.scope.is_failed() or tp is T.ANY or tq is T.ANY:
                return
            p, q = _extract_int_val(tp), _extract_int_val(tq)
            if p is not None and q is not None:
                if p < 0 or q < 0 or (p + q) == 0:
                    e.fail_scope(self.scope, f"Invalid BosonicString signature ({p}, {q})")
                else:
                    e.narrow(res_c, T.TypeValueType(T.OscAlgType(SYM.OscSig(p, q))), self.scope, "BosonicString")
                self.done = True
    eng.spawn(_BSProp(eng.next_prop_id(), scope, "BosonicString"), [pc, qc, res_c])


def _wire_virasoro(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`Virasoro(c)` -> `TypeValueType(VirAlgType(c))`."""
    class _VirCtorProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tc = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or tc is T.ANY:
                return
            cf = _extract_cfrac(tc)
            if cf is not None:
                e.narrow(res_c, T.TypeValueType(T.VirAlgType(cf)), self.scope, "Virasoro")
                self.done = True
    eng.spawn(_VirCtorProp(eng.next_prop_id(), scope, "Virasoro"), [arg_c, res_c])


def _wire_apply_vac(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`applyVac(op, state)` -> normal-ordered action of `op` on Fock state `state |0>`."""
    oc, sc = _split_pair(eng, scope, arg_c, "avOp", "avSt")

    class _AVProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            to = _deref_val(e, self.scope, e.read(oc, self.scope))
            ts = _deref_val(e, self.scope, e.read(sc, self.scope))
            if self.scope.is_failed() or to is T.ANY or ts is T.ANY:
                return
            if isinstance(to, T.OscValueType) and isinstance(ts, T.OscValueType):
                if to.sig != ts.sig:
                    e.fail_scope(self.scope, "applyVac signature mismatch")
                else:
                    e.narrow(res_c, T.OscValueType(to.sig, SYM.osc_apply_vac(to.sig, to.terms, ts.terms)), self.scope, "applyVac")
                self.done = True
    eng.spawn(_AVProp(eng.next_prop_id(), scope, "applyVac"), [oc, sc, res_c])


def _wire_apply_hw(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`applyHW(op, state, h)` -> exact Virasoro Verma-module action `op * state |h>`."""
    class _AHWProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            at = e.read(arg_c, self.scope)
            if not (isinstance(at, T.TupleType) and len(at.members) == 3):
                return
            to = _deref_val(e, self.scope, at.members[0])
            ts = _deref_val(e, self.scope, at.members[1])
            th = _deref_val(e, self.scope, at.members[2])
            if self.scope.is_failed() or to is T.ANY or ts is T.ANY or th is T.ANY:
                return
            if isinstance(to, T.VirValueType):
                h_cf = _extract_cfrac(th)
                if h_cf is None:
                    return
                if isinstance(ts, T.VirValueType):
                    if ts.c_charge != to.c_charge:
                        e.fail_scope(self.scope, "applyHW central charge mismatch")
                        self.done = True
                        return
                    st_terms = ts.terms
                else:
                    s_cf = _extract_cfrac(ts)
                    if s_cf is None:
                        return
                    st_terms = SYM.vir_scalar(s_cf)
                res_v = SYM.vir_apply_hw(to.c_charge, to.terms, st_terms, h_cf)
                e.narrow(res_c, T.VirValueType(to.c_charge, res_v), self.scope, "applyHW")
                self.done = True
    eng.spawn(_AHWProp(eng.next_prop_id(), scope, "applyHW"), [arg_c, res_c])


def _wire_vev(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`vev(op)` -> exact vacuum expectation value `<0| op |0>`."""
    class _VevProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or t is T.ANY:
                return
            if isinstance(t, T.OscValueType):
                e.narrow(res_c, _cfrac_to_wtype(SYM.osc_vev(t.terms)), self.scope, "osc-vev")
                self.done = True
                return
            if isinstance(t, T.VirValueType):
                v = SYM.vir_apply_hw(t.c_charge, t.terms, SYM.vir_scalar(GA.CFRAC_ONE), GA.CFRAC_ZERO)
                val = GA.CFRAC_ZERO
                for m, c in v:
                    if m == ():
                        val = c
                e.narrow(res_c, _cfrac_to_wtype(val), self.scope, "vir-vev")
                self.done = True
    eng.spawn(_VevProp(eng.next_prop_id(), scope, "vev"), [arg_c, res_c])


def _wire_grade_blades_sub(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`gradeBladesSub(vecsList, k)` -> all `C(n, k)` exact ordered products `v_{i1} * ... * v_{ik}`."""
    vc, kc = _split_pair(eng, scope, arg_c, "gbVecs", "gbK")

    class _GBProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tv = _deref_val(e, self.scope, e.read(vc, self.scope))
            tk = _deref_val(e, self.scope, e.read(kc, self.scope))
            if self.scope.is_failed() or tv is T.ANY or tk is T.ANY:
                return
            k = _extract_int_val(tk)
            if isinstance(tv, T.SingletonType) and isinstance(tv.base, T.ListType) and k is not None:
                vecs: List[T.ExactMultivectorValueType] = []
                for el in tv.value:
                    if not isinstance(el, T.ExactMultivectorValueType):
                        return
                    vecs.append(el)
                if not vecs:
                    e.fail_scope(self.scope, "gradeBladesSub requires a non-empty vector list")
                    self.done = True
                    return
                sig = vecs[0].sig
                if any(v.sig != sig for v in vecs[1:]):
                    e.fail_scope(self.scope, "gradeBladesSub algebra mismatch")
                    self.done = True
                    return
                if k < 0 or k > len(vecs):
                    e.fail_scope(self.scope, f"grade {k} out of range for {len(vecs)} vectors")
                    self.done = True
                    return
                out_blades: List[T.ExactMultivectorValueType] = []
                for comb in itertools.combinations(vecs, k):
                    acc: GA.ExactTerms = ((0, GA.CFRAC_ONE),)
                    for v in comb:
                        acc = GA.ega_gp(sig, acc, v.terms)
                    out_blades.append(T.ExactMultivectorValueType(sig, acc))
                e.narrow(res_c, T.SingletonType(T.ListType(T.MULTIVECTOR), tuple(out_blades)), self.scope, "gradeBladesSub")
                self.done = True
    eng.spawn(_GBProp(eng.next_prop_id(), scope, "gradeBladesSub"), [vc, kc, res_c])


def _wire_list_concat(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`concat(listA, listB)` -> concatenates two Lists."""
    ac, bc = _split_pair(eng, scope, arg_c, "catA", "catB")

    class _CatProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            ta = _deref_val(e, self.scope, e.read(ac, self.scope))
            tb = _deref_val(e, self.scope, e.read(bc, self.scope))
            if self.scope.is_failed() or ta is T.ANY or tb is T.ANY:
                return
            if (
                isinstance(ta, T.SingletonType)
                and isinstance(ta.base, T.ListType)
                and isinstance(tb, T.SingletonType)
                and isinstance(tb.base, T.ListType)
            ):
                comb = ta.value + tb.value
                elem_t = T.join_all(comb) if comb else T.EMPTY
                e.narrow(res_c, T.SingletonType(T.ListType(elem_t), comb), self.scope, "concat")
                self.done = True
    eng.spawn(_CatProp(eng.next_prop_id(), scope, "concat"), [ac, bc, res_c])


def _wire_a_cartan(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`aCartan(n)` -> `n x n` Cartan matrix of Lie algebra `A_n = su(n+1)`."""
    class _ACartanProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tn = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or tn is T.ANY:
                return
            n = _extract_int_val(tn)
            if n is not None:
                if n <= 0:
                    e.fail_scope(self.scope, f"aCartan requires n >= 1, got {n}")
                else:
                    flat = tuple(
                        2.0 if i == j else (-1.0 if abs(i - j) == 1 else 0.0)
                        for i in range(n)
                        for j in range(n)
                    )
                    e.narrow(res_c, T.TensorValueType((n, n), ("up", "down"), flat), self.scope, "aCartan")
                self.done = True
    eng.spawn(_ACartanProp(eng.next_prop_id(), scope, "aCartan"), [arg_c, res_c])


def _wire_a_roots(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`aRoots(n)` -> all `n(n+1)` exact roots `e_i - e_j` (`i != j`) of `A_n = su(n+1)` in `R^{n+1}`."""
    class _ARootsProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tn = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or tn is T.ANY:
                return
            n = _extract_int_val(tn)
            if n is not None:
                if n <= 0:
                    e.fail_scope(self.scope, f"aRoots requires n >= 1, got {n}")
                else:
                    m = n + 1
                    roots: List[T.SingletonType] = []
                    for i in range(m):
                        for j in range(m):
                            if i != j:
                                coords = tuple(
                                    T.make_number_singleton(1 if k == i else (-1 if k == j else 0))
                                    for k in range(m)
                                )
                                roots.append(T.SingletonType(T.ListType(T.INT), coords))
                    e.narrow(res_c, T.SingletonType(T.ListType(T.ListType(T.INT)), tuple(roots)), self.scope, "aRoots")
                self.done = True
    eng.spawn(_ARootsProp(eng.next_prop_id(), scope, "aRoots"), [arg_c, res_c])


# ---------------------------------------------------------------------------
# Exact STA-Octonion (Lasenby) & E7 Three-Generations (Baez) Builtins
# ---------------------------------------------------------------------------

def _wire_oct_mul(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    lc, rc = _split_pair(eng, scope, arg_c, "omL", "omR")

    class _OMProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tl = _deref_val(e, self.scope, e.read(lc, self.scope))
            tr = _deref_val(e, self.scope, e.read(rc, self.scope))
            if self.scope.is_failed() or tl is T.ANY or tr is T.ANY:
                return
            if isinstance(tl, T.ExactMultivectorValueType) and isinstance(tr, T.ExactMultivectorValueType):
                if tl.sig != WOE.STA_EXACT or tr.sig != WOE.STA_EXACT:
                    e.fail_scope(self.scope, "octMul requires exact STA (ClC(1,3,0)) even multivectors")
                else:
                    e.narrow(res_c, T.ExactMultivectorValueType(WOE.STA_EXACT, WOE.sta_oct_mul(tl.terms, tr.terms)), self.scope, "octMul")
                self.done = True
    eng.spawn(_OMProp(eng.next_prop_id(), scope, "octMul"), [lc, rc, res_c])


def _wire_oct_conj(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _OCProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or t is T.ANY:
                return
            if isinstance(t, T.ExactMultivectorValueType):
                if t.sig != WOE.STA_EXACT:
                    e.fail_scope(self.scope, "octConj requires exact STA multivector")
                else:
                    e.narrow(res_c, T.ExactMultivectorValueType(WOE.STA_EXACT, WOE.sta_oct_conj(t.terms)), self.scope, "octConj")
                self.done = True
    eng.spawn(_OCProp(eng.next_prop_id(), scope, "octConj"), [arg_c, res_c])


def _wire_dirac_j0(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _J0Prop(E.Propagator):
        def step(self, e: E.Engine) -> None:
            t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or t is T.ANY:
                return
            if isinstance(t, T.ExactMultivectorValueType):
                if t.sig != WOE.STA_EXACT:
                    e.fail_scope(self.scope, "diracJ0 requires exact STA multivector")
                else:
                    e.narrow(res_c, _cfrac_to_wtype(WOE.sta_dirac_j0(t.terms)), self.scope, "diracJ0")
                self.done = True
    eng.spawn(_J0Prop(eng.next_prop_id(), scope, "diracJ0"), [arg_c, res_c])


def _wire_oct_assoc(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _OAProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            at = e.read(arg_c, self.scope)
            if not (isinstance(at, T.TupleType) and len(at.members) == 3):
                return
            ts = [_deref_val(e, self.scope, m) for m in at.members]
            if self.scope.is_failed() or any(m is T.ANY for m in ts):
                return
            if all(isinstance(m, T.ExactMultivectorValueType) for m in ts):
                a, b, c = ts[0], ts[1], ts[2]
                assert isinstance(a, T.ExactMultivectorValueType) and isinstance(b, T.ExactMultivectorValueType) and isinstance(c, T.ExactMultivectorValueType)
                if a.sig != WOE.STA_EXACT or b.sig != WOE.STA_EXACT or c.sig != WOE.STA_EXACT:
                    e.fail_scope(self.scope, "octAssoc requires exact STA multivectors")
                else:
                    e.narrow(res_c, T.ExactMultivectorValueType(WOE.STA_EXACT, WOE.sta_oct_assoc(a.terms, b.terms, c.terms)), self.scope, "octAssoc")
                self.done = True
    eng.spawn(_OAProp(eng.next_prop_id(), scope, "octAssoc"), [arg_c, res_c])


def _mats7_to_wlist(mats: List[List[List[Fraction]]]) -> T.SingletonType:
    out = tuple(
        T.TensorValueType((7, 7), ("up", "down"), tuple(float(m[r][c]) for r in range(7) for c in range(7)))
        for m in mats
    )
    return T.SingletonType(T.ListType(T.MATRIX), out)


def _wire_e7_roots(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _E7RProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            roots_w = tuple(
                T.SingletonType(T.ListType(T.RATIONAL), tuple(T.make_number_singleton(x) for x in r))
                for r in WOE.E7_ROOTS
            )
            e.narrow(res_c, T.SingletonType(T.ListType(T.ListType(T.RATIONAL)), roots_w), self.scope, "e7Roots")
            self.done = True
    eng.spawn(_E7RProp(eng.next_prop_id(), scope, "e7Roots"), [arg_c, res_c])


def _wire_e7_cartan(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _E7CProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            cm = WOE.e7_cartan_matrix()
            flat = tuple(float(cm[i][j]) for i in range(7) for j in range(7))
            e.narrow(res_c, T.TensorValueType((7, 7), ("up", "down"), flat), self.scope, "e7Cartan")
            self.done = True
    eng.spawn(_E7CProp(eng.next_prop_id(), scope, "e7Cartan"), [arg_c, res_c])


_E7_SU8_STRUCT = T.StructureType(
    name="E7BranchSU8",
    lineage=("E7BranchSU8",),
    fields=(
        ("a7Roots", T.NAT),
        ("rep70Roots", T.NAT),
        ("totalRoots", T.NAT),
        ("dimSU8", T.NAT),
        ("dimE7", T.NAT),
    ),
)

_E7_3GEN_STRUCT = T.StructureType(
    name="E7Branch3Gen",
    lineage=("E7Branch3Gen",),
    fields=(
        ("dimE7", T.NAT),
        ("dimSubalg", T.NAT),
        ("nGen", T.NAT),
        ("dimPerGen", T.NAT),
        ("gen1", T.ListType(T.ANY)),
        ("gen2", T.ListType(T.ANY)),
        ("gen3", T.ListType(T.ANY)),
    ),
)


def _wire_e7_branch_su8(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _E7S8Prop(E.Propagator):
        def step(self, e: E.Engine) -> None:
            d = WOE.e7_branch_su8()
            sv = T.StructureValueType(
                struct_type=_E7_SU8_STRUCT,
                values=(
                    ("a7Roots", T.make_number_singleton(d["a7_roots"], T.NAT)),
                    ("rep70Roots", T.make_number_singleton(d["rep70_roots"], T.NAT)),
                    ("totalRoots", T.make_number_singleton(d["total_roots"], T.NAT)),
                    ("dimSU8", T.make_number_singleton(d["dim_su8"], T.NAT)),
                    ("dimE7", T.make_number_singleton(d["dim_e7"], T.NAT)),
                ),
            )
            e.narrow(res_c, sv, self.scope, "e7BranchSU8")
            self.done = True
    eng.spawn(_E7S8Prop(eng.next_prop_id(), scope, "e7BranchSU8"), [arg_c, res_c])


def _wire_e7_branch_3gen(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _E7G3Prop(E.Propagator):
        def step(self, e: E.Engine) -> None:
            d = WOE.e7_branch_three_generations()
            gens = d["generations"]
            assert isinstance(gens, list)

            def _gen_list(gdict: Dict[str, Any]) -> T.SingletonType:
                rows = tuple(
                    T.TupleType((
                        T.SingletonType(T.STRING, lbl),
                        T.make_number_singleton(t3l),
                        T.make_number_singleton(yv),
                        T.make_number_singleton(qv),
                        T.make_number_singleton(bl),
                    ))
                    for (t3l, yv, qv, bl, lbl) in gdict["states_16L"]
                )
                return T.SingletonType(T.ListType(T.ANY), rows)

            sv = T.StructureValueType(
                struct_type=_E7_3GEN_STRUCT,
                values=(
                    ("dimE7", T.make_number_singleton(int(d["dim_e7"]), T.NAT)),  # type: ignore[arg-type]
                    ("dimSubalg", T.make_number_singleton(int(d["dim_subalg"]), T.NAT)),  # type: ignore[arg-type]
                    ("nGen", T.make_number_singleton(int(d["n_generations"]), T.NAT)),  # type: ignore[arg-type]
                    ("dimPerGen", T.make_number_singleton(int(d["dim_per_gen"]), T.NAT)),  # type: ignore[arg-type]
                    ("gen1", _gen_list(gens[0])),
                    ("gen2", _gen_list(gens[1])),
                    ("gen3", _gen_list(gens[2])),
                ),
            )
            e.narrow(res_c, sv, self.scope, "e7Branch3Gen")
            self.done = True
    eng.spawn(_E7G3Prop(eng.next_prop_id(), scope, "e7Branch3Gen"), [arg_c, res_c])


# ---------------------------------------------------------------------------
# Torsors (Affine Points, TempC, Epoch) & Multiplicative Dimensional Units
# ---------------------------------------------------------------------------

def _dim_add(d1: Tuple[int, ...], d2: Tuple[int, ...]) -> Tuple[int, ...]:
    return tuple(a + b for a, b in zip(d1, d2))


def _dim_sub(d1: Tuple[int, ...], d2: Tuple[int, ...]) -> Tuple[int, ...]:
    return tuple(a - b for a, b in zip(d1, d2))


def _wrap_qty(dim: Tuple[int, ...], val: Any) -> T.WType:
    """Wrap `(dim, val)` as `QuantityValueType`, collapsing cleanly to dimensionless when `dim == DIM_ZERO`."""
    if dim == T.DIM_ZERO:
        if isinstance(val, float):
            return T.make_float64_singleton(val)
        return val
    return T.QuantityValueType(dim, val)


def _torsor_point_add_sub(
    op_strs: List[str],
    items: Tuple[T.WType, ...],
) -> Tuple[Optional[T.WType], Optional[str]]:
    """Enforce affine Point torsor laws across a `+`/`-` chain:
      - `Point - Point -> Disp` (`Vec`),
      - `Point ± Disp -> Point`, `Disp + Point -> Point`,
      - `Point + Point -> ERROR`, `Disp - Point -> ERROR`.
    """
    acc: T.WType = items[0]
    for op_s, rhs in zip(op_strs, items[1:]):
        if isinstance(acc, T.PointValueType) and isinstance(rhs, T.PointValueType):
            if op_s == "+":
                return None, "Cannot add two affine Points (torsor violation); use affineComb or lerp"
            if acc.dim != rhs.dim:
                return None, f"Point dimension mismatch: {acc.dim} vs {rhs.dim}"
            acc = T.TensorValueType((acc.dim,), ("up",), tuple(a - b for a, b in zip(acc.coords, rhs.coords)))
        elif isinstance(acc, T.PointValueType) and isinstance(rhs, T.TensorValueType):
            if rhs.rank != 1 or rhs.variance != ("up",) or rhs.shape[0] != acc.dim:
                return None, f"Cannot translate Point({acc.dim}) by {rhs.display()}"
            sgn = 1.0 if op_s == "+" else -1.0
            acc = T.PointValueType(tuple(a + sgn * b for a, b in zip(acc.coords, rhs.data)))
        elif isinstance(acc, T.TensorValueType) and isinstance(rhs, T.PointValueType):
            if op_s == "-":
                return None, "Cannot subtract an affine Point from a displacement vector (torsor violation)"
            if acc.rank != 1 or acc.variance != ("up",) or acc.shape[0] != rhs.dim:
                return None, f"Cannot translate Point({rhs.dim}) by {acc.display()}"
            acc = T.PointValueType(tuple(a + b for a, b in zip(acc.data, rhs.coords)))
        elif isinstance(acc, T.TensorValueType) and isinstance(rhs, T.TensorValueType):
            nxt, err = _tensor_add_sub_chain([op_s], (acc, rhs))
            if err is not None:
                return None, err
            assert nxt is not None
            acc = nxt
        else:
            return None, f"Unsupported affine Point operation: {acc.display()} {op_s} {rhs.display()}"
    return acc, None


def _torsor_affine_add_sub(
    op_strs: List[str],
    items: Tuple[T.WType, ...],
) -> Tuple[Optional[T.WType], Optional[str]]:
    """Enforce additive scalar torsor laws (e.g. `TempC` = Kelvin-torsor, `Epoch` = Second-torsor)."""
    acc: T.WType = items[0]
    for op_s, rhs in zip(op_strs, items[1:]):
        if isinstance(acc, T.AffineScalarValueType) and isinstance(rhs, T.AffineScalarValueType):
            if op_s == "+":
                return None, f"Cannot add two {acc.scale} torsor values (no canonical origin)"
            if acc.scale != rhs.scale:
                return None, f"Cannot subtract incompatible torsor scales: {acc.scale} vs {rhs.scale}"
            acc = _wrap_qty(acc.diff_dim, acc.value - rhs.value)
        elif isinstance(acc, T.AffineScalarValueType) and isinstance(rhs, T.QuantityValueType):
            if not isinstance(rhs.val, float) or rhs.dim != acc.diff_dim:
                return None, f"Cannot offset {acc.scale} by [{T.format_si_dim(rhs.dim)}] (expected [{T.format_si_dim(acc.diff_dim)}])"
            sgn = 1.0 if op_s == "+" else -1.0
            acc = T.AffineScalarValueType(acc.scale, acc.value + sgn * rhs.val, acc.diff_dim)
        elif isinstance(acc, T.QuantityValueType) and isinstance(rhs, T.AffineScalarValueType):
            if op_s == "-":
                return None, f"Cannot subtract {rhs.scale} torsor from a difference quantity"
            if not isinstance(acc.val, float) or acc.dim != rhs.diff_dim:
                return None, f"Cannot offset {rhs.scale} by [{T.format_si_dim(acc.dim)}]"
            acc = T.AffineScalarValueType(rhs.scale, rhs.value + acc.val, rhs.diff_dim)
        elif isinstance(acc, T.QuantityValueType) and isinstance(rhs, T.QuantityValueType):
            nxt, err = _qty_add_sub_chain([op_s], (acc, rhs))
            if err is not None:
                return None, err
            assert nxt is not None
            acc = nxt
        else:
            return None, f"Unsupported torsor operation: {acc.display()} {op_s} {rhs.display()}"
    return acc, None


def _qty_add_sub_chain(
    op_strs: List[str],
    items: Tuple[T.WType, ...],
) -> Tuple[Optional[T.WType], Optional[str]]:
    if not all(isinstance(m, T.QuantityValueType) for m in items):
        dims = [f"[{T.format_si_dim(m.dim)}]" if isinstance(m, T.QuantityValueType) else "[1]" for m in items]
        return None, f"Dimension mismatch in '+'/'-': {' vs '.join(dims)}"
    q0 = items[0]
    assert isinstance(q0, T.QuantityValueType)
    dim = q0.dim
    for m in items[1:]:
        assert isinstance(m, T.QuantityValueType)
        if m.dim != dim:
            return None, f"Dimension mismatch in '+'/'-': [{T.format_si_dim(dim)}] vs [{T.format_si_dim(m.dim)}]"
    vals = [m.val for m in items]  # type: ignore[union-attr]
    if all(isinstance(v, float) for v in vals):
        terms = [vals[0]] + [(v if op_s == "+" else -v) for op_s, v in zip(op_strs, vals[1:])]
        return _wrap_qty(dim, math.fsum(terms)), None
    if all(isinstance(v, T.TensorValueType) for v in vals):
        res_t, err = _tensor_add_sub_chain(op_strs, tuple(vals))
        if err is not None:
            return None, err
        return _wrap_qty(dim, res_t), None
    if all(isinstance(v, T.MultivectorValueType) for v in vals):
        sig = vals[0].sig
        if any(v.sig != sig for v in vals[1:]):
            return None, "Algebra mismatch in dimensional Multivector '+'/'-'"
        res_mv = GA.ga_add_sub(sig, op_strs, [v.terms for v in vals])
        return _wrap_qty(dim, T.MultivectorValueType(sig, res_mv)), None
    return None, "Incompatible value kinds inside dimensional '+'/'-'"


def _qty_unwrap_item(m: T.WType) -> Tuple[Optional[Tuple[int, ...]], Any, Optional[str]]:
    if isinstance(m, T.QuantityValueType):
        return m.dim, m.val, None
    if isinstance(m, (T.TensorValueType, T.MultivectorValueType)):
        return T.DIM_ZERO, m, None
    fv = _extract_sciw_f64(m)
    if fv is not None:
        return T.DIM_ZERO, _f64_to_pyfloat(fv), None
    return None, None, f"cannot use {m.display()} in dimensional '*'/'/'"


def _qty_mul_div_chain(
    op_strs: List[str],
    items: Tuple[T.WType, ...],
) -> Tuple[Optional[T.WType], Optional[str]]:
    d0, v0, err = _qty_unwrap_item(items[0])
    if err is not None:
        return None, err
    assert d0 is not None
    acc_dim = d0
    acc_val: Any = v0
    for op_s, rhs_item in zip(op_strs, items[1:]):
        dr, vr, err = _qty_unwrap_item(rhs_item)
        if err is not None:
            return None, err
        assert dr is not None
        if op_s == "*":
            acc_dim = _dim_add(acc_dim, dr)
            if isinstance(acc_val, float) and isinstance(vr, float):
                acc_val = acc_val * vr
            elif isinstance(acc_val, T.TensorValueType) or isinstance(vr, T.TensorValueType):
                wa = T.make_float64_singleton(acc_val) if isinstance(acc_val, float) else acc_val
                wb = T.make_float64_singleton(vr) if isinstance(vr, float) else vr
                nxt, merr = _tensor_mul_pair(wa, wb)
                if merr is not None:
                    return None, merr
                acc_val = nxt.value if isinstance(nxt, T.SingletonType) else nxt
            elif isinstance(acc_val, T.MultivectorValueType) or isinstance(vr, T.MultivectorValueType):
                if isinstance(acc_val, T.MultivectorValueType) and isinstance(vr, T.MultivectorValueType):
                    if acc_val.sig != vr.sig:
                        return None, "Algebra mismatch in dimensional GA '*'"
                    acc_val = T.MultivectorValueType(acc_val.sig, GA.ga_gp(acc_val.sig, acc_val.terms, vr.terms))
                elif isinstance(acc_val, T.MultivectorValueType) and isinstance(vr, float):
                    acc_val = T.MultivectorValueType(acc_val.sig, GA.ga_scale(acc_val.terms, vr))
                elif isinstance(acc_val, float) and isinstance(vr, T.MultivectorValueType):
                    acc_val = T.MultivectorValueType(vr.sig, GA.ga_scale(vr.terms, acc_val))
                else:
                    return None, "Incompatible types in dimensional '*'"
            else:
                return None, "Incompatible types in dimensional '*'"
        else:  # "/"
            acc_dim = _dim_sub(acc_dim, dr)
            if isinstance(acc_val, float) and isinstance(vr, float):
                acc_val = (math.inf if acc_val > 0 else (-math.inf if acc_val < 0 else math.nan)) if vr == 0.0 else acc_val / vr
            elif isinstance(acc_val, T.TensorValueType) and isinstance(vr, float):
                acc_val = T.TensorValueType(acc_val.shape, acc_val.variance, tuple(x / vr for x in acc_val.data))
            elif isinstance(acc_val, T.MultivectorValueType) and isinstance(vr, float):
                acc_val = T.MultivectorValueType(acc_val.sig, GA.ga_scale(acc_val.terms, 1.0 / vr))
            elif isinstance(acc_val, T.MultivectorValueType) and isinstance(vr, T.MultivectorValueType):
                if acc_val.sig != vr.sig:
                    return None, "Algebra mismatch in dimensional GA '/'"
                inv_r = GA.ga_inv(vr.sig, vr.terms)
                if inv_r is None:
                    return None, "Multivector divisor is not invertible"
                acc_val = T.MultivectorValueType(acc_val.sig, GA.ga_gp(acc_val.sig, acc_val.terms, inv_r))
            else:
                return None, "Incompatible types in dimensional '/'"
    return _wrap_qty(acc_dim, acc_val), None


def _wire_point_ctor(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`Point([x, y, z])` or `Point(x, y, z)` -> `PointValueType`."""
    class _PtProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            at = e.read(arg_c, self.scope)
            if at is T.ANY:
                return
            vals = _extract_float_list(at)
            if vals is None and isinstance(at, T.TupleType):
                if any(m is T.ANY for m in at.members):
                    return
                fvs = [_extract_sciw_f64(m) for m in at.members]
                if all(v is not None for v in fvs):
                    vals = [_f64_to_pyfloat(v) for v in fvs]
            if vals is not None:
                e.narrow(res_c, T.PointValueType(tuple(vals)), self.scope, "Point")
                self.done = True
    eng.spawn(_PtProp(eng.next_prop_id(), scope, "Point"), [arg_c, res_c])


def _wire_affine_comb(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`affineComb([(w1, P1), (w2, P2), ...])` -> barycentric combination requiring `Σ w_i == 1`!"""
    class _AffCombProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            at = e.read(arg_c, self.scope)
            if not (isinstance(at, T.SingletonType) and isinstance(at.base, T.ListType)):
                return
            if not at.value:
                e.fail_scope(self.scope, "affineComb requires a non-empty list of (weight, Point) pairs")
                self.done = True
                return
            pairs: List[Tuple[float, T.PointValueType]] = []
            for item in at.value:
                if not (isinstance(item, T.TupleType) and len(item.members) == 2):
                    return
                fw = _extract_sciw_f64(item.members[0])
                pt = _deref_val(e, self.scope, item.members[1])
                if fw is None or not isinstance(pt, T.PointValueType):
                    return
                pairs.append((_f64_to_pyfloat(fw), pt))
            wsum = math.fsum(w for w, _ in pairs)
            if abs(wsum - 1.0) > 1e-9:
                e.fail_scope(self.scope, f"affineComb weights must sum to 1 (torsor invariance), got {wsum}")
                self.done = True
                return
            dim = pairs[0][1].dim
            if any(p.dim != dim for _, p in pairs[1:]):
                e.fail_scope(self.scope, "affineComb points must all have the same dimension")
                self.done = True
                return
            coords = tuple(math.fsum(w * p.coords[i] for w, p in pairs) for i in range(dim))
            e.narrow(res_c, T.PointValueType(coords), self.scope, "affineComb")
            self.done = True
    eng.spawn(_AffCombProp(eng.next_prop_id(), scope, "affineComb"), [arg_c, res_c])


def _wire_lerp(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`lerp(P, Q, t)` -> `P + t * (Q - P)` (exact affine interpolation)."""
    class _LerpProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            at = e.read(arg_c, self.scope)
            if not (isinstance(at, T.TupleType) and len(at.members) == 3):
                return
            p1 = _deref_val(e, self.scope, at.members[0])
            p2 = _deref_val(e, self.scope, at.members[1])
            ft = _extract_sciw_f64(at.members[2])
            if isinstance(p1, T.PointValueType) and isinstance(p2, T.PointValueType) and ft is not None:
                if p1.dim != p2.dim:
                    e.fail_scope(self.scope, f"lerp dimension mismatch: {p1.dim} vs {p2.dim}")
                else:
                    tv = _f64_to_pyfloat(ft)
                    coords = tuple(a + tv * (b - a) for a, b in zip(p1.coords, p2.coords))
                    e.narrow(res_c, T.PointValueType(coords), self.scope, "lerp")
                self.done = True
    eng.spawn(_LerpProp(eng.next_prop_id(), scope, "lerp"), [arg_c, res_c])


def _wire_to_pga(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`toPGA(P)` -> lifts 3D `Point` (or `Disp` vec) to `PGA3`, or 2D `Point` to `PGA2`."""
    class _ToPGAProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or t is T.ANY:
                return
            if isinstance(t, T.PointValueType):
                if t.dim == 3:
                    x, y, z = t.coords
                    e.narrow(res_c, T.MultivectorValueType(GA.PGA3, GA._clean_terms({14: 1.0, 13: -x, 11: y, 7: -z})), self.scope, "toPGA3")
                elif t.dim == 2:
                    x, y = t.coords
                    e.narrow(res_c, T.MultivectorValueType(GA.PGA2, GA._clean_terms({6: 1.0, 5: -x, 3: y})), self.scope, "toPGA2")
                else:
                    e.fail_scope(self.scope, f"toPGA supports 2D or 3D Points, got dim {t.dim}")
                self.done = True
                return
            if isinstance(t, T.TensorValueType) and t.rank == 1 and t.variance == ("up",):
                if t.shape[0] == 3:
                    x, y, z = t.data
                    e.narrow(res_c, T.MultivectorValueType(GA.PGA3, GA._clean_terms({13: -x, 11: y, 7: -z})), self.scope, "toPGA3-dir")
                elif t.shape[0] == 2:
                    x, y = t.data
                    e.narrow(res_c, T.MultivectorValueType(GA.PGA2, GA._clean_terms({5: -x, 3: y})), self.scope, "toPGA2-dir")
                else:
                    e.fail_scope(self.scope, f"toPGA supports 2D or 3D Disp vectors, got shape {t.shape}")
                self.done = True
    eng.spawn(_ToPGAProp(eng.next_prop_id(), scope, "toPGA"), [arg_c, res_c])


def _wire_from_pga(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`fromPGA(mv)` -> extracts a `Point` (when `e123` weight != 0) or `Disp` vec (when weight == 0)."""
    class _FromPGAProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or t is T.ANY:
                return
            if isinstance(t, T.MultivectorValueType):
                d = dict(t.terms)
                if t.sig.p == 3 and t.sig.q == 0 and t.sig.r == 1:
                    w = d.get(14, 0.0)
                    x, y, z = -d.get(13, 0.0), d.get(11, 0.0), -d.get(7, 0.0)
                    if abs(w) > 1e-13:
                        e.narrow(res_c, T.PointValueType((x / w, y / w, z / w)), self.scope, "fromPGA3-pt")
                    else:
                        e.narrow(res_c, T.TensorValueType((3,), ("up",), (x, y, z)), self.scope, "fromPGA3-dir")
                    self.done = True
                    return
                if t.sig.p == 2 and t.sig.q == 0 and t.sig.r == 1:
                    w = d.get(6, 0.0)
                    x, y = -d.get(5, 0.0), d.get(3, 0.0)
                    if abs(w) > 1e-13:
                        e.narrow(res_c, T.PointValueType((x / w, y / w)), self.scope, "fromPGA2-pt")
                    else:
                        e.narrow(res_c, T.TensorValueType((2,), ("up",), (x, y)), self.scope, "fromPGA2-dir")
                    self.done = True
                    return
                e.fail_scope(self.scope, f"fromPGA expects a PGA2 or PGA3 multivector, got {t.sig.display()}")
                self.done = True
    eng.spawn(_FromPGAProp(eng.next_prop_id(), scope, "fromPGA"), [arg_c, res_c])


def _make_affine_scalar_ctor(scale: str, diff_dim: Tuple[int, ...]):
    def _wire(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        class _AffScProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
                if self.scope.is_failed() or t is T.ANY:
                    return
                fv = _extract_sciw_f64(t)
                if fv is not None:
                    e.narrow(res_c, T.AffineScalarValueType(scale, _f64_to_pyfloat(fv), diff_dim), self.scope, scale)
                    self.done = True
        eng.spawn(_AffScProp(eng.next_prop_id(), scope, scale), [arg_c, res_c])
    return _wire


def _wire_to_kelvin(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    class _ToKProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            t = _deref_val(e, self.scope, e.read(arg_c, self.scope))
            if self.scope.is_failed() or t is T.ANY:
                return
            if isinstance(t, T.AffineScalarValueType) and t.scale == "TempC":
                e.narrow(res_c, T.QuantityValueType(T.DIM_TEMP, t.value + 273.15), self.scope, "toKelvin")
                self.done = True
    eng.spawn(_ToKProp(eng.next_prop_id(), scope, "toKelvin"), [arg_c, res_c])


def _wire_value_in(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
    """`valueIn(q, unit)` -> checks `q.dim == unit.dim` and returns dimensionless `q / unit`."""
    qc, uc = _split_pair(eng, scope, arg_c, "vinQ", "vinU")

    class _ValInProp(E.Propagator):
        def step(self, e: E.Engine) -> None:
            tq = _deref_val(e, self.scope, e.read(qc, self.scope))
            tu = _deref_val(e, self.scope, e.read(uc, self.scope))
            if self.scope.is_failed() or tq is T.ANY or tu is T.ANY:
                return
            if isinstance(tq, T.QuantityValueType) and isinstance(tu, T.QuantityValueType):
                if tq.dim != tu.dim:
                    e.fail_scope(self.scope, f"valueIn dimension mismatch: [{T.format_si_dim(tq.dim)}] vs [{T.format_si_dim(tu.dim)}]")
                    self.done = True
                    return
                if not isinstance(tu.val, float) or tu.val == 0.0:
                    e.fail_scope(self.scope, "valueIn requires a nonzero scalar unit")
                    self.done = True
                    return
                if isinstance(tq.val, float):
                    e.narrow(res_c, T.make_float64_singleton(tq.val / tu.val), self.scope, "valueIn-s")
                elif isinstance(tq.val, T.TensorValueType):
                    e.narrow(res_c, T.TensorValueType(tq.val.shape, tq.val.variance, tuple(x / tu.val for x in tq.val.data)), self.scope, "valueIn-t")
                else:
                    e.narrow(res_c, T.MultivectorValueType(tq.val.sig, GA.ga_scale(tq.val.terms, 1.0 / tu.val)), self.scope, "valueIn-ga")
                self.done = True
    eng.spawn(_ValInProp(eng.next_prop_id(), scope, "valueIn"), [qc, uc, res_c])


def _normalize_dist_entries(raw_pairs: Sequence[Tuple[Any, Fraction]], elem_type: T.WType) -> T.DistValueType:
    """Aggregate duplicate support values, drop 0-weight outcomes, and sort canonically."""
    agg: Dict[Any, Fraction] = {}
    for val, prob in raw_pairs:
        if prob == 0:
            continue
        agg[val] = agg.get(val, Fraction(0)) + prob
    sorted_items = tuple(sorted(agg.items(), key=lambda kv: (str(type(kv[0]).__name__), kv[0])))
    return T.DistValueType(elem_type, sorted_items)


# ---------------------------------------------------------------------------
# Type Property Registrations (`.fromConstant`, `Bool.true/false`, `Nat.zero/succ`)
# ---------------------------------------------------------------------------

def _register_all_type_properties() -> None:
    def _make_from_const(target: T.WType) -> T.ProcValueType:
        def _wire(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
            class _FCProp(E.Propagator):
                def step(self, e: E.Engine) -> None:
                    at = e.read(arg_c, self.scope)
                    if at is T.ANY:
                        return
                    if isinstance(at, T.ConstantType):
                        parsed = T.parse_constant(target, at.raw)
                        if parsed is T.EMPTY:
                            e.fail_scope(self.scope, f"{target.display()}.fromConstant rejected {at.raw}")
                        else:
                            e.narrow(res_c, parsed, self.scope, f"{target.display()}.fromConstant")
                        self.done = True
                    elif T.is_subtype(at, target):
                        e.narrow(res_c, at, self.scope, "fromConstant-id")
                        if T.is_singleton(at):
                            self.done = True
                    else:
                        e.fail_scope(self.scope, f"{target.display()}.fromConstant rejected {at.display()}")
                        self.done = True

            eng.spawn(_FCProp(eng.next_prop_id(), scope, f"{target.display()}.fromConstant"), [arg_c, res_c])

        return T.ProcValueType(
            T.ArrowType(T.ANY, target, "=>"),
            E.BuiltinProcImpl(f"{target.display()}.fromConstant", _wire),
            f"{target.display()}.fromConstant",
        )

    for prim in (T.STRING, T.NAT, T.INT, T.RATIONAL, T.REAL, T.ATOM, T.FLOAT64, T.FINITE_FLOAT64):
        E.register_type_property(prim, ".fromConstant", _make_from_const(prim))

    # Float64 & FiniteFloat64 properties
    E.register_type_property(T.FLOAT64, ".posInf", T.SingletonType(T.FLOAT64, "posInf"))
    E.register_type_property(T.FLOAT64, ".negInf", T.SingletonType(T.FLOAT64, "negInf"))
    E.register_type_property(T.FLOAT64, ".nan", T.SingletonType(T.FLOAT64, "nan"))

    def _wire_f64_from_real(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        class _F64FromRealProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                at = _deref_val(e, self.scope, e.read(arg_c, self.scope))
                if self.scope.is_failed() or at is T.ANY:
                    return
                fr = _to_exact_frac(at)
                if fr is not None:
                    e.narrow(res_c, T.make_float64_singleton(float(fr)), self.scope, "Float64.fromReal")
                    self.done = True
                    return
                fv = _extract_f64(at)
                if fv is not None:
                    e.narrow(res_c, T.make_float64_singleton(fv), self.scope, "Float64.fromReal-id")
                    self.done = True

        eng.spawn(_F64FromRealProp(eng.next_prop_id(), scope, "Float64.fromReal"), [arg_c, res_c])

    E.register_type_property(
        T.FLOAT64,
        ".fromReal",
        T.ProcValueType(T.ArrowType(T.REAL, T.FLOAT64, "=>>"), E.BuiltinProcImpl("Float64.fromReal", _wire_f64_from_real), "Float64.fromReal"),
    )

    def _wire_ff64_to_rat(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        class _ToRatProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                at = _deref_val(e, self.scope, e.read(arg_c, self.scope))
                if self.scope.is_failed() or at is T.ANY:
                    return
                if isinstance(at, T.SingletonType) and at.base is T.FINITE_FLOAT64:
                    e.narrow(res_c, T.make_number_singleton(Fraction(at.value), T.RATIONAL), self.scope, "FiniteFloat64.toRational")
                    self.done = True
                elif isinstance(at, T.SingletonType) and at.base is T.FLOAT64:
                    e.fail_scope(self.scope, f"Non-finite Float64 {at.display()} cannot embed into Rational")
                    self.done = True

        eng.spawn(_ToRatProp(eng.next_prop_id(), scope, "FiniteFloat64.toRational"), [arg_c, res_c])

    E.register_type_property(
        T.FINITE_FLOAT64,
        ".toRational",
        T.ProcValueType(T.ArrowType(T.FINITE_FLOAT64, T.RATIONAL, "<=>>"), E.BuiltinProcImpl("FiniteFloat64.toRational", _wire_ff64_to_rat), "FiniteFloat64.toRational"),
    )

    # Interval.of(lo, hi) & Interval.contains(iv, x)
    def _wire_interval_of(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        lc, rc = _split_pair(eng, scope, arg_c, "ivLo", "ivHi")

        class _IvOfProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                tl = _deref_val(e, self.scope, e.read(lc, self.scope))
                tr = _deref_val(e, self.scope, e.read(rc, self.scope))
                if self.scope.is_failed() or tl is T.ANY or tr is T.ANY:
                    return
                fl = _to_exact_frac(tl)
                fr = _to_exact_frac(tr)
                if fl is None or fr is None:
                    return
                if fl > fr:
                    e.fail_scope(self.scope, f"Interval.of requires lo <= hi, got {fl} > {fr}")
                    self.done = True
                    return
                e.narrow(res_c, T.IntervalValueType(_round_down_f64(fl), _round_up_f64(fr)), self.scope, "Interval.of")
                self.done = True

        eng.spawn(_IvOfProp(eng.next_prop_id(), scope, "Interval.of"), [lc, rc, res_c])

    def _wire_interval_contains(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        ic, xc = _split_pair(eng, scope, arg_c, "ivObj", "ivVal")

        class _IvContainsProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                ti = _deref_val(e, self.scope, e.read(ic, self.scope))
                tx = _deref_val(e, self.scope, e.read(xc, self.scope))
                if self.scope.is_failed() or ti is T.ANY or tx is T.ANY:
                    return
                if isinstance(ti, T.IntervalValueType):
                    fx = _to_exact_frac(tx)
                    if fx is not None:
                        inside = Fraction(ti.lo) <= fx <= Fraction(ti.hi)
                        e.narrow(res_c, T.SingletonType(T.BOOL, inside), self.scope, "Interval.contains")
                        self.done = True

        eng.spawn(_IvContainsProp(eng.next_prop_id(), scope, "Interval.contains"), [ic, xc, res_c])

    E.register_type_property(
        T.INTERVAL,
        ".of",
        T.ProcValueType(T.ArrowType(T.TupleType((T.REAL, T.REAL)), T.INTERVAL, "=>"), E.BuiltinProcImpl("Interval.of", _wire_interval_of), "Interval.of"),
    )
    E.register_type_property(
        T.INTERVAL,
        ".contains",
        T.ProcValueType(T.ArrowType(T.TupleType((T.INTERVAL, T.REAL)), T.BOOL, "=>>"), E.BuiltinProcImpl("Interval.contains", _wire_interval_contains), "Interval.contains"),
    )

    # Dist (Markov Category / Giry Monad) combinators on `Dist` type constructor!
    dist_sym = T.SymbolicType("Dist")

    def _wire_dist_dirac(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        class _DiracProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                at = _deref_val(e, self.scope, e.read(arg_c, self.scope))
                if self.scope.is_failed() or at is T.ANY:
                    return
                fr = _to_exact_frac(at)
                if fr is not None:
                    val = int(fr.numerator) if fr.denominator == 1 else fr
                    e.narrow(res_c, _normalize_dist_entries([(val, Fraction(1))], T.REAL), self.scope, "Dist.dirac")
                    self.done = True
                    return
                ok, pv = T.extract_python_value(at)
                if ok:
                    base = at.base if isinstance(at, T.SingletonType) else at
                    e.narrow(res_c, _normalize_dist_entries([(pv, Fraction(1))], base), self.scope, "Dist.dirac")
                    self.done = True

        eng.spawn(_DiracProp(eng.next_prop_id(), scope, "Dist.dirac"), [arg_c, res_c])

    def _wire_dist_uniform(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        class _UniformProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                at = e.read(arg_c, self.scope)
                if at is T.ANY:
                    return
                if isinstance(at, T.SingletonType) and isinstance(at.base, T.ListType):
                    elems = at.value
                    if not elems:
                        e.fail_scope(self.scope, "Dist.uniform requires a non-empty list")
                        self.done = True
                        return
                    p = Fraction(1, len(elems))
                    pairs: List[Tuple[Any, Fraction]] = []
                    for el in elems:
                        fr = _to_exact_frac(el) if isinstance(el, T.WType) else None
                        if fr is not None:
                            v = int(fr.numerator) if fr.denominator == 1 else fr
                        elif isinstance(el, T.WType):
                            ok, v = T.extract_python_value(el)
                            if not ok:
                                return
                        else:
                            v = el
                        pairs.append((v, p))
                    elem_t = T.REAL if all(isinstance(v, (int, Fraction)) for v, _ in pairs) else at.base.elem
                    e.narrow(res_c, _normalize_dist_entries(pairs, elem_t), self.scope, "Dist.uniform")
                    self.done = True

        eng.spawn(_UniformProp(eng.next_prop_id(), scope, "Dist.uniform"), [arg_c, res_c])

    def _wire_dist_categorical(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        class _CatProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                at = e.read(arg_c, self.scope)
                if at is T.ANY:
                    return
                if isinstance(at, T.SingletonType) and isinstance(at.base, T.ListType):
                    pairs: List[Tuple[Any, Fraction]] = []
                    total_p = Fraction(0)
                    for el in at.value:
                        if not (isinstance(el, T.TupleType) and len(el.members) == 2):
                            return
                        vm, pm = el.members
                        pf = _to_exact_frac(pm)
                        if pf is None:
                            return
                        if pf < 0:
                            e.fail_scope(self.scope, f"Dist.categorical received negative probability {pf}")
                            self.done = True
                            return
                        vf = _to_exact_frac(vm)
                        if vf is not None:
                            v = int(vf.numerator) if vf.denominator == 1 else vf
                        else:
                            ok, v = T.extract_python_value(vm)
                            if not ok:
                                return
                        pairs.append((v, pf))
                        total_p += pf
                    if total_p != 1:
                        e.fail_scope(self.scope, f"Dist.categorical probabilities must sum to 1, got {total_p}")
                        self.done = True
                        return
                    elem_t = T.REAL if all(isinstance(v, (int, Fraction)) for v, _ in pairs) else T.ANY
                    e.narrow(res_c, _normalize_dist_entries(pairs, elem_t), self.scope, "Dist.categorical")
                    self.done = True

        eng.spawn(_CatProp(eng.next_prop_id(), scope, "Dist.categorical"), [arg_c, res_c])

    def _wire_dist_expectation(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        class _ExpProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                at = e.read(arg_c, self.scope)
                if isinstance(at, T.DistValueType):
                    mean = sum((Fraction(v) * p for v, p in at.entries), Fraction(0))
                    e.narrow(res_c, T.make_number_singleton(mean), self.scope, "Dist.expectation")
                    self.done = True

        eng.spawn(_ExpProp(eng.next_prop_id(), scope, "Dist.expectation"), [arg_c, res_c])

    def _wire_dist_variance(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        class _VarProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                at = e.read(arg_c, self.scope)
                if isinstance(at, T.DistValueType):
                    mean = sum((Fraction(v) * p for v, p in at.entries), Fraction(0))
                    var = sum((((Fraction(v) - mean) ** 2) * p for v, p in at.entries), Fraction(0))
                    e.narrow(res_c, T.make_number_singleton(var), self.scope, "Dist.variance")
                    self.done = True

        eng.spawn(_VarProp(eng.next_prop_id(), scope, "Dist.variance"), [arg_c, res_c])

    def _wire_dist_convolve_add(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        lc, rc = _split_pair(eng, scope, arg_c, "convL", "convR")

        class _ConvProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                tl = e.read(lc, self.scope)
                tr = e.read(rc, self.scope)
                if isinstance(tl, T.DistValueType) and isinstance(tr, T.DistValueType):
                    pairs: List[Tuple[Any, Fraction]] = []
                    for v1, p1 in tl.entries:
                        for v2, p2 in tr.entries:
                            s = Fraction(v1) + Fraction(v2)
                            sv = int(s.numerator) if s.denominator == 1 else s
                            pairs.append((sv, p1 * p2))
                    e.narrow(res_c, _normalize_dist_entries(pairs, T.REAL), self.scope, "Dist.convolveAdd")
                    self.done = True

        eng.spawn(_ConvProp(eng.next_prop_id(), scope, "Dist.convolveAdd"), [lc, rc, res_c])

    def _wire_dist_pushforward(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        """Push forward a joint measure `mu : Dist(Ω)` along a correlated Random Variable `rv : Ω =>> T`!"""
        mc, fc = _split_pair(eng, scope, arg_c, "pfMu", "pfRV")

        class _PushProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                tm = e.read(mc, self.scope)
                tf = e.read(fc, self.scope)
                if isinstance(tm, T.DistValueType) and isinstance(tf, T.ProcValueType):
                    pairs: List[Tuple[Any, Fraction]] = []
                    for v, p in tm.entries:
                        sub_sc = e.new_scope(self.scope, name="pf_eval")
                        in_val = T.make_number_singleton(v) if isinstance(v, (int, Fraction)) else T.SingletonType(tm.elem, v)
                        in_c = e.new_cell("pf_in", in_val, sub_sc)
                        out_c = e.new_cell("pf_out")
                        E.wire_call_known(e, sub_sc, tf, in_c, out_c)
                        e.run_only(sub_sc)
                        if sub_sc.is_failed():
                            e.fail_scope(self.scope, f"Dist.pushforward failed on sample {v}: {sub_sc.fail_reason}")
                            self.done = True
                            return
                        ov = e.read(out_c, sub_sc)
                        fr = _to_exact_frac(ov)
                        if fr is not None:
                            py_o: Any = int(fr.numerator) if fr.denominator == 1 else fr
                        else:
                            ok, py_o = T.extract_python_value(ov)
                            if not ok:
                                e.fail_scope(self.scope, f"Dist.pushforward did not narrow on sample {v}: {ov.display()}")
                                self.done = True
                                return
                        pairs.append((py_o, p))
                    elem_t = T.REAL if all(isinstance(v, (int, Fraction)) for v, _ in pairs) else T.ANY
                    e.narrow(res_c, _normalize_dist_entries(pairs, elem_t), self.scope, "Dist.pushforward")
                    self.done = True

        eng.spawn(_PushProp(eng.next_prop_id(), scope, "Dist.pushforward"), [mc, fc, res_c])

    def _dproc(name: str, wire_fn: Any) -> T.ProcValueType:
        return T.ProcValueType(T.ArrowType(T.ANY, T.ANY, "=>"), E.BuiltinProcImpl(name, wire_fn), name)

    E.register_type_property(dist_sym, ".dirac", _dproc("Dist.dirac", _wire_dist_dirac))
    E.register_type_property(dist_sym, ".uniform", _dproc("Dist.uniform", _wire_dist_uniform))
    E.register_type_property(dist_sym, ".categorical", _dproc("Dist.categorical", _wire_dist_categorical))
    E.register_type_property(dist_sym, ".expectation", _dproc("Dist.expectation", _wire_dist_expectation))
    E.register_type_property(dist_sym, ".variance", _dproc("Dist.variance", _wire_dist_variance))
    E.register_type_property(dist_sym, ".convolveAdd", _dproc("Dist.convolveAdd", _wire_dist_convolve_add))
    E.register_type_property(dist_sym, ".pushforward", _dproc("Dist.pushforward", _wire_dist_pushforward))

    E.register_type_property(T.BOOL, ".true", T.SingletonType(T.BOOL, True))
    E.register_type_property(T.BOOL, ".false", T.SingletonType(T.BOOL, False))

    # Nat.zero and bidirectional Nat.succ (`Nat <=>> Nat`)!
    E.register_type_property(T.NAT, ".zero", T.SingletonType(T.NAT, 0))

    def _wire_nat_succ(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
        in_c, out_c = (res_c, arg_c) if rev else (arg_c, res_c)

        class _SuccProp(E.Propagator):
            def step(self, e: E.Engine) -> None:
                e.narrow(in_c, T.NAT, self.scope, "succ-in")
                e.narrow(out_c, T.NAT, self.scope, "succ-out")
                ni = _coerce_numeric(e.read(in_c, self.scope))
                no = _coerce_numeric(e.read(out_c, self.scope))
                vi, vo = _num_val(ni), _num_val(no)
                if vi is not None:
                    e.narrow(out_c, T.make_number_singleton(vi + 1, T.NAT), self.scope, "succ-fwd")
                    self.done = True
                    return
                if vo is not None:
                    if vo == 0:
                        e.fail_scope(self.scope, "Nat.succ⁻¹(0) does not exist")
                    else:
                        e.narrow(in_c, T.make_number_singleton(vo - 1, T.NAT), self.scope, "succ-bwd")
                    self.done = True

        eng.spawn(_SuccProp(eng.next_prop_id(), scope, "Nat.succ"), [in_c, out_c])

    E.register_type_property(
        T.NAT,
        ".succ",
        T.ProcValueType(T.ArrowType(T.NAT, T.NAT, "<=>>"), E.BuiltinProcImpl("Nat.succ", _wire_nat_succ), "Nat.succ"),
    )

    # --- Builtin Algebraic Structure Properties (`.addMonoid`, `.mulMonoid`) ---
    # Exact types expose `.addMonoid` / `.mulMonoid` as concrete `StructureValueType`s;
    # approximate types (`Float64`, `Interval`, `Dist`) deliberately do NOT.
    # Because `Monoid` specifies identity via `hasUnit% : ∃!%` (a property, not a data
    # field), combining `Nat.addMonoid + String.addMonoid` or `Empty.addMonoid` merges
    # `.T` by Union, `.op` by commutative `+`, and Props (`assoc`, `hasUnit%`) by `And%`
    # with zero scalar `.unit` field collision (while `.unit` is derived by definite description).
    _monoid_lineage = ("Magma", "Semigroup", "Monoid")
    _cmonoid_lineage = ("Magma", "Semigroup", "Monoid", "CommutativeMonoid")

    def _make_num_monoid_op(carrier: T.WType, is_add: bool) -> T.ProcValueType:
        op_sym = "+" if is_add else "×"
        pname = f"{carrier.display()}.{'add' if is_add else 'mul'}"

        def _wire_op(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
            lc, rc = _split_pair(eng, scope, arg_c, f"{pname}L", f"{pname}R")

            class _NumMonoidOpProp(E.Propagator):
                def step(self, e: E.Engine) -> None:
                    tl = _deref_val(e, self.scope, e.read(lc, self.scope))
                    tr = _deref_val(e, self.scope, e.read(rc, self.scope))
                    if self.scope.is_failed() or _check_not_approx_in_exact_op(e, self.scope, op_sym, tl, tr):
                        self.done = True
                        return
                    e.narrow(lc, carrier, self.scope, f"{pname}-domL")
                    e.narrow(rc, carrier, self.scope, f"{pname}-domR")
                    if self.scope.is_failed():
                        self.done = True
                        return
                    e.narrow(res_c, carrier, self.scope, f"{pname}-cod")
                    tl2 = _deref_val(e, self.scope, e.read(lc, self.scope))
                    tr2 = _deref_val(e, self.scope, e.read(rc, self.scope))
                    nl, nr = _coerce_numeric(tl2), _coerce_numeric(tr2)
                    vl, vr = _num_val(nl), _num_val(nr)
                    if vl is not None and vr is not None:
                        ans = (vl + vr) if is_add else (vl * vr)
                        e.narrow(res_c, T.make_number_singleton(ans), self.scope, f"{pname}-fwd")
                        self.done = True

            eng.spawn(_NumMonoidOpProp(eng.next_prop_id(), scope, pname), [lc, rc, res_c])

        return T.ProcValueType(
            T.ArrowType(T.TupleType((carrier, carrier)), carrier, "=>>"),
            E.BuiltinProcImpl(pname, _wire_op),
            pname,
        )

    def _make_str_concat_op() -> T.ProcValueType:
        def _wire_concat(eng: E.Engine, scope: E.Scope, arg_c: E.Cell, res_c: E.Cell, rev: bool) -> None:
            lc, rc = _split_pair(eng, scope, arg_c, "strCatL", "strCatR")

            class _StrCatProp(E.Propagator):
                def step(self, e: E.Engine) -> None:
                    e.narrow(lc, T.STRING, self.scope, "strCat-domL")
                    e.narrow(rc, T.STRING, self.scope, "strCat-domR")
                    if self.scope.is_failed():
                        self.done = True
                        return
                    e.narrow(res_c, T.STRING, self.scope, "strCat-cod")
                    tl = _deref_val(e, self.scope, e.read(lc, self.scope))
                    tr = _deref_val(e, self.scope, e.read(rc, self.scope))
                    sl, sr = _coerce_string(tl), _coerce_string(tr)
                    if isinstance(sl, T.SingletonType) and isinstance(sr, T.SingletonType):
                        e.narrow(res_c, T.SingletonType(T.STRING, sl.value + sr.value), self.scope, "strCat-fwd")
                        self.done = True

            eng.spawn(_StrCatProp(eng.next_prop_id(), scope, "String.concat"), [lc, rc, res_c])

        return T.ProcValueType(
            T.ArrowType(T.TupleType((T.STRING, T.STRING)), T.STRING, "=>>"),
            E.BuiltinProcImpl("String.concat", _wire_concat),
            "String.concat",
        )

    def _make_monoid_struct(
        carrier: T.WType,
        op_proc: T.ProcValueType,
        commutative: bool,
    ) -> T.StructureValueType:
        op_arrow = T.ArrowType(T.TupleType((carrier, carrier)), carrier, "=>>")
        fields: List[Tuple[str, T.WType]] = [
            ("T", T.TYPE),
            ("op", op_arrow),
            ("assoc", T.PROP),
            ("hasUnit%", T.PROP),
        ]
        vals: List[Tuple[str, T.WType]] = [
            ("T", T.TypeValueType(carrier)),
            ("op", op_proc),
            ("assoc", T.TOP_PROP),
            ("hasUnit%", T.TOP_PROP),
        ]
        if commutative:
            fields.append(("comm", T.PROP))
            vals.append(("comm", T.TOP_PROP))
        st = T.StructureType(
            name="CommutativeMonoid" if commutative else "Monoid",
            lineage=_cmonoid_lineage if commutative else _monoid_lineage,
            fields=tuple(fields),
            base_field="T",
        )
        return T.StructureValueType(struct_type=st, values=tuple(vals))

    for num_t in (T.NAT, T.INT, T.RATIONAL, T.REAL):
        E.register_type_property(
            num_t,
            ".addMonoid",
            _make_monoid_struct(num_t, _make_num_monoid_op(num_t, True), commutative=True),
        )
        E.register_type_property(
            num_t,
            ".mulMonoid",
            _make_monoid_struct(num_t, _make_num_monoid_op(num_t, False), commutative=True),
        )
    E.register_type_property(
        T.STRING,
        ".addMonoid",
        _make_monoid_struct(T.STRING, _make_str_concat_op(), commutative=False),
    )


_register_all_type_properties()


# ---------------------------------------------------------------------------
# `$builtin` Namespace & Initial Environment
# ---------------------------------------------------------------------------

def _proc(name: str, wire_fn: Any, dom: T.WType = T.ANY, cod: T.WType = T.ANY, kind: str = "=>") -> T.ProcValueType:
    return T.ProcValueType(T.ArrowType(dom, cod, kind), E.BuiltinProcImpl(name, wire_fn), name)


def build_builtin_namespace() -> T.NamespaceType:
    entries: Dict[str, T.WType] = {
        # Kinds & Types
        "Class": T.TypeValueType(T.CLASS),
        "Type": T.TypeValueType(T.TYPE),
        "Any": T.TypeValueType(T.ANY),
        "Empty": T.TypeValueType(T.EMPTY),
        "Prop": T.TypeValueType(T.PROP),
        "Top": T.TypeValueType(T.TOP_PROP),
        "Bottom": T.TypeValueType(T.BOTTOM_PROP),
        "StructureType": T.TypeValueType(T.STRUCTURE_TYPE_KIND),
        "QuotientType": T.TypeValueType(T.QUOTIENT_TYPE_KIND),
        "Unit": T.TypeValueType(T.UNIT),
        "zeroTuple": T.UNIT,
        "Atom": T.TypeValueType(T.ATOM),
        "Bool": T.TypeValueType(T.BOOL),
        "String": T.TypeValueType(T.STRING),
        "Nat": T.TypeValueType(T.NAT),
        "Int": T.TypeValueType(T.INT),
        "Rational": T.TypeValueType(T.RATIONAL),
        "Real": T.TypeValueType(T.REAL),
        "FiniteFloat64": T.TypeValueType(T.FINITE_FLOAT64),
        "Float64": T.TypeValueType(T.FLOAT64),
        "Interval": T.TypeValueType(T.INTERVAL),
        "TimeOrder": T.TypeValueType(T.TIME_ORDER),
        # Type constructors
        "List": T.TypeConstructorType("List", lambda elem: T.ListType(elem)),
        "Stream": T.TypeConstructorType("Stream", lambda elem: T.StreamType(elem, is_action=False)),
        "ActionStream": T.TypeConstructorType("ActionStream", lambda elem: T.StreamType(elem, is_action=True)),
        "yield": _proc("yield", _wire_yield_outside("yield"), T.ANY, T.UNIT, "=>>"),
        "yieldFrom": _proc("yieldFrom", _wire_yield_outside("yieldFrom"), T.ANY, T.UNIT, "=>>"),
        "take": _proc("take", _wire_take, T.ANY, T.ANY, "=>>"),
        "takeStream": _proc("takeStream", _wire_take_stream, T.ANY, T.ANY, "=>>"),
        "Tuple": T.TypeConstructorType("Tuple", lambda arg: arg if isinstance(arg, T.TupleType) else T.UNIT),
        "Set": T.TypeConstructorType("Set", lambda elem: T.ArrowType(elem, T.PROP, "=>>")),
        "MultiSet": T.TypeConstructorType("MultiSet", lambda elem: T.SymbolicType(f"MultiSet({elem.display()})")),
        "Vector": T.TypeConstructorType("Vector", lambda arg: T.SymbolicType(f"Vector({arg.display()})")),
        "Dist": T.TypeConstructorType("Dist", lambda elem: T.DistType(elem)),
        "Assignable": T.TypeConstructorType("Assignable", lambda elem: T.AssignableType(elem)),
        "Pointer": T.TypeConstructorType("Pointer", lambda elem: T.PointerType(elem)),
        "Region": T.TypeValueType(T.REGION),
        "newAssignable": _proc("new", _make_alloc_wire("heap"), T.ANY, T.ANY, "~>>"),
        "localAssignable": _proc("local", _make_alloc_wire("local"), T.ANY, T.ANY, "~>>"),
        "staticAssignable": _proc("static", _make_alloc_wire("static"), T.ANY, T.ANY, "~>>"),
        "deleteRef": _proc("delete", _wire_delete_ref, T.ANY, T.UNIT, "~>"),
        "isAlive": _proc("isAlive", _wire_is_alive, T.ANY, T.BOOL, "~>>"),
        "withRegion": _proc("withRegion", _wire_with_region, T.ANY, T.ANY, "~>"),
        "regionNew": _proc("regionNew", _wire_region_new, T.ANY, T.ANY, "~>>"),
        "assign": _proc(":=", _wire_assign, T.ANY, T.ANY, "~>>"),
        "addAssign": _proc("+:=", _make_compound_assign_wire("+"), T.ANY, T.ANY, "~>>"),
        "subAssign": _proc("-:=", _make_compound_assign_wire("-"), T.ANY, T.ANY, "~>>"),
        "mulAssign": _proc("×:=", _make_compound_assign_wire("×"), T.ANY, T.ANY, "~>>"),
        # Empty list / set
        "emptyList": T.SingletonType(T.ListType(T.EMPTY), ()),
        "emptySet": T.SymbolicType("∅"),
        # Operators & combinators
        "product": _proc("$builtin.product", _wire_product),
        "specifyType": _proc("$builtin.specifyType", _wire_specify_type),
        "PartialProcedure": _proc("=>", _make_arrow_wire("=>")),
        "TotalProcedure": _proc("=>>", _make_arrow_wire("=>>")),
        "EmbedProcedure": _proc("<=>>", _make_arrow_wire("<=>>")),
        "IsoProcedure": _proc("<<=>>", _make_arrow_wire("<<=>>")),
        "PartialAction": _proc("~>", _make_arrow_wire("~>")),
        "TotalAction": _proc("~>>", _make_arrow_wire("~>>")),
        "EvilPartialProcedure": _proc("🕱=>", _make_arrow_wire("🕱=>")),
        "EvilTotalProcedure": _proc("🕱=>>", _make_arrow_wire("🕱=>>")),
        "EvilPartialAction": _proc("🕱~>", _make_arrow_wire("🕱~>")),
        "EvilTotalAction": _proc("🕱~>>", _make_arrow_wire("🕱~>>")),
        "embedRev": _proc("⁻¹", _wire_embed_rev),
        "pipe": _proc("|", _wire_pipe),
        "addOrCombine": _proc("+", _wire_add_or_combine),
        "fallbackCombine": _proc("~", _wire_fallback_combine),
        "subtract": _proc("-", _wire_subtract),
        "multiply": _proc("×", _wire_multiply),
        "divide": _proc("/", _wire_divide),
        "exponent": _proc("^", _wire_exponent),
        "approxAddSub": _proc("+'/-'", _wire_approx_add_sub),
        "approxMulDiv": _proc("×'/'", _wire_approx_mul_div),
        # Scientific Wombat (`wlib/sciw.wh`) operators & elementary math
        "sciwAddSub": _proc("sciw+/-", _wire_sciw_add_sub),
        "sciwMulDiv": _proc("sciw*/", _wire_sciw_mul_div),
        "sciwNeg": _proc("sciwNeg", _wire_sciw_neg),
        "sciwPow": _proc("sciw^", _wire_sciw_pow),
        "mathPi": T.make_float64_singleton(math.pi),
        "mathE": T.make_float64_singleton(math.e),
        "mathSqrt": _proc("sqrt", _make_unary_math_wire("sqrt", math.sqrt)),
        "mathSin": _proc("sin", _make_unary_math_wire("sin", math.sin)),
        "mathCos": _proc("cos", _make_unary_math_wire("cos", math.cos)),
        "mathTan": _proc("tan", _make_unary_math_wire("tan", math.tan)),
        "mathExp": _proc("exp", _make_unary_math_wire("exp", math.exp)),
        "mathLog": _proc("log", _make_unary_math_wire("log", math.log)),
        "mathAbs": _proc("abs", _make_unary_math_wire("abs", abs, preserve_exact_abs=True)),
        "mathAtan2": _proc("atan2", _wire_math_atan2),
        # Vectors, Matrices & Tensors (`wlib/spec/linalg.wh`, `sciw.wh`)
        "Tensor": T.TypeValueType(T.TENSOR),
        "Matrix": T.TypeValueType(T.MATRIX),
        "vec": _proc("vec", _wire_vec_ctor("up")),
        "covec": _proc("covec", _wire_vec_ctor("down")),
        "mat": _proc("mat", _wire_mat_ctor),
        "eye": _proc("eye", _wire_eye),
        "zeros": _proc("zeros", _wire_zeros),
        "tensor": _proc("tensor", _wire_tensor_ctor),
        "linearSolve": _proc("\\", _wire_linear_solve),
        "transpose": _proc("transpose", _wire_transpose),
        "trace": _proc("trace", _wire_trace),
        "det": _proc("det", _wire_det),
        "inv": _proc("inv", _wire_inv),
        "dot": _proc("dot", _wire_dot),
        "norm": _proc("norm", _wire_norm),
        "tensorOuter": _proc("⊗", _wire_tensor_outer),
        "contract": _proc("contract", _wire_contract),
        "raiseIdx": _proc("raiseIdx", _make_raise_lower_wire("up")),
        "lowerIdx": _proc("lowerIdx", _make_raise_lower_wire("down")),
        "einsum": _proc("einsum", _wire_einsum),
        "isSymmetric": _proc("isSymmetric", _make_symmetry_wire(False)),
        "isAntisymmetric": _proc("isAntisymmetric", _make_symmetry_wire(True)),
        # Geometric Algebra Cl(p, q, r) & Matrix/Tensor <-> GA Bridge
        "Multivector": T.TypeValueType(T.MULTIVECTOR),
        "Cl": _proc("Cl", _wire_cl_ctor),
        "ClC": _proc("ClC", _wire_clc_ctor),
        "Cl11_1": T.TypeValueType(T.CliffordAlgType(GA.CL11_1, exact=True)),
        "im": T.ExactComplexValueType(GA.CFRAC_I),
        "VGA2": T.TypeValueType(T.CliffordAlgType(GA.VGA2)),
        "VGA3": T.TypeValueType(T.CliffordAlgType(GA.VGA3)),
        "STA": T.TypeValueType(T.CliffordAlgType(GA.STA)),
        "PGA2": T.TypeValueType(T.CliffordAlgType(GA.PGA2)),
        "PGA3": T.TypeValueType(T.CliffordAlgType(GA.PGA3)),
        "CGA3": T.TypeValueType(T.CliffordAlgType(GA.CGA3)),
        "comm": _proc("comm", _wire_comm),
        "anticomm": _proc("anticomm", _wire_anticomm),
        "conj": _proc("conj", _wire_conj),
        "isZero": _proc("isZero", _wire_is_zero),
        "wittPair": _proc("wittPair", _wire_witt_pair),
        "eigenval": _proc("eigenval", _wire_eigenval),
        "spinorBasis": _proc("spinorBasis", _wire_spinor_basis),
        "brauerWeylOuter": _proc("brauerWeylOuter", _wire_brauer_weyl_outer),
        "allCommute": _proc("allCommute", _wire_all_commute),
        "listMap": _proc("map", _wire_list_map),
        "listFilter": _proc("filter", _wire_list_filter),
        "listSum": _proc("sum", _wire_list_sum),
        "listAllTrue": _proc("allTrue", _wire_list_all_true),
        "listRange": _proc("range", _wire_range),
        "listConcat": _proc("concat", _wire_list_concat),
        "BosonicString": _proc("BosonicString", _wire_bosonic_string),
        "Virasoro": _proc("Virasoro", _wire_virasoro),
        "applyVac": _proc("applyVac", _wire_apply_vac),
        "applyHW": _proc("applyHW", _wire_apply_hw),
        "vev": _proc("vev", _wire_vev),
        "gradeBladesSub": _proc("gradeBladesSub", _wire_grade_blades_sub),
        "aCartan": _proc("aCartan", _wire_a_cartan),
        "aRoots": _proc("aRoots", _wire_a_roots),
        # STA-Octonion (Lasenby) & E7 Three-Generations (Baez)
        "STAC": T.TypeValueType(T.CliffordAlgType(WOE.STA_EXACT, exact=True)),
        "staOctBasis": T.SingletonType(
            T.ListType(T.MULTIVECTOR),
            tuple(T.ExactMultivectorValueType(WOE.STA_EXACT, b) for b in WOE.STA_OCT_BASIS),
        ),
        "octMul": _proc("octMul", _wire_oct_mul),
        "octConj": _proc("octConj", _wire_oct_conj),
        "diracJ0": _proc("diracJ0", _wire_dirac_j0),
        "octAssoc": _proc("octAssoc", _wire_oct_assoc),
        "octFanoTriples": T.SingletonType(
            T.ListType(T.ANY),
            tuple(
                T.TupleType((
                    T.make_number_singleton(i, T.NAT),
                    T.make_number_singleton(j, T.NAT),
                    T.make_number_singleton(k, T.NAT),
                ))
                for (i, j, k) in WOE.fano_triples()
            ),
        ),
        "octG2Derivations": _mats7_to_wlist(WOE._G2_MATS),
        "octSU3Derivations": _mats7_to_wlist(WOE._SU3_MATS),
        "octG2Closed": T.SingletonType(T.BOOL, WOE.verify_lie_closure_7x7(WOE._G2_MATS)),
        "octSU3Closed": T.SingletonType(T.BOOL, WOE.verify_lie_closure_7x7(WOE._SU3_MATS)),
        "e7Roots": _proc("e7Roots", _wire_e7_roots),
        "e7Cartan": _proc("e7Cartan", _wire_e7_cartan),
        "e7BranchSU8": _proc("e7BranchSU8", _wire_e7_branch_su8),
        "e7Branch3Gen": _proc("e7Branch3Gen", _wire_e7_branch_3gen),
        "gaWedge": _proc("∧", _make_ga_chain_wire("∧", GA.ga_wedge)),
        "gaVee": _proc("∨", _make_ga_chain_wire("∨", GA.ga_vee)),
        "gaLContract": _proc("⌋", _make_ga_binary_wire("⌋", GA.ga_lcontract)),
        "gaRContract": _proc("⌊", _make_ga_binary_wire("⌊", GA.ga_rcontract)),
        "gaSandwich": _proc(">>>", _make_ga_binary_wire(">>>", GA.ga_sandwich)),
        "gaReverse": _proc("reverse", _make_ga_unary_wire("reverse", GA.ga_reverse)),
        "gaInvolute": _proc("involute", _make_ga_unary_wire("involute", GA.ga_involute)),
        "gaCliffordConj": _proc("cliffordConj", _make_ga_unary_wire("cliffordConj", GA.ga_clifford_conj)),
        "gaDual": _proc("dual", _make_ga_unary_wire("dual", GA.ga_dual, takes_sig=True)),
        "gaUndual": _proc("undual", _make_ga_unary_wire("undual", GA.ga_undual, takes_sig=True)),
        "gaScalar": _proc("scalar", _make_ga_unary_wire("scalar", GA.ga_scalar)),
        "gaGrade": _proc("grade", _wire_ga_grade),
        "gaIsEven": _proc("isEven", _wire_ga_is_even),
        "gaIsRotor": _proc("isRotor", _wire_ga_is_rotor),
        "toVec": _proc("toVec", _wire_ga_to_vec),
        "fromVec": _proc("fromVec", _wire_ga_from_vec),
        "outermorphism": _proc("outermorphism", _wire_outermorphism),
        "toMatrix": _proc("toMatrix", _wire_ga_to_matrix),
        "fromMatrix": _proc("fromMatrix", _wire_ga_from_matrix),
        "toLeftMatrix": _proc("toLeftMatrix", _wire_ga_to_left_matrix),
        "multivectorToTensor": _proc("multivectorToTensor", _wire_mv_to_tensor),
        "tensorToMultivector": _proc("tensorToMultivector", _wire_tensor_to_mv),
        # Torsors (Point, Disp, TempC, Epoch) & Multiplicative SI Dimensional Units
        "PointType": T.TypeValueType(T.POINT),
        "QuantityType": T.TypeValueType(T.QUANTITY),
        "Point": _proc("Point", _wire_point_ctor),
        "Disp": _proc("Disp", _wire_vec_ctor("up")),
        "affineComb": _proc("affineComb", _wire_affine_comb),
        "lerp": _proc("lerp", _wire_lerp),
        "toPGA": _proc("toPGA", _wire_to_pga),
        "fromPGA": _proc("fromPGA", _wire_from_pga),
        "TempC": _proc("TempC", _make_affine_scalar_ctor("TempC", T.DIM_TEMP)),
        "toKelvin": _proc("toKelvin", _wire_to_kelvin),
        "Epoch": _proc("Epoch", _make_affine_scalar_ctor("Epoch", T.DIM_TIME)),
        "valueIn": _proc("valueIn", _wire_value_in),
        "unitM": T.QuantityValueType(T.DIM_LENGTH, 1.0),
        "unitKg": T.QuantityValueType(T.DIM_MASS, 1.0),
        "unitS": T.QuantityValueType(T.DIM_TIME, 1.0),
        "unitA": T.QuantityValueType(T.DIM_CURRENT, 1.0),
        "unitK": T.QuantityValueType(T.DIM_TEMP, 1.0),
        "unitMol": T.QuantityValueType(T.DIM_AMOUNT, 1.0),
        "unitCd": T.QuantityValueType(T.DIM_LUM, 1.0),
        "SubsetType": _proc("//", _wire_subset_type),
        "unionInfix": _proc("∪", _wire_union_infix),
        "intersectionInfix": _proc("∩", _wire_inter_infix),
        "At": _proc("@", _wire_at),
        "NewType": _proc("NewType", _wire_new_type),
        "isEqual": _proc("isEqual", _wire_is_equal),
        "convertsTo": _proc("convertsTo", _wire_converts_to),
        "implementedBy": _proc("implementedBy", _wire_implemented_by),
        "fastOverride": _proc("fastOverride", _wire_fast_override),
        "fastConvert": _proc("fastConvert", _wire_fast_convert),
        "nTuple": _proc(",", _wire_identity_tuple),
        "oneTuple": _proc(",_", _wire_one_tuple),
        "listOperator": _proc("[...]", _wire_list_literal),
        "prependList": _proc("[h|t]", _wire_list_cons),
        "namedValue": _proc("->", _wire_named_value),
        "DisjointUnion": _proc("DisjointUnion", _wire_disjoint_union),
        "compareChainLeftOrFail": _proc("cmpFail", _make_compare_wire("fail")),
        "compareChainBool": _proc("cmpBool", _make_compare_wire("bool")),
        "compareChainProp": _proc("cmpProp", _make_compare_wire("prop")),
        # Phase 0 Self-Hosting Standard Library (`wlib/std/{string,list,map,io}.wh`)
        "Map": T.TypeConstructorType(
            "Map",
            lambda arg: T.MapType(arg.members[0], arg.members[1])
            if isinstance(arg, T.TupleType) and len(arg.members) == 2
            else T.MapType(arg, T.ANY),
        ),
        "emptyMap": T.MapValueType(T.EMPTY, T.EMPTY, ()),
        "mapFromList": _proc("mapFromList", _wire_map_from_list, T.ANY, T.ANY, "=>>"),
        "FinSet": T.TypeConstructorType("FinSet", lambda elem: T.FinSetType(elem)),
        "emptyFinSet": T.FinSetValueType(T.EMPTY, ()),
        "finSetFromList": _proc("finSetFromList", _wire_finset_from_list, T.ANY, T.ANY, "=>>"),
        "strLen": _proc("strLen", _wire_std_str_unary("strLen"), T.STRING, T.NAT, "=>>"),
        "strTrim": _proc("strTrim", _wire_std_str_unary("strTrim"), T.STRING, T.STRING, "=>>"),
        "charCode": _proc("charCode", _wire_std_str_unary("charCode"), T.STRING, T.NAT, "=>"),
        "fromCharCode": _proc("fromCharCode", _wire_std_str_unary("fromCharCode"), T.NAT, T.STRING, "=>"),
        "toString": _proc("toString", _wire_std_str_unary("toString"), T.ANY, T.STRING, "=>>"),
        "parseNat": _proc("parseNat", _wire_std_str_unary("parseNat"), T.STRING, T.NAT, "=>"),
        "parseInt": _proc("parseInt", _wire_std_str_unary("parseInt"), T.STRING, T.INT, "=>"),
        "parseRat": _proc("parseRat", _wire_std_str_unary("parseRat"), T.STRING, T.RATIONAL, "=>"),
        "charAt": _proc("charAt", _wire_std_str_nary("charAt"), T.ANY, T.STRING, "=>"),
        "strSlice": _proc("strSlice", _wire_std_str_nary("strSlice"), T.ANY, T.STRING, "=>>"),
        "startsWith": _proc("startsWith", _wire_std_str_nary("startsWith"), T.ANY, T.BOOL, "=>>"),
        "endsWith": _proc("endsWith", _wire_std_str_nary("endsWith"), T.ANY, T.BOOL, "=>>"),
        "strContains": _proc("strContains", _wire_std_str_nary("strContains"), T.ANY, T.BOOL, "=>>"),
        "indexOf": _proc("indexOf", _wire_std_str_nary("indexOf"), T.ANY, T.INT, "=>>"),
        "strSplit": _proc("strSplit", _wire_std_str_nary("strSplit"), T.ANY, T.ListType(T.STRING), "=>>"),
        "strJoin": _proc("strJoin", _wire_std_str_nary("strJoin"), T.ANY, T.STRING, "=>>"),
        "strReplace": _proc("strReplace", _wire_std_str_nary("strReplace"), T.ANY, T.STRING, "=>>"),
        "regexMatchAt": _proc("regexMatchAt", _wire_std_str_nary("regexMatchAt"), T.ANY, T.STRING, "=>"),
        "regexMatchFull": _proc("regexMatchFull", _wire_std_str_nary("regexMatchFull"), T.ANY, T.ANY, "=>"),
        "listAppend": _proc("listAppend", _wire_std_list_extra("listAppend"), T.ANY, T.ANY, "=>>"),
        "listReverse": _proc("listReverse", _wire_std_list_extra("listReverse"), T.ANY, T.ANY, "=>>"),
        "listSlice": _proc("listSlice", _wire_std_list_extra("listSlice"), T.ANY, T.ANY, "=>>"),
        "listZip": _proc("listZip", _wire_std_list_extra("listZip"), T.ANY, T.ANY, "=>>"),
        "listContains": _proc("listContains", _wire_std_list_extra("listContains"), T.ANY, T.BOOL, "=>>"),
        "pathDirname": _proc("pathDirname", _wire_std_str_unary("pathDirname"), T.STRING, T.STRING, "=>>"),
        "pathJoin": _proc("pathJoin", _wire_std_str_nary("pathJoin"), T.ANY, T.STRING, "=>>"),
        "readFile": _proc("readFile", _wire_io_action("readFile"), T.STRING, T.STRING, "~>"),
        "writeFile": _proc("writeFile", _wire_io_action("writeFile"), T.ANY, T.UNIT, "~>"),
        "fileExists": _proc("fileExists", _wire_io_action("fileExists"), T.STRING, T.BOOL, "~>>"),
        "pathAbs": _proc("pathAbs", _wire_io_action("pathAbs"), T.STRING, T.STRING, "~>>"),
        "print": _proc("print", _wire_io_action("print"), T.ANY, T.UNIT, "~>>"),
        "eprint": _proc("eprint", _wire_io_action("eprint"), T.ANY, T.UNIT, "~>>"),
        "cliArgs": _proc("cliArgs", _wire_io_action("cliArgs"), T.UNIT, T.ListType(T.STRING), "~>>"),
        "runCmd": _proc("runCmd", _wire_io_action("runCmd"), T.ListType(T.STRING), T.INT, "~>"),
    }
    return T.NamespaceType("$builtin", entries)


BUILTIN_NS = build_builtin_namespace()


def make_initial_env(eng: E.Engine, scope: Optional[E.Scope] = None) -> Dict[str, E.Cell]:
    sc = scope or eng.root_scope
    return {
        "$builtin": eng.new_cell("$builtin", BUILTIN_NS, sc),
        "$Top": eng.new_cell("$Top", T.TypeValueType(T.TOP_PROP), sc),
        "$Bottom": eng.new_cell("$Bottom", T.TypeValueType(T.BOTTOM_PROP), sc),
        "Class": eng.new_cell("Class", T.TypeValueType(T.CLASS), sc),
    }


# ---------------------------------------------------------------------------
# High-Level Compilation & Execution API
# ---------------------------------------------------------------------------

@dataclass
class RunResult:
    engine: E.Engine
    scope: E.Scope
    env: Dict[str, E.Cell]
    result_cell: E.Cell

    @property
    def result_type(self) -> T.WType:
        return self.engine.read(self.result_cell, self.scope)

    @property
    def failed(self) -> bool:
        return self.scope.is_failed()

    def get(self, name: str) -> T.WType:
        c = self.env.get(name)
        if c is None:
            raise KeyError(f"Identifier '{name}' not in environment")
        return self.engine.read(c, self.scope)


def compile_and_run_ast(root: A.AstClosure, trace: bool = False) -> RunResult:
    """Compile and run a parsed Wombat4 file AST outer-inwards to quiescence."""
    eng = E.Engine(trace_enabled=trace)
    env = make_initial_env(eng, eng.root_scope)
    res_cell = eng.new_cell("file_result")
    E.compile_expr(root.expr, env, eng, eng.root_scope, res_cell)
    eng.run()
    return RunResult(engine=eng, scope=eng.root_scope, env=env, result_cell=res_cell)


def compile_and_run_file(path: str, trace: bool = False) -> RunResult:
    ast = compiler.parse_file(path)
    return compile_and_run_ast(ast, trace=trace)


def compile_and_run_source(code: str, include_wombat_wh: bool = True, trace: bool = False) -> RunResult:
    wombat_wh = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "wlib", "wombat.wh"))
    prefix = f"%/include {wombat_wh}\n" if include_wombat_wh else ""
    with tempfile.NamedTemporaryFile("w", suffix=".w", delete=False, encoding="utf-8") as tf:
        tf.write(prefix + code)
        tmp_path = tf.name
    try:
        return compile_and_run_file(tmp_path, trace=trace)
    finally:
        os.unlink(tmp_path)


def invoke_proc(
    run: RunResult,
    proc_name_or_type: Any,
    in_type: T.WType = T.ANY,
    out_type: T.WType = T.ANY,
    reversed_dir: bool = False,
) -> Tuple[T.WType, T.WType, bool, E.Scope]:
    """Invoke a compiled Wombat procedure with initial `(in_type, out_type)` lattice cells!

    Returns `(narrowed_in, narrowed_out, failed, call_scope)`:
      - Compile-time check: pass abstract `in_type=T.NAT, out_type=T.ANY`.
      - Forward execution:  pass `in_type=T.SingletonType(T.NAT, 5), out_type=T.ANY`.
      - Backward execution: pass `in_type=T.NAT, out_type=T.SingletonType(T.NAT, 120)`
                            (or `reversed_dir=True` with swapped args).
    """
    proc_t = run.get(proc_name_or_type) if isinstance(proc_name_or_type, str) else proc_name_or_type
    call_scope = run.engine.new_scope(run.scope, name=f"call({proc_name_or_type})")
    in_c = run.engine.new_cell("call_in", in_type, call_scope)
    out_c = run.engine.new_cell("call_out", out_type, call_scope)
    E.wire_call_known(run.engine, call_scope, proc_t, in_c, out_c, reversed_dir=reversed_dir)
    run.engine.run()
    # Transactional commit: if the action/procedure succeeded, commit store mutations
    # and TimeOrder trace into `run.scope`; if it failed, leave `run.scope` untouched!
    if not call_scope.is_failed():
        if call_scope.store:
            run.scope.store.update(call_scope.store)
        if call_scope.slot_gen:
            run.scope.slot_gen.update(call_scope.slot_gen)
        if call_scope.owner_refs:
            for oid, refs in call_scope.owner_refs.items():
                dst_list = run.scope.owner_refs.setdefault(oid, [])
                for rid in refs:
                    if rid not in dst_list:
                        dst_list.append(rid)
        if call_scope.action_trace:
            run.scope.action_trace.extend(call_scope.action_trace)
            call_scope.action_trace.clear()
    return (
        run.engine.read(in_c, call_scope),
        run.engine.read(out_c, call_scope),
        call_scope.is_failed(),
        call_scope,
    )
