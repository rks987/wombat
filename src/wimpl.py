# wimpl.py -- Rigid NewType Multi-Implementation Registry, Runtime Dispatch & Adaptive Migration
#
# Implements Appendix A & C of `docs/techSpec.typ`:
#   - `implementedBy`: registers multiple independent models (direct or quotient)
#     for a rigid `NewType` (zero orphan conflict because Mod(Spec) is contractible).
#   - `fastOverride`: registers a verified 🕱-discharged fast kernel on a specific
#     representation for an abstract spec-derived operation (e.g. `binAddFast`
#     overriding `Nat.addNat` on `NatBinary`).
#   - `fastConvert`: registers a verified Spec-homomorphism converter between two
#     representations (e.g. `binToUnary : NatBinary -> NatUnary`).
#   - `TaggedImplValue`: runtime tagged header `(abstract_type, rep_id, payload)`
#     with abstract `$TypeOf` (never leaks `rep_id`), cross-rep binary dispatch,
#     canonical Spec-iso fallback conversion, and amortized adaptive migration.

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Sequence, Tuple

import wtype as T
import wengine as E


@dataclass
class ImplRecord:
    """A registered concrete implementation of a rigid NewType."""
    abstract_type: T.WType
    rep_id: str
    carrier_type: T.WType
    model: T.WType
    is_quotient: bool = False
    overrides: Dict[str, T.ProcValueType] = field(default_factory=dict)


@dataclass(frozen=True)
class ConverterRecord:
    """A registered verified `fastConvert` homomorphism from `src_rep` to `dst_rep`."""
    src_rep: str
    dst_rep: str
    proc: T.ProcValueType
    hom_proof: Any = None


@dataclass
class TaggedImplValue:
    """Runtime dynamic value for a rigid NewType (Appendix C.3 tagged header).

    `$TypeOf` inspects ONLY `abstract_type` — never `rep_id`.
    """
    abstract_type: T.WType
    rep_id: str
    payload: T.WType
    excess_slow_work: int = 0
    migrations: int = 0

    def display(self) -> str:
        return f"Tagged({self.abstract_type.display()}@{self.rep_id}: {self.payload.display()})"


@dataclass(frozen=True)
class DispatchInfo:
    """Diagnostic record describing how a multi-impl operation was dispatched."""
    op_name: str
    chosen_rep: str
    used_fast_override: bool
    conversions_performed: int
    migrated_reps: Tuple[str, ...] = ()


class ImplRegistry:
    """Per-Engine registry of NewType implementations, fastOverrides, and fastConverters."""

    def __init__(self, migration_threshold: int = 3) -> None:
        self.migration_threshold = migration_threshold
        # abstract_type -> {rep_id: ImplRecord}
        self.impls: Dict[T.WType, Dict[str, ImplRecord]] = {}
        # (src_rep, dst_rep) -> ConverterRecord
        self.converters: Dict[Tuple[str, str], ConverterRecord] = {}
        # Pending overrides registered before/after carrier matching
        self.all_overrides: List[Tuple[str, T.ProcValueType, Any]] = []

    def _type_key(self, t: T.WType) -> T.WType:
        return t.target if isinstance(t, T.TypeValueType) else t

    def register_impl(
        self,
        abstract_type: T.WType,
        rep_id: str,
        model: T.WType,
        is_quotient: bool = False,
    ) -> ImplRecord:
        akey = self._type_key(abstract_type)
        carrier = self._extract_carrier(model, is_quotient)
        rec = ImplRecord(
            abstract_type=akey,
            rep_id=rep_id,
            carrier_type=carrier,
            model=model,
            is_quotient=is_quotient,
        )
        bucket = self.impls.setdefault(akey, {})
        bucket[rep_id] = rec
        # Match any previously registered fastOverrides whose domain matches this carrier
        for op_name, kernel, _ in self.all_overrides:
            if self._kernel_matches_carrier(kernel, carrier):
                rec.overrides[op_name] = kernel
        return rec

    def _extract_carrier(self, model: T.WType, is_quotient: bool) -> T.WType:
        if is_quotient and isinstance(model, T.TupleType) and model.members:
            first = model.members[0]
            return first.target if isinstance(first, T.TypeValueType) else first
        if isinstance(model, T.StructureValueType):
            # Look for base_field (e.g. `Nat` in NatSpec, `C` in ComplexSpec) or first TypeValueType field
            bf = model.struct_type.base_field
            if bf is not None:
                fv = model.get_field(bf)
                if isinstance(fv, T.TypeValueType):
                    return fv.target
            for _, fv in model.values:
                if isinstance(fv, T.TypeValueType):
                    return fv.target
        if isinstance(model, T.StructureType):
            bf = model.base_field
            if bf is not None:
                fv = model.get_field(bf)
                if isinstance(fv, T.TypeValueType):
                    return fv.target
        return model

    def _kernel_matches_carrier(self, kernel: T.ProcValueType, carrier: T.WType) -> bool:
        dom = kernel.arrow.domain
        if dom == carrier:
            return True
        if isinstance(dom, T.TupleType) and any(m == carrier for m in dom.members):
            return True
        # Also check structural match on DisjointUnion variants if carrier is DisjointUnionType
        if isinstance(carrier, T.DisjointUnionType):
            if isinstance(dom, T.DisjointUnionType) and dom.variants == carrier.variants:
                return True
            if isinstance(dom, T.TupleType) and any(
                isinstance(m, T.DisjointUnionType) and m.variants == carrier.variants for m in dom.members
            ):
                return True
        return False

    def register_fast_override(
        self,
        kernel: T.ProcValueType,
        op_name: str,
        proof: Any = None,
    ) -> Optional[ImplRecord]:
        clean_op = op_name.lstrip(".")
        self.all_overrides.append((clean_op, kernel, proof))
        matched: Optional[ImplRecord] = None
        for bucket in self.impls.values():
            for rec in bucket.values():
                if self._kernel_matches_carrier(kernel, rec.carrier_type):
                    rec.overrides[clean_op] = kernel
                    matched = rec
        return matched

    def register_fast_convert(
        self,
        proc: T.ProcValueType,
        src_rep: str,
        dst_rep: str,
        hom_proof: Any = None,
    ) -> ConverterRecord:
        rec = ConverterRecord(src_rep=src_rep, dst_rep=dst_rep, proc=proc, hom_proof=hom_proof)
        self.converters[(src_rep, dst_rep)] = rec
        return rec

    def get_impls(self, abstract_type: T.WType) -> Dict[str, ImplRecord]:
        return dict(self.impls.get(self._type_key(abstract_type), {}))

    def get_impl(self, abstract_type: T.WType, rep_id: str) -> Optional[ImplRecord]:
        return self.impls.get(self._type_key(abstract_type), {}).get(rep_id)

    # --- Abstract reflection (`$TypeOf`) ---

    @staticmethod
    def abstract_typeof(val: Any) -> T.WType:
        """`$TypeOf`: reveals ONLY the abstract NewType, NEVER the concrete `rep_id`."""
        if isinstance(val, TaggedImplValue):
            return val.abstract_type
        if isinstance(val, T.SingletonType):
            return val.base
        if isinstance(val, T.StructureValueType):
            return val.struct_type
        if isinstance(val, T.WType):
            return val
        return T.ANY

    # --- Conversion between representations of a rigid NewType ---

    def _run_proc(
        self,
        eng: E.Engine,
        scope: E.Scope,
        proc: T.WType,
        arg_val: T.WType,
        reversed_dir: bool = False,
    ) -> Optional[T.WType]:
        call_sc = eng.new_scope(scope, name="impl_call")
        in_c = eng.new_cell("impl_in", arg_val, call_sc)
        out_c = eng.new_cell("impl_out", T.ANY, call_sc)
        E.wire_call_known(eng, call_sc, proc, in_c, out_c, reversed_dir=reversed_dir)
        eng.run_only(call_sc)
        if call_sc.is_failed():
            return None
        return eng.read(out_c, call_sc)

    def convert_payload(
        self,
        abstract_type: T.WType,
        src_rep: str,
        dst_rep: str,
        payload: T.WType,
        eng: E.Engine,
        scope: E.Scope,
    ) -> T.WType:
        """Convert `payload` from `src_rep` to `dst_rep`:
          1. Identity if `src_rep == dst_rep`.
          2. Registered verified `fastConvert` homomorphism if available.
          3. Canonical Spec-induced unique isomorphism fallback (e.g. NatSpec zero/succ fold!).
        """
        if src_rep == dst_rep:
            return payload

        # 1. Fast converter table lookup
        conv = self.converters.get((src_rep, dst_rep))
        if conv is not None:
            res = self._run_proc(eng, scope, conv.proc, payload)
            if res is not None and res is not T.ANY:
                return res

        # 2. Canonical Spec isomorphism fallback (for NatSpec models: peel src.succ⁻¹, rebuild with dst.succ!)
        src_rec = self.get_impl(abstract_type, src_rep)
        dst_rec = self.get_impl(abstract_type, dst_rep)
        if src_rec is None or dst_rec is None:
            raise ValueError(f"Unknown implementation(s) for {abstract_type.display()}: {src_rep} -> {dst_rep}")

        if isinstance(src_rec.model, T.StructureValueType) and isinstance(dst_rec.model, T.StructureValueType):
            s_zero = src_rec.model.get_field("zero")
            s_succ = src_rec.model.get_field("succ")
            d_zero = dst_rec.model.get_field("zero")
            d_succ = dst_rec.model.get_field("succ")
            if s_zero is not None and s_succ is not None and d_zero is not None and d_succ is not None:
                # Count steps via backwards `s_succ⁻¹` down to `s_zero`, then fold forward with `d_succ`!
                steps = 0
                cur = payload
                while cur != s_zero:
                    prev = self._run_proc(eng, scope, s_succ, cur, reversed_dir=True)
                    if prev is None or prev is T.ANY:
                        raise ValueError(f"Canonical NatSpec iso failed to invert succ on {cur.display()}")
                    cur = prev
                    steps += 1
                    if steps > 10000:
                        raise ValueError("Canonical NatSpec conversion exceeded step limit")
                out = d_zero
                for _ in range(steps):
                    nxt = self._run_proc(eng, scope, d_succ, out, reversed_dir=False)
                    if nxt is None or nxt is T.ANY:
                        raise ValueError("Canonical NatSpec iso failed on target succ")
                    out = nxt
                return out

        raise ValueError(f"No converter available from {src_rep} to {dst_rep}")

    def convert(
        self,
        val: TaggedImplValue,
        target_rep: str,
        eng: E.Engine,
        scope: E.Scope,
    ) -> TaggedImplValue:
        if val.rep_id == target_rep:
            return val
        new_payload = self.convert_payload(val.abstract_type, val.rep_id, target_rep, val.payload, eng, scope)
        return TaggedImplValue(
            abstract_type=val.abstract_type,
            rep_id=target_rep,
            payload=new_payload,
            excess_slow_work=0,
            migrations=val.migrations,
        )

    # --- Runtime Dispatch & Amortized Adaptive Migration (Appendix C.3) ---

    def dispatch_op(
        self,
        abstract_type: T.WType,
        op_name: str,
        args: Sequence[TaggedImplValue],
        eng: E.Engine,
        scope: E.Scope,
        preferred_rep: Optional[str] = None,
        adaptive: bool = False,
    ) -> Tuple[TaggedImplValue, DispatchInfo]:
        """Dispatch an abstract operation `op_name` over tagged values of `abstract_type`.

        - If `preferred_rep` is pinned (e.g. `{% useImpl NatBinary %}`), convert operands there.
        - If operands have mixed `rep_id`s, pick a rep that has a `fastOverride` for `op_name`
          (if any), converting the mismatched operand(s) via `fastConvert` / canonical Spec iso.
        - If all operands share a slow rep (no `fastOverride`) while another registered rep
          has a `fastOverride`, execute the spec-derived fallback and charge `excess_slow_work`;
          with `adaptive=True`, migrate in-place once `excess_slow_work >= migration_threshold`!
        """
        clean_op = op_name.lstrip(".")
        akey = self._type_key(abstract_type)
        bucket = self.impls.get(akey, {})
        if not bucket:
            raise ValueError(f"No implementations registered for {akey.display()}")

        fast_reps = [rid for rid, r in bucket.items() if clean_op in r.overrides]
        arg_reps = {a.rep_id for a in args}

        # Choose execution rep
        if preferred_rep is not None:
            chosen_rep = preferred_rep
        elif len(arg_reps) == 1:
            only_rep = next(iter(arg_reps))
            chosen_rep = only_rep
        else:
            # Cross-rep call: prefer a rep with a fastOverride, else first arg's rep
            chosen_rep = fast_reps[0] if fast_reps else args[0].rep_id

        # Adaptive migration check (ski-rental hysteresis): if running on a slow rep while
        # a fast rep exists and any operand has already crossed the threshold, migrate it now!
        migrated: List[str] = []
        if adaptive and preferred_rep is None and fast_reps and chosen_rep not in fast_reps:
            target_fast = fast_reps[0]
            if any(a.excess_slow_work >= self.migration_threshold for a in args):
                for a in args:
                    if a.rep_id != target_fast:
                        a.payload = self.convert_payload(akey, a.rep_id, target_fast, a.payload, eng, scope)
                        a.rep_id = target_fast
                        a.excess_slow_work = 0
                        a.migrations += 1
                        migrated.append(target_fast)
                chosen_rep = target_fast

        # Convert operands to `chosen_rep` as needed
        conversions = 0
        payloads: List[T.WType] = []
        for a in args:
            if a.rep_id == chosen_rep:
                payloads.append(a.payload)
            else:
                payloads.append(self.convert_payload(akey, a.rep_id, chosen_rep, a.payload, eng, scope))
                conversions += 1

        rec = bucket[chosen_rep]
        arg_bundle = payloads[0] if len(payloads) == 1 else T.make_tuple_type(payloads)

        # Fast path: registered `fastOverride` kernel on `chosen_rep`!
        if clean_op in rec.overrides:
            res_payload = self._run_proc(eng, scope, rec.overrides[clean_op], arg_bundle)
            if res_payload is None or res_payload is T.ANY:
                raise ValueError(f"fastOverride '{clean_op}' on {chosen_rep} failed")
            return (
                TaggedImplValue(abstract_type=akey, rep_id=chosen_rep, payload=res_payload),
                DispatchInfo(
                    op_name=clean_op,
                    chosen_rep=chosen_rep,
                    used_fast_override=True,
                    conversions_performed=conversions,
                    migrated_reps=tuple(migrated),
                ),
            )

        # Slow path: spec-derived implementation (e.g. NatSpec zero/succ addition)
        res_payload = self._run_spec_fallback(akey, rec, clean_op, payloads, eng, scope)
        if fast_reps:
            for a in args:
                a.excess_slow_work += 1
        return (
            TaggedImplValue(abstract_type=akey, rep_id=chosen_rep, payload=res_payload),
            DispatchInfo(
                op_name=clean_op,
                chosen_rep=chosen_rep,
                used_fast_override=False,
                conversions_performed=conversions,
                migrated_reps=tuple(migrated),
            ),
        )

    def _run_spec_fallback(
        self,
        akey: T.WType,
        rec: ImplRecord,
        op_name: str,
        payloads: List[T.WType],
        eng: E.Engine,
        scope: E.Scope,
    ) -> T.WType:
        """Fallback execution of a spec-derived op directly via the model's primitives."""
        if isinstance(rec.model, T.StructureValueType):
            # Direct model field (e.g. `add`, `mul`, `succ`)
            direct = rec.model.get_field(op_name)
            if isinstance(direct, T.ProcValueType):
                arg_bundle = payloads[0] if len(payloads) == 1 else T.make_tuple_type(payloads)
                out = self._run_proc(eng, scope, direct, arg_bundle)
                if out is not None and out is not T.ANY:
                    return out
            # Derived `addNat` on any NatSpec model via `zero`/`succ` recursion!
            if op_name == "addNat" and len(payloads) == 2:
                m_zero = rec.model.get_field("zero")
                m_succ = rec.model.get_field("succ")
                if m_zero is not None and m_succ is not None:
                    cur, acc = payloads[0], payloads[1]
                    steps = 0
                    while cur != m_zero:
                        prev = self._run_proc(eng, scope, m_succ, cur, reversed_dir=True)
                        if prev is None or prev is T.ANY:
                            raise ValueError(f"Spec fallback addNat failed on {cur.display()}")
                        nxt = self._run_proc(eng, scope, m_succ, acc, reversed_dir=False)
                        if nxt is None or nxt is T.ANY:
                            raise ValueError("Spec fallback addNat failed on succ")
                        cur, acc = prev, nxt
                        steps += 1
                        if steps > 10000:
                            raise ValueError("Spec fallback addNat exceeded step limit")
                    return acc
        raise ValueError(f"No implementation or spec fallback for '{op_name}' on {rec.rep_id}")

    # --- Helpers for constructing concrete model values from Python ints (for testing/CLI) ---

    def nat_from_int(self, rep_id: str, n: int, eng: E.Engine, scope: E.Scope) -> TaggedImplValue:
        rec = self.get_impl(T.NAT, rep_id)
        if rec is None or not isinstance(rec.model, T.StructureValueType):
            raise ValueError(f"No NatSpec model '{rep_id}' registered")
        cur = rec.model.get_field("zero")
        succ = rec.model.get_field("succ")
        assert cur is not None and succ is not None
        for _ in range(n):
            nxt = self._run_proc(eng, scope, succ, cur, reversed_dir=False)
            assert nxt is not None
            cur = nxt
        return TaggedImplValue(abstract_type=T.NAT, rep_id=rep_id, payload=cur)

    def nat_to_int(self, val: TaggedImplValue, eng: E.Engine, scope: E.Scope) -> int:
        rec = self.get_impl(T.NAT, val.rep_id)
        if rec is None or not isinstance(rec.model, T.StructureValueType):
            raise ValueError(f"No NatSpec model '{val.rep_id}' registered")
        zero = rec.model.get_field("zero")
        succ = rec.model.get_field("succ")
        assert zero is not None and succ is not None
        cur = val.payload
        n = 0
        while cur != zero:
            prev = self._run_proc(eng, scope, succ, cur, reversed_dir=True)
            if prev is None or not T.is_singleton(prev):
                raise ValueError(f"nat_to_int failed inverting succ on {cur.display()} (got {prev})")
            cur = prev
            n += 1
            if n > 10000:
                raise ValueError("nat_to_int exceeded step limit")
        return n
