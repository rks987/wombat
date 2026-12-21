# wengine.py -- Outer-Inwards Actor / Propagator Lattice-Narrowing Engine
#
# Architecture:
#   - Every value/variable/subexpression lives in a `Cell` whose type in a
#     `Scope` starts at `ANY` and only ever moves *downward* along the `isa`
#     lattice via `meet` (Intersection).
#   - Every operation/call/constraint is a `Propagator` (actor) wired to its
#     input and output `Cell`s. When it cannot narrow any cell further, it
#     waits (stays subscribed to those cells). When any subscribed cell
#     strictly narrows, the cell sends a wakeup message (enqueues the
#     propagator on the scheduler worklist).
#   - Speculative branches (`+` commutative combine, `~` ordered fallback)
#     run in copy-on-write child `Scope`s so failed branches (`EMPTY`) never
#     corrupt outer cells.
#   - Compilation is outer-inwards: closures initially expose only their
#     signature (`domain -> codomain`) and expand their body on demand when
#     called (with recursion guarded so abstract recursive calls wait rather
#     than diverging).

from __future__ import annotations

from collections import deque
from dataclasses import dataclass, field
from fractions import Fraction
import math
from typing import Any, Callable, Deque, Dict, Iterable, List, Optional, Sequence, Set, Tuple

import wast as A
import wtype as T


# ---------------------------------------------------------------------------
# Cells & Copy-on-Write Scopes
# ---------------------------------------------------------------------------

class Cell:
    """A monotone lattice variable holding a WType (overlayed per Scope)."""

    __slots__ = ("id", "name", "subscribers")

    def __init__(self, cell_id: int, name: str = "") -> None:
        self.id = cell_id
        self.name = name or f"c{cell_id}"
        self.subscribers: List[Propagator] = []

    def subscribe(self, prop: Propagator) -> None:
        if prop not in self.subscribers:
            self.subscribers.append(prop)

    def __repr__(self) -> str:
        return f"Cell({self.name}#{self.id})"


@dataclass(frozen=True)
class StateSnapshot:
    """One TimeOrder-stamped step in an execution behavior (used by TLA+ trace monitor)."""
    time_start: int
    time_end: int
    action: str
    store: Tuple[Tuple[int, str, Any], ...]  # ((ref_id, label, value), ...)

    def as_dict(self) -> Dict[str, Any]:
        """Map human-readable label (or '#ref_id') -> stored value."""
        return {(lbl or f"#{rid}"): val for rid, lbl, val in self.store}


class Scope:
    """Copy-on-write overlay mapping Cells -> narrowed WTypes and Assignable refs -> stored values.

    Child scopes inherit all narrowings and mutable-store values from their ancestor chain
    and isolate speculative narrowings and writes until committed (or rolled back on failure).
    """

    def __init__(self, scope_id: int, parent: Optional[Scope] = None, name: str = "") -> None:
        self.id = scope_id
        self.parent = parent
        self.name = name or f"s{scope_id}"
        self.values: Dict[Cell, T.WType] = {}
        self.store: Dict[int, Any] = {}
        self.slot_gen: Dict[int, int] = {}
        self.owner_refs: Dict[int, List[int]] = {}
        self.local_owner_id: int = parent.local_owner_id if parent is not None else 0
        self.action_trace: List[StateSnapshot] = []
        self.failed: bool = False
        self.fail_reason: str = ""
        self.fail_watchers: List[Propagator] = []
        self.seq_watchers: List[Propagator] = []
        self.propagators: List[Propagator] = []
        self.children: List[Scope] = []
        if parent is not None:
            parent.children.append(self)

    def is_ancestor_of(self, other: Scope) -> bool:
        cur: Optional[Scope] = other
        while cur is not None:
            if cur is self:
                return True
            cur = cur.parent
        return False

    def is_failed(self) -> bool:
        cur: Optional[Scope] = self
        while cur is not None:
            if cur.failed:
                return True
            cur = cur.parent
        return False

    def watch_failure(self, prop: Propagator) -> None:
        if prop not in self.fail_watchers:
            self.fail_watchers.append(prop)

    def has_active_propagators(self) -> bool:
        for p in self.propagators:
            if not p.done:
                return True
        for ch in self.children:
            if not ch.failed and ch.has_active_propagators():
                return True
        return False

    def has_pending_seq(self) -> bool:
        for p in self.propagators:
            if isinstance(p, SeqStepProp) and not p.done:
                return True
        for ch in self.children:
            if not ch.failed and ch.has_pending_seq():
                return True
        return False

    def __repr__(self) -> str:
        st = "FAILED" if self.failed else "ok"
        return f"Scope({self.name}#{self.id},{st})"


# ---------------------------------------------------------------------------
# Propagator Base Class (Actor)
# ---------------------------------------------------------------------------

class Propagator:
    """An actor wired to Cells that monotonically narrows them via `meet`."""

    def __init__(self, prop_id: int, scope: Scope, name: str = "") -> None:
        self.id = prop_id
        self.scope = scope
        self.name = name or type(self).__name__
        self.done: bool = False
        self.queued: bool = False
        scope.propagators.append(self)

    def step(self, eng: Engine) -> None:
        raise NotImplementedError

    def __repr__(self) -> str:
        return f"{self.name}#{self.id}"


# ---------------------------------------------------------------------------
# Closure / Combined / Builtin Runtime Implementations (stored in ProcValueType)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class ClosureImpl:
    """Compiled-outer-inwards Wombat closure waiting for `(in_cell, out_cell)`."""
    node: A.AstClosure
    env: Tuple[Tuple[str, Cell], ...]
    arrow_kind: str
    name: str = "<closure>"
    encapsulated: bool = False

    def env_dict(self) -> Dict[str, Cell]:
        return dict(self.env)


@dataclass(frozen=True)
class BuiltinProcImpl:
    """A Python-backed propagator factory for a `$builtin` procedure."""
    name: str
    # wire(eng, scope, arg_cell, res_cell, reversed_dir) -> None
    wire: Callable[[Engine, Scope, Cell, Cell, bool], None] = field(compare=False, hash=False)


@dataclass(frozen=True)
class CombinedProcImpl:
    """Procedure combination: `mode='+'` (commutative agree) or `mode='~'` (ordered fallback)."""
    left: T.WType
    right: T.WType
    mode: str  # '+' or '~'


@dataclass(frozen=True)
class ReversedProcImpl:
    """Backwards view `f⁻¹` / `f.rev` of a procedure (swaps `in_cell` and `out_cell`)."""
    inner: T.WType


@dataclass(frozen=True)
class ParamDefImpl:
    """Declarative parameterized definition like `` `Total(``Y:Type) = ... `` or `` `Fin(``n:Nat) = ... ``."""
    name: str
    params: Tuple[Tuple[str, Optional[A.AstNode]], ...]
    body: A.AstNode
    env: Tuple[Tuple[str, Cell], ...]

    def env_dict(self) -> Dict[str, Cell]:
        return dict(self.env)


@dataclass(frozen=True)
class StructFieldBound:
    """Helper tag stored in StructureType metadata if needed."""
    name: str


# ---------------------------------------------------------------------------
# Engine / Actor Scheduler
# ---------------------------------------------------------------------------

class Engine:
    """Deterministic actor scheduler driving monotone cell narrowing to quiescence."""

    def __init__(self, trace_enabled: bool = False) -> None:
        self._next_cell_id = 1
        self._next_scope_id = 1
        self._next_prop_id = 1
        self._next_struct_id = 1
        self._next_ref_id = 1
        self._next_owner_id = 1
        self._next_stream_id = 1
        self._time_clock = 0
        self.ref_elem_types: Dict[int, T.WType] = {}
        self.ref_labels: Dict[int, str] = {}
        self.ref_lifetimes: Dict[int, str] = {}
        self.ref_owners: Dict[int, int] = {}
        self.owner_parents: Dict[int, int] = {}
        self.owner_kinds: Dict[int, str] = {}
        self.root_scope = self.new_scope(None, name="root")
        self.queue: Deque[Propagator] = deque()
        self.trace_enabled = trace_enabled
        self.trace: List[str] = []
        self.steps = 0
        self.call_stack_guard: Dict[Tuple[int, int], int] = {}
        self.type_properties: Dict[Tuple[T.WType, str], T.WType] = {}
        self.conversions: List[Tuple[T.WType, T.WType, T.ProcValueType]] = []
        self.io_stdout: List[str] = []
        self.io_stderr: List[str] = []
        self.cli_args: List[str] = []
        self.echo_io: bool = False
        import wimpl as _wimpl
        self.impl_registry: Any = _wimpl.ImplRegistry()

    # --- TimeOrder Clock, Copy-on-Write Heap Store & Behavior Trace ---

    @property
    def time_clock(self) -> int:
        return self._time_clock

    @property
    def state_trace(self) -> List[StateSnapshot]:
        return list(self.root_scope.action_trace)

    def tick_time(self) -> Tuple[int, int]:
        """Allocate distinct `(start, end)` TimeOrder stamps for an executed action."""
        self._time_clock += 1
        t_start = self._time_clock
        self._time_clock += 1
        t_end = self._time_clock
        return t_start, t_end

    def read_store(self, ref_id: int, scope: Scope) -> Any:
        """Read current value of Assignable `ref_id` walking the copy-on-write Scope chain."""
        cur: Optional[Scope] = scope
        while cur is not None:
            if ref_id in cur.store:
                return cur.store[ref_id]
            cur = cur.parent
        return None

    # --- Ownership Tree, Generational Liveness & Lexical Escape Checking ---

    def new_owner(self, kind: str, parent_owner: int = 0) -> int:
        """Allocate a fresh lexical frame (`"local"`) or arena (`"region"`) owner ID."""
        oid = self._next_owner_id
        self._next_owner_id += 1
        self.owner_parents[oid] = parent_owner
        self.owner_kinds[oid] = kind
        return oid

    def owner_outlives(self, outer_owner: int, inner_owner: int) -> bool:
        """Return True iff `outer_owner` lives at least as long as `inner_owner`.

        Owner `0` represents global/heap/static lifetime (outermost).
        """
        if outer_owner == 0:
            return True
        if inner_owner == 0:
            return False
        cur = inner_owner
        while cur != 0:
            if cur == outer_owner:
                return True
            cur = self.owner_parents.get(cur, 0)
        return False

    def get_slot_gen(self, ref_id: int, scope: Scope) -> int:
        """Read current generation counter of slot `ref_id` walking the copy-on-write Scope chain."""
        cur: Optional[Scope] = scope
        while cur is not None:
            if ref_id in cur.slot_gen:
                return cur.slot_gen[ref_id]
            cur = cur.parent
        return 1 if ref_id in self.ref_elem_types else 0

    def is_ref_alive(self, ref: Union[T.AssignableRefType, T.PointerRefType], scope: Scope) -> bool:
        """Return True iff handle `ref`'s generation matches the slot's live generation in `scope`."""
        return self.get_slot_gen(ref.ref_id, scope) == ref.gen

    @staticmethod
    def _iter_contained_refs(val: Any) -> Iterable[T.WType]:
        """Yield all `AssignableRefType`, `PointerRefType`, and `RegionHandleType` reachable in `val`."""
        if isinstance(val, (T.AssignableRefType, T.PointerRefType, T.RegionHandleType)):
            yield val
            return
        if isinstance(val, T.TupleType):
            for m in val.members:
                yield from Engine._iter_contained_refs(m)
            return
        if isinstance(val, T.SingletonType) and isinstance(val.base, T.ListType) and isinstance(val.value, tuple):
            for item in val.value:
                yield from Engine._iter_contained_refs(item)
            return
        if isinstance(val, T.StructureValueType):
            for _, fv in val.fields:
                yield from Engine._iter_contained_refs(fv)
            return

    def check_no_escape_into_owner(self, val: Any, dst_owner: int, scope: Scope, dst_desc: str = "") -> bool:
        """Verify that no `local`/`region` reference inside `val` has shorter lifetime than `dst_owner`."""
        for r in self._iter_contained_refs(val):
            if isinstance(r, (T.AssignableRefType, T.PointerRefType)) and r.owner_id != 0:
                if not self.owner_outlives(r.owner_id, dst_owner):
                    self.fail_scope(
                        scope,
                        f"escape error: cannot store {r.lifetime} reference {r.display()} into longer-lived slot {dst_desc}",
                    )
                    return False
            elif isinstance(r, T.RegionHandleType):
                if not self.owner_outlives(r.region_id, dst_owner):
                    self.fail_scope(
                        scope,
                        f"escape error: cannot store region handle {r.display()} into longer-lived slot {dst_desc}",
                    )
                    return False
        return True

    def check_no_escape_from_owner(self, val: Any, closed_owner: int, scope: Scope) -> bool:
        """Verify that no reference owned by `closed_owner` (or its descendants) escapes in `val`."""
        kind = self.owner_kinds.get(closed_owner, "block")
        for r in self._iter_contained_refs(val):
            if isinstance(r, (T.AssignableRefType, T.PointerRefType)) and r.owner_id != 0:
                if self.owner_outlives(closed_owner, r.owner_id):
                    self.fail_scope(
                        scope,
                        f"escape error: {r.lifetime} reference {r.display()} cannot escape its enclosing {kind}",
                    )
                    return False
            elif isinstance(r, T.RegionHandleType):
                if self.owner_outlives(closed_owner, r.region_id):
                    self.fail_scope(
                        scope,
                        f"escape error: region handle {r.display()} cannot escape its enclosing withRegion block",
                    )
                    return False
        return True

    def read_ref(self, ref: Union[T.AssignableRefType, T.PointerRefType], scope: Scope) -> Any:
        """Generation-checked read of an `Assignable` or `Pointer` handle."""
        if not self.is_ref_alive(ref, scope):
            self.fail_scope(
                scope,
                f"use-after-free: {ref.lifetime} reference {ref.display()} is no longer alive",
            )
            return None
        return self.read_store(ref.ref_id, scope)

    def write_ref(
        self,
        ref: Union[T.AssignableRefType, T.PointerRefType],
        val: Any,
        scope: Scope,
        action_label: str = "",
    ) -> Optional[Any]:
        """Generation-checked and escape-checked write to an `Assignable` or `Pointer` handle."""
        if not self.is_ref_alive(ref, scope):
            self.fail_scope(
                scope,
                f"use-after-free: cannot write to freed {ref.lifetime} reference {ref.display()}",
            )
            return None
        if not self.check_no_escape_into_owner(val, ref.owner_id, scope, ref.display()):
            return None
        return self.write_store(ref.ref_id, val, scope, action_label=action_label)

    def delete_ref(self, ref: Union[T.AssignableRefType, T.PointerRefType], scope: Scope) -> bool:
        """Safely free a heap-allocated handle by bumping its generation counter (transactional)."""
        if ref.lifetime == "static":
            self.fail_scope(scope, f"cannot delete static reference {ref.display()} (program lifetime)")
            return False
        if ref.lifetime == "local":
            self.fail_scope(scope, f"cannot delete local reference {ref.display()} (automatically freed at block exit)")
            return False
        if ref.lifetime == "region":
            self.fail_scope(scope, f"cannot delete region reference {ref.display()} (freed automatically when withRegion exits)")
            return False
        cur_gen = self.get_slot_gen(ref.ref_id, scope)
        if cur_gen != ref.gen:
            self.fail_scope(scope, f"double-delete: heap reference {ref.display()} was already deleted")
            return False
        scope.slot_gen[ref.ref_id] = cur_gen + 1
        t_start, t_end = self.tick_time()
        lbl = self.ref_labels.get(ref.ref_id) or f"#{ref.ref_id}"
        act = f"delete {lbl}"
        snap = StateSnapshot(t_start, t_end, act, self.snapshot_store(scope))
        scope.action_trace.append(snap)
        if self.trace_enabled:
            self.trace.append(f"[{scope.name}@{t_start}..{t_end}] {act}")
        return True

    def close_owner(self, owner_id: int, scope: Scope) -> int:
        """Invalidate all slots owned by `owner_id` (and descendants) in $O(k)$ via generation bump."""
        rids: List[int] = []
        seen: Set[int] = set()
        cur: Optional[Scope] = scope
        while cur is not None:
            for oid, refs in cur.owner_refs.items():
                if self.owner_outlives(owner_id, oid):
                    for rid in refs:
                        if rid not in seen:
                            seen.add(rid)
                            rids.append(rid)
            cur = cur.parent
        for rid in rids:
            scope.slot_gen[rid] = self.get_slot_gen(rid, scope) + 1
        if rids:
            t_start, t_end = self.tick_time()
            kind = self.owner_kinds.get(owner_id, "block")
            act = f"close {kind} #{owner_id} ({len(rids)} slots)"
            snap = StateSnapshot(t_start, t_end, act, self.snapshot_store(scope))
            scope.action_trace.append(snap)
            if self.trace_enabled:
                self.trace.append(f"[{scope.name}@{t_start}..{t_end}] {act}")
        return len(rids)

    def snapshot_store(self, scope: Scope) -> Tuple[Tuple[int, str, Any], ...]:
        """Materialize full store snapshot visible in `scope` (ordered by `ref_id`)."""
        chain: List[Scope] = []
        cur: Optional[Scope] = scope
        while cur is not None:
            chain.append(cur)
            cur = cur.parent
        merged: Dict[int, Any] = {}
        for sc in reversed(chain):
            merged.update(sc.store)
        return tuple((rid, self.ref_labels.get(rid, ""), merged[rid]) for rid in sorted(merged.keys()))

    def _validate_store_value(self, elem_type: T.WType, val: Any, scope: Scope) -> Optional[Any]:
        """Validate/narrow `val` against an Assignable's element type (supports WType & TaggedImplValue)."""
        import wimpl as _wimpl
        if isinstance(val, _wimpl.TaggedImplValue):
            if T.is_subtype(val.abstract_type, elem_type) or val.abstract_type == elem_type:
                return val
            self.fail_scope(
                scope,
                f"Assignable({elem_type.display()}) rejected TaggedImplValue of {val.abstract_type.display()}",
            )
            return None
        if not isinstance(val, T.WType):
            return val
        if isinstance(val, T.ConstantType):
            parsed = T.parse_constant(elem_type, val.raw)
            if parsed is T.EMPTY:
                self.fail_scope(scope, f"Assignable({elem_type.display()}) rejected constant {val.raw}")
                return None
            return parsed
        narrowed = T.meet(val, elem_type)
        if narrowed is T.EMPTY:
            self.fail_scope(scope, f"Assignable({elem_type.display()}) rejected value {val.display()}")
            return None
        return narrowed

    def _alloc_slot(
        self,
        elem_type: T.WType,
        init_val: Any,
        scope: Scope,
        label: str = "",
        lifetime: str = "heap",
        owner_id: int = 0,
        as_pointer: bool = False,
    ) -> Optional[Union[T.AssignableRefType, T.PointerRefType]]:
        """Allocate a mutable slot with generational tracking, lifetime, and escape validation."""
        if not as_pointer and isinstance(elem_type, (T.AssignableType, T.AssignableRefType)):
            self.fail_scope(
                scope,
                "Assignable(Assignable(X)) is forbidden (ambiguous double dereference); "
                "use Assignable(Pointer(X)) or Pointer(Pointer(X)) instead",
            )
            return None
        checked: Any = None
        if init_val is not None:
            checked = self._validate_store_value(elem_type, init_val, scope)
            if scope.is_failed():
                return None
            if not self.check_no_escape_into_owner(checked, owner_id, scope, label or elem_type.display()):
                return None
        ref_id = self._next_ref_id
        self._next_ref_id += 1
        self.ref_elem_types[ref_id] = elem_type
        self.ref_labels[ref_id] = label
        self.ref_lifetimes[ref_id] = lifetime
        self.ref_owners[ref_id] = owner_id
        scope.store[ref_id] = checked
        scope.slot_gen[ref_id] = 1
        if owner_id != 0:
            scope.owner_refs.setdefault(owner_id, []).append(ref_id)
        t_start, t_end = self.tick_time()
        lbl = label or f"#{ref_id}"
        init_desc = "" if checked is None else f" = {checked.display() if hasattr(checked, 'display') else checked}"
        kw = "new" if lifetime == "heap" else lifetime
        snap = StateSnapshot(t_start, t_end, f"{kw} {lbl}:{elem_type.display()}{init_desc}", self.snapshot_store(scope))
        scope.action_trace.append(snap)
        if self.trace_enabled:
            self.trace.append(f"[{scope.name}@{t_start}..{t_end}] {snap.action}")
        if as_pointer:
            return T.PointerRefType(ref_id, elem_type, label=label, gen=1, lifetime=lifetime, owner_id=owner_id)
        return T.AssignableRefType(ref_id, elem_type, label=label, gen=1, lifetime=lifetime, owner_id=owner_id)

    def alloc_assignable(
        self,
        elem_type: T.WType,
        init_val: Any,
        scope: Scope,
        label: str = "",
        lifetime: str = "heap",
        owner_id: int = 0,
    ) -> Optional[T.AssignableRefType]:
        """Allocate a fresh `Assignable(elem_type)` handle at a new `TimeOrder` step."""
        res = self._alloc_slot(
            elem_type, init_val, scope, label=label, lifetime=lifetime, owner_id=owner_id, as_pointer=False
        )
        return res if isinstance(res, T.AssignableRefType) else None

    def alloc_pointer(
        self,
        elem_type: T.WType,
        init_val: Optional[Any],
        scope: Scope,
        label: str = "",
        lifetime: str = "heap",
        owner_id: int = 0,
    ) -> Optional[T.PointerRefType]:
        """Allocate a fresh `Pointer(elem_type)` handle at a new `TimeOrder` step."""
        res = self._alloc_slot(
            elem_type, init_val, scope, label=label, lifetime=lifetime, owner_id=owner_id, as_pointer=True
        )
        return res if isinstance(res, T.PointerRefType) else None

    def write_store(
        self,
        ref_id: int,
        val: Any,
        scope: Scope,
        action_label: str = "",
    ) -> Optional[Any]:
        """Write `val` to Assignable `ref_id` in `scope` (copy-on-write, rolled back if `scope` fails)."""
        elem_type = self.ref_elem_types.get(ref_id, T.ANY)
        checked = self._validate_store_value(elem_type, val, scope)
        if scope.is_failed():
            return None
        scope.store[ref_id] = checked
        t_start, t_end = self.tick_time()
        lbl = self.ref_labels.get(ref_id) or f"#{ref_id}"
        val_disp = checked.display() if hasattr(checked, "display") else str(checked)
        act = action_label or f"{lbl} := {val_disp}"
        snap = StateSnapshot(t_start, t_end, act, self.snapshot_store(scope))
        scope.action_trace.append(snap)
        if self.trace_enabled:
            self.trace.append(f"[{scope.name}@{t_start}..{t_end}] {act}")
        return checked

    def migrate_assignable(self, ref_id: int, target_rep: str, scope: Scope) -> Optional[Any]:
        """Migrate a rigid NewType `TaggedImplValue` inside `Assignable(T)` in-place.

        Preserves handle identity (`ref_id`) while advancing `TimeOrder` with a
        stuttering-compatible migration step (Appendix A.4 / C.3).
        """
        import wimpl as _wimpl
        cur_val = self.read_store(ref_id, scope)
        if not isinstance(cur_val, _wimpl.TaggedImplValue):
            return cur_val
        if cur_val.rep_id == target_rep:
            return cur_val
        old_rep = cur_val.rep_id
        converted = self.impl_registry.convert(cur_val, target_rep, self, scope)
        if scope.is_failed():
            return None
        converted.migrations = cur_val.migrations + 1
        scope.store[ref_id] = converted
        t_start, t_end = self.tick_time()
        lbl = self.ref_labels.get(ref_id) or f"#{ref_id}"
        act = f"migrate {lbl}: {old_rep} -> {target_rep}"
        snap = StateSnapshot(t_start, t_end, act, self.snapshot_store(scope))
        scope.action_trace.append(snap)
        return converted

    def register_conversion(self, src: T.WType, dst: T.WType, proc: T.ProcValueType) -> None:
        self.conversions.append((src, dst, proc))

    def find_conversion(self, val_type: T.WType, target_type: T.WType) -> Optional[T.ProcValueType]:
        """Find a registered `src convertsTo dst by f` matching `val_type isa src` and `dst isa target_type`.

        Also implements Wombat's built-in Algol 68 dereferencing coercion:
        `Assignable(X) convertsTo X by Assignable(X).get`.
        """
        if isinstance(val_type, (T.AssignableRefType, T.AssignableType)) and not isinstance(
            target_type, (T.AssignableType, T.AssignableRefType)
        ):
            if T.meet(val_type.elem, target_type) is not T.EMPTY:
                return make_assignable_get_proc(val_type.elem)
        for src, dst, proc in self.conversions:
            if not T.is_subtype(dst, target_type):
                continue
            if T.is_subtype(val_type, src):
                return proc
            if isinstance(val_type, T.ConstantType) and T.parse_constant(src, val_type.raw) is not T.EMPTY:
                return proc
        return None

    def register_type_property(self, wtype: T.WType, atom_name: str, value: T.WType) -> None:
        self.type_properties[(wtype, atom_name)] = value

    def lookup_type_property(self, wtype: T.WType, atom_name: str) -> Optional[T.WType]:
        if (wtype, atom_name) in self.type_properties:
            return self.type_properties[(wtype, atom_name)]
        # Synthesize canonical `.combinable` structure for Distinguishable, Arrow,
        # Structure, Tuple, Type, Prop, Union, and Empty (respecting overrides above).
        if atom_name == ".combinable":
            if (wtype, atom_name) in _TYPE_PROPERTIES:
                return _TYPE_PROPERTIES[(wtype, atom_name)]
            return synthesize_combinable_struct(wtype, self)
        # Empty (initial object 0) has all compatible properties by combining all
        # matching providers registered across types (both engine-local and global).
        if wtype is T.EMPTY:
            providers: Dict[T.WType, T.WType] = {}
            for (t, a), val in _TYPE_PROPERTIES.items():
                if a == atom_name and t is not T.EMPTY:
                    providers[t] = val
            for (t, a), val in self.type_properties.items():
                if a == atom_name and t is not T.EMPTY:
                    providers[t] = val
            if not providers:
                return None
            acc: Optional[T.WType] = None
            for val in providers.values():
                if acc is None:
                    acc = val
                else:
                    merged = combine_property_values(acc, val)
                    if merged is None:
                        return None
                    acc = merged
            return acc
        # Union(A, B) exposes a property iff every member exposes it, combining them via Combinable.
        if isinstance(wtype, T.UnionType):
            acc_u: Optional[T.WType] = None
            for m in sorted(wtype.members, key=lambda x: x.display()):
                mv = self.lookup_type_property(m, atom_name)
                if mv is None:
                    return None
                if acc_u is None:
                    acc_u = mv
                else:
                    merged_u = combine_property_values(acc_u, mv)
                    if merged_u is None:
                        return None
                    acc_u = merged_u
            return acc_u
        return lookup_type_property(wtype, atom_name)

    def new_cell(self, name: str = "", init: T.WType = T.ANY, scope: Optional[Scope] = None) -> Cell:
        c = Cell(self._next_cell_id, name=name)
        self._next_cell_id += 1
        if init is not T.ANY:
            target_scope = scope or self.root_scope
            if init is T.EMPTY:
                self.fail_scope(target_scope, f"init {c.name} = Empty")
            else:
                target_scope.values[c] = init
        return c

    def new_scope(self, parent: Optional[Scope], name: str = "") -> Scope:
        s = Scope(self._next_scope_id, parent=parent, name=name)
        self._next_scope_id += 1
        return s

    def next_prop_id(self) -> int:
        pid = self._next_prop_id
        self._next_prop_id += 1
        return pid

    def next_stream_id(self) -> int:
        sid = self._next_stream_id
        self._next_stream_id += 1
        return sid

    def next_struct_uid(self, label: str) -> str:
        uid = f"{label}#{self._next_struct_id}"
        self._next_struct_id += 1
        return uid

    def enqueue(self, prop: Propagator) -> None:
        if prop.done or prop.queued or prop.scope.is_failed():
            return
        prop.queued = True
        self.queue.append(prop)

    def spawn(self, prop: Propagator, watch_cells: Iterable[Cell] = ()) -> Propagator:
        for c in watch_cells:
            c.subscribe(prop)
        self.enqueue(prop)
        return prop

    def read(self, cell: Cell, scope: Scope) -> T.WType:
        """Read the current narrowed type of `cell` visible in `scope`."""
        acc: T.WType = T.ANY
        cur: Optional[Scope] = scope
        while cur is not None:
            v = cur.values.get(cell)
            if v is not None:
                acc = T.meet(acc, v)
                if acc is T.EMPTY:
                    return T.EMPTY
            cur = cur.parent
        return acc

    def narrow(self, cell: Cell, new_type: T.WType, scope: Scope, reason: str = "") -> bool:
        """Monotonically narrow `cell` in `scope` by `meet(old, new_type)`.

        Returns True iff `cell` strictly narrowed (which wakes subscribers).
        """
        if scope.is_failed():
            return False
        if new_type is T.ANY:
            return False
        old = self.read(cell, scope)
        if old is T.EMPTY:
            return False
        updated = T.meet(old, new_type)
        if updated == old:
            return False

        scope.values[cell] = updated
        if self.trace_enabled:
            why = f" ({reason})" if reason else ""
            self.trace.append(f"[{scope.name}] {cell.name}: {old.display()} -> {updated.display()}{why}")

        if updated is T.EMPTY:
            self.fail_scope(scope, f"{cell.name} narrowed to Empty ({old.display()} ∩ {new_type.display()})")
            return True

        # Check if this parent narrowing contradicts any live descendant scope's local assumption!
        self._propagate_parent_narrow_to_children(cell, updated, scope)

        # Notify subscribers in `scope`, any live descendant scopes, AND any watchers on `scope`!
        for sub in list(cell.subscribers):
            if not sub.done and not sub.scope.is_failed():
                if scope.is_ancestor_of(sub.scope) or sub.scope.is_ancestor_of(scope):
                    self.enqueue(sub)
        for watcher in list(scope.fail_watchers):
            if not watcher.done and not watcher.scope.is_failed():
                self.enqueue(watcher)
        return True

    def _propagate_parent_narrow_to_children(self, cell: Cell, parent_type: T.WType, scope: Scope) -> None:
        for ch in list(scope.children):
            if ch.failed:
                continue
            if cell in ch.values:
                combined = T.meet(parent_type, ch.values[cell])
                if combined is T.EMPTY:
                    ch.values[cell] = T.EMPTY
                    self.fail_scope(ch, f"parent narrowed {cell.name} contradicting child assumption")
                    continue
                if combined != ch.values[cell]:
                    ch.values[cell] = combined
            self._propagate_parent_narrow_to_children(cell, parent_type, ch)

    def fail_scope(self, scope: Scope, reason: str = "") -> None:
        if scope.failed:
            return
        scope.failed = True
        scope.fail_reason = reason
        if self.trace_enabled:
            self.trace.append(f"[{scope.name}] FAIL: {reason}")
        for watcher in list(scope.fail_watchers):
            if not watcher.done and not watcher.scope.is_failed():
                self.enqueue(watcher)

    def commit_scope(self, child: Scope, target: Scope, only_cells: Optional[Iterable[Cell]] = None) -> None:
        """Commit narrowed cell values, mutable store writes, and action trace from a succeeded child scope into `target`."""
        if child.failed or target.is_failed():
            return
        cells = list(only_cells) if only_cells is not None else list(child.values.keys())
        for c in cells:
            if c in child.values:
                self.narrow(c, child.values[c], target, reason=f"commit:{child.name}")
        if child.store:
            target.store.update(child.store)
        if child.slot_gen:
            target.slot_gen.update(child.slot_gen)
        if child.owner_refs:
            for oid, refs in child.owner_refs.items():
                dst_list = target.owner_refs.setdefault(oid, [])
                for rid in refs:
                    if rid not in dst_list:
                        dst_list.append(rid)
        if child.action_trace:
            target.action_trace.extend(child.action_trace)
            child.action_trace.clear()

    def _wake_seq_watchers(self, scope: Scope) -> None:
        cur: Optional[Scope] = scope
        while cur is not None:
            for watcher in list(cur.seq_watchers):
                if not watcher.done and not watcher.scope.is_failed():
                    self.enqueue(watcher)
            cur = cur.parent

    def _wake_quiesced_seq_watchers(self, root: Scope) -> bool:
        """If queue emptied while a SeqStepProp / FrameExitProp is waiting on a quiesced pure
        statement, wake the deepest non-failed scope(s) first so inner frames/regions finish
        before outer action sequences advance."""
        candidates: List[Tuple[int, Scope, List[Propagator]]] = []
        stack: List[Tuple[int, Scope]] = [(0, root)]
        while stack:
            depth, sc = stack.pop()
            if sc.failed:
                continue
            active = [w for w in list(sc.seq_watchers) if not w.done and not w.scope.is_failed()]
            if active:
                candidates.append((depth, sc, active))
            for ch in sc.children:
                stack.append((depth + 1, ch))
        if not candidates:
            return False
        max_depth = max(d for d, _, _ in candidates)
        woke = False
        for d, _, active in candidates:
            if d == max_depth:
                non_exit = [w for w in active if not isinstance(w, FrameExitProp)]
                to_wake = non_exit if non_exit else active
                for w in to_wake:
                    setattr(w, "_quiesced", True)
                    self.enqueue(w)
                    woke = True
        return woke

    def run_only(self, target_scope: Scope, max_steps: int = 5000) -> int:
        """Drain only queued propagators inside `target_scope` (non-reentrant helper)."""
        ran = 0
        while ran < max_steps:
            # Find first queued propagator inside target_scope
            found: Optional[Propagator] = None
            for p in self.queue:
                if target_scope.is_ancestor_of(p.scope):
                    found = p
                    break
            if found is None:
                if self._wake_quiesced_seq_watchers(target_scope):
                    continue
                break
            self.queue.remove(found)
            found.queued = False
            if found.done or found.scope.is_failed():
                continue
            found.step(self)
            ran += 1
            self.steps += 1
            if found.done:
                if found.scope.fail_watchers:
                    for watcher in list(found.scope.fail_watchers):
                        if not watcher.done and not watcher.scope.is_failed():
                            self.enqueue(watcher)
                self._wake_seq_watchers(found.scope)
        return ran

    def run(self, max_steps: int = 250000) -> int:
        """Run queued propagators until quiescence (empty queue) or `max_steps`."""
        ran = 0
        while ran < max_steps:
            if not self.queue:
                if self._wake_quiesced_seq_watchers(self.root_scope):
                    continue
                break
            prop = self.queue.popleft()
            prop.queued = False
            if prop.done or prop.scope.is_failed():
                continue
            prop.step(self)
            ran += 1
            self.steps += 1
            # When a propagator finishes, wake parent fail_watchers and action SeqStepProps!
            if prop.done:
                if prop.scope.fail_watchers:
                    for watcher in list(prop.scope.fail_watchers):
                        if not watcher.done and not watcher.scope.is_failed():
                            self.enqueue(watcher)
                self._wake_seq_watchers(prop.scope)
        return ran


# ---------------------------------------------------------------------------
# Core Structural Propagators
# ---------------------------------------------------------------------------

class EquateProp(Propagator):
    """Bidirectional equality constraint `a = b`: narrows `a` and `b` to `meet(a, b)`."""

    def __init__(self, pid: int, scope: Scope, a: Cell, b: Cell, out: Optional[Cell] = None) -> None:
        super().__init__(pid, scope, name=f"Equate({a.name}={b.name})")
        self.a = a
        self.b = b
        self.out = out

    def step(self, eng: Engine) -> None:
        ta = eng.read(self.a, self.scope)
        tb = eng.read(self.b, self.scope)
        # Built-in Algol 68 dereferencing coercion (`Assignable(X) convertsTo X`):
        # When equating an Assignable handle with a non-Assignable target/value,
        # read the handle's current store value at this TimeOrder instead of failing!
        if isinstance(ta, T.AssignableRefType) and tb is not T.ANY and not isinstance(
            tb, (T.AssignableType, T.AssignableRefType, T.SymbolicType)
        ):
            val = eng.read_ref(ta, self.scope)
            if val is None:
                if not self.scope.is_failed():
                    eng.fail_scope(self.scope, f"read of uninitialized Assignable {ta.display()}")
                self.done = True
                return
            if not isinstance(val, T.WType):
                # TaggedImplValue stored inside Assignable(NewType)
                val = getattr(val, "abstract_type", T.ANY)
            m = T.meet(val, tb)
            if self.out is not None:
                m = T.meet(m, eng.read(self.out, self.scope))
            eng.narrow(self.b, m, self.scope, "assignable-deref")
            if self.out is not None:
                eng.narrow(self.out, m, self.scope, "assignable-deref")
            if not self.scope.is_failed() and T.is_singleton(m):
                self.done = True
            return
        if isinstance(tb, T.AssignableRefType) and ta is not T.ANY and not isinstance(
            ta, (T.AssignableType, T.AssignableRefType, T.SymbolicType)
        ):
            val = eng.read_ref(tb, self.scope)
            if val is None:
                if not self.scope.is_failed():
                    eng.fail_scope(self.scope, f"read of uninitialized Assignable {tb.display()}")
                self.done = True
                return
            if not isinstance(val, T.WType):
                val = getattr(val, "abstract_type", T.ANY)
            m = T.meet(ta, val)
            if self.out is not None:
                m = T.meet(m, eng.read(self.out, self.scope))
            eng.narrow(self.a, m, self.scope, "assignable-deref")
            if self.out is not None:
                eng.narrow(self.out, m, self.scope, "assignable-deref")
            if not self.scope.is_failed() and T.is_singleton(m):
                self.done = True
            return

        m = T.meet(ta, tb)
        if self.out is not None:
            tout = eng.read(self.out, self.scope)
            m = T.meet(m, tout)
        eng.narrow(self.a, m, self.scope, "eq")
        eng.narrow(self.b, m, self.scope, "eq")
        if self.out is not None:
            eng.narrow(self.out, m, self.scope, "eq")
        # Done once all cells are concrete singletons and identical (keep alive for refining StructureTypes!)
        if not self.scope.is_failed() and T.is_singleton(m):
            if isinstance(m, T.TypeValueType) and isinstance(m.target, T.StructureType) and not T.structure_is_singleton(m.target):
                return
            if eng.read(self.a, self.scope) == m and eng.read(self.b, self.scope) == m:
                if self.out is None or eng.read(self.out, self.scope) == m:
                    self.done = True


class TupleProp(Propagator):
    """Bidirectional tuple constructor/destructor: `(m0, m1, ...) <-> out`."""

    def __init__(self, pid: int, scope: Scope, members: Sequence[Cell], out: Cell) -> None:
        super().__init__(pid, scope, name=f"Tuple({len(members)})")
        self.members = tuple(members)
        self.out = out

    def step(self, eng: Engine) -> None:
        m_types = [eng.read(c, self.scope) for c in self.members]
        out_t = eng.read(self.out, self.scope)

        # Forward: narrow out from members
        if not self.members:
            eng.narrow(self.out, T.UNIT, self.scope, "tuple0")
            self.done = True
            return
        tup = T.make_tuple_type(m_types)
        eng.narrow(self.out, tup, self.scope, "tuple-fwd")
        if self.scope.is_failed():
            return

        # Backward: if out is a TupleType, narrow each member cell!
        out_t = eng.read(self.out, self.scope)
        if isinstance(out_t, T.TupleType):
            if len(out_t.members) != len(self.members):
                eng.fail_scope(self.scope, f"tuple arity mismatch: {len(out_t.members)} vs {len(self.members)}")
                return
            for c, mt in zip(self.members, out_t.members):
                eng.narrow(c, mt, self.scope, "tuple-bwd")

        if not self.scope.is_failed() and T.is_singleton(eng.read(self.out, self.scope)):
            if all(T.is_singleton(eng.read(c, self.scope)) for c in self.members):
                self.done = True


class SubsetCheckProp(Propagator):
    """Whenever a cell holds `Intersection(Singleton(v), SubsetType(base, pred))`,
    test `pred(v)` in a child scope to accept `Singleton(v)` or fail (`EMPTY`)."""

    def __init__(self, pid: int, scope: Scope, cell: Cell, extra_cells: Sequence[Cell] = ()) -> None:
        super().__init__(pid, scope, name=f"SubsetCheck({cell.name})")
        self.cell = cell
        self.extra_cells = tuple(extra_cells)
        self._tested: Set[Tuple[T.WType, Any]] = set()

    def step(self, eng: Engine) -> None:
        cur = eng.read(self.cell, self.scope)
        if not isinstance(cur, T.IntersectionType):
            return
        singletons = [
            m
            for m in cur.members
            if isinstance(m, (T.SingletonType, T.TensorValueType, T.MultivectorValueType, T.ExactMultivectorValueType, T.ExactComplexValueType, T.PointValueType, T.AffineScalarValueType, T.QuantityValueType, T.IntervalValueType, T.DistValueType, T.StructureValueType))
        ]
        subsets = [m for m in cur.members if isinstance(m, T.SubsetType)]
        if not singletons or not subsets:
            return
        val = singletons[0]
        for sub in subsets:
            key = (val, sub.predicate)
            if key in self._tested:
                continue
            self._tested.add(key)
            if isinstance(sub.predicate, T.ProcValueType):
                test_scope = eng.new_scope(self.scope, name=f"subchk({self.cell.name})")
                arg_c = eng.new_cell("sub_arg", val, test_scope)
                res_c = eng.new_cell("sub_res", T.ANY, test_scope)
                wire_call_known(eng, test_scope, sub.predicate, arg_c, res_c, reversed_dir=False)
                eng.run_only(test_scope)
                if test_scope.is_failed():
                    eng.fail_scope(self.scope, f"{val.display()} failed subset {sub.display()}")
                    return
                res_t = eng.read(res_c, test_scope)
                if isinstance(res_t, T.SingletonType) and res_t.base is T.BOOL and res_t.value is False:
                    eng.fail_scope(self.scope, f"{val.display()} returned Bool.false for {sub.display()}")
                    return
                if res_t is T.BOTTOM_PROP:
                    eng.fail_scope(self.scope, f"{val.display()} returned ⊥ for {sub.display()}")
                    return
        # Passed all subset checks -> simplify cell (and equated sink) to the concrete singleton!
        self.scope.values[self.cell] = val
        for ec in self.extra_cells:
            if ec in self.scope.values and isinstance(self.scope.values[ec], T.IntersectionType):
                self.scope.values[ec] = val
        self.done = True


class FieldAccessProp(Propagator):
    """Access `target.field` (where `field` is an Atom like `.re` or `.first`).

    Works on BOTH abstract `StructureType` (narrowing `out` to the field's declared
    type, e.g. `z : Complex` -> `z.re : Real`) AND concrete `StructureValueType`
    (narrowing `out` to the concrete field value, e.g. `i.im : Real//[1]`).
    """

    def __init__(self, pid: int, scope: Scope, target: Cell, atom_name: str, out: Cell) -> None:
        super().__init__(pid, scope, name=f"Field({target.name}{atom_name})")
        self.target = target
        self.field_name = atom_name.lstrip(".")
        self.atom_name = atom_name
        self.out = out

    def step(self, eng: Engine) -> None:
        t = eng.read(self.target, self.scope)
        if t is T.ANY or isinstance(t, T.SymbolicType):
            return  # Wait for target to narrow!

        # 1. Concrete StructureValueType
        if isinstance(t, T.StructureValueType):
            fv = t.get_field(self.field_name)
            if fv is None and self.field_name == "unit" and "Monoid" in t.struct_type.lineage:
                # Topos definite description: extract the unique identity from `hasUnit% : ∃!%`
                op_val = t.get_field("op")
                if op_val is not None:
                    fv = _derive_monoid_unit_from_op(op_val)
                    if fv is None:
                        eng.fail_scope(self.scope, f"no unique unit for combined Monoid {t.display()}")
                        self.done = True
                        return
            if fv is None:
                eng.fail_scope(self.scope, f"no field '{self.field_name}' on {t.display()}")
                return
            eng.narrow(self.out, fv, self.scope, f"field:{self.field_name}")
            if T.is_singleton(fv):
                self.done = True
            return

        # 2. Abstract or partially narrowed StructureType
        if isinstance(t, T.StructureType):
            ft = t.get_field(self.field_name)
            if ft is None:
                eng.fail_scope(self.scope, f"no field '{self.field_name}' on {t.display()}")
                return
            eng.narrow(self.out, ft, self.scope, f"sfield:{self.field_name}")
            # Also push backward narrowing from `out` into `target`!
            out_t = eng.read(self.out, self.scope)
            if out_t is not T.ANY and out_t != ft:
                narrowed_ft = T.meet(ft, out_t)
                if narrowed_ft is T.EMPTY:
                    eng.fail_scope(self.scope, f"field '{self.field_name}' conflict")
                    return
                if narrowed_ft != ft:
                    fd = t.field_dict()
                    fd[self.field_name] = narrowed_ft
                    eng.narrow(self.target, t.with_fields(fd), self.scope, f"field-bwd:{self.field_name}")
            if T.is_singleton(eng.read(self.out, self.scope)):
                self.done = True
            return

        # 3. TypeValueType holding a StructureType or PrimType (type property lookup like `Bool.true`, `String.fromConstant`)
        if isinstance(t, T.TypeValueType) and not isinstance(t.target, (T.CliffordAlgType, T.OscAlgType, T.VirAlgType)):
            prop_val = eng.lookup_type_property(t.target, self.atom_name)
            if prop_val is not None:
                eng.narrow(self.out, prop_val, self.scope, f"tprop:{self.atom_name}")
                self.done = True
                return
            if isinstance(t.target, T.StructureType):
                ft = t.target.get_field(self.field_name)
                if ft is not None:
                    eng.narrow(self.out, ft, self.scope, f"stprop:{self.field_name}")
                    self.done = True
                    return
            # Unknown property on symbolic type stays symbolic
            if isinstance(t.target, T.SymbolicType):
                eng.narrow(self.out, T.SymbolicType(f"{t.target.name}{self.atom_name}"), self.scope, "sym-prop")
                self.done = True
                return
            eng.fail_scope(self.scope, f"no property '{self.atom_name}' on type {t.target.display()}")
            return

        # 4. Namespace lookup (`$builtin.Name`)
        if isinstance(t, T.NamespaceType):
            key = self.field_name
            val = t.entries.get(key)
            if val is None:
                val = T.SymbolicType(f"{t.name}.{key}")
            eng.narrow(self.out, val, self.scope, f"ns:{key}")
            self.done = True
            return

        # 5. DisjointUnionType tag constructor (`Total(Y).succeed`)
        if isinstance(t, T.TypeValueType) and isinstance(t.target, T.DisjointUnionType):
            pass  # handled via lookup_type_property above

        # 6. Procedure `.rev` property -> ReversedProcImpl
        if isinstance(t, T.ProcValueType) and self.atom_name == ".rev":
            rev_arrow = T.ArrowType(t.arrow.codomain, t.arrow.domain, "=>")
            eng.narrow(
                self.out,
                T.ProcValueType(rev_arrow, ReversedProcImpl(t), f"{t.name}.rev"),
                self.scope,
                "proc.rev",
            )
            self.done = True
            return

        # 7. Assignable & Pointer handle properties (`.get`, `.set`, `.asPointer`, `.asAssignable`, `.isAlive`, `.lifetime`)
        if isinstance(t, (T.AssignableRefType, T.PointerRefType)):
            if self.atom_name == ".asPointer":
                eng.narrow(
                    self.out,
                    T.PointerRefType(t.ref_id, t.elem, t.label, t.gen, t.lifetime, t.owner_id),
                    self.scope,
                    "handle.asPointer",
                )
                self.done = True
                return
            if self.atom_name == ".asAssignable":
                if isinstance(t.elem, (T.AssignableType, T.AssignableRefType)):
                    eng.fail_scope(
                        self.scope,
                        "Assignable(Assignable(X)) is forbidden (ambiguous double dereference); "
                        "use Assignable(Pointer(X)) or Pointer(Pointer(X)) instead",
                    )
                    self.done = True
                    return
                eng.narrow(
                    self.out,
                    T.AssignableRefType(t.ref_id, t.elem, t.label, t.gen, t.lifetime, t.owner_id),
                    self.scope,
                    "handle.asAssignable",
                )
                self.done = True
                return
            if self.atom_name == ".isAlive":
                eng.narrow(
                    self.out,
                    T.SingletonType(T.BOOL, eng.is_ref_alive(t, self.scope)),
                    self.scope,
                    "handle.isAlive",
                )
                self.done = True
                return
            if self.atom_name == ".lifetime":
                eng.narrow(
                    self.out,
                    T.SingletonType(T.STRING, t.lifetime),
                    self.scope,
                    "handle.lifetime",
                )
                self.done = True
                return
            if self.atom_name == ".get":
                val = eng.read_ref(t, self.scope)
                if val is None:
                    if not self.scope.is_failed():
                        eng.fail_scope(self.scope, f"read of uninitialized handle {t.display()}")
                else:
                    wval = val if isinstance(val, T.WType) else getattr(val, "abstract_type", T.ANY)
                    eng.narrow(self.out, wval, self.scope, "handle.get")
                self.done = True
                return
            if self.atom_name == ".set":
                def _wire_bound_set(e2: Engine, sc2: Scope, arg2: Cell, res2: Cell, rev2: bool) -> None:
                    class _BoundSetProp(Propagator):
                        def step(self, e3: Engine) -> None:
                            vt = e3.read(arg2, self.scope)
                            if vt is T.ANY:
                                return
                            if isinstance(vt, T.AssignableRefType) and not isinstance(t.elem, T.AssignableType):
                                vt = e3.read_ref(vt, self.scope)
                                if vt is None:
                                    if not self.scope.is_failed():
                                        e3.fail_scope(self.scope, "read of uninitialized Assignable")
                                    self.done = True
                                    return
                            written = e3.write_ref(t, vt, self.scope)
                            if written is not None and isinstance(written, T.WType):
                                e3.narrow(res2, written, self.scope, "handle.set")
                            self.done = True
                    e2.spawn(_BoundSetProp(e2.next_prop_id(), sc2, "Handle.set"), [arg2, res2])

                eng.narrow(
                    self.out,
                    T.ProcValueType(T.ArrowType(t.elem, t.elem, "~>>"), BuiltinProcImpl("Handle.set", _wire_bound_set), "set"),
                    self.scope,
                    "handle.set-proc",
                )
                self.done = True
                return
            # Implicit Algol-68 deref on `AssignableRefType` for inner value methods (e.g. `m.put(...)`, `s.length`)
            if isinstance(t, T.AssignableRefType):
                dv = eng.read_ref(t, self.scope)
                if dv is None:
                    if not self.scope.is_failed():
                        eng.fail_scope(self.scope, f"read of uninitialized handle {t.display()}")
                    self.done = True
                    return
                t = dv if isinstance(dv, T.WType) else getattr(dv, "abstract_type", T.ANY)

        # 7b. Region handle properties (`r.new(T, init)`, `r.new(Pointer(T), init)`, `r.new(init)`)
        if isinstance(t, T.RegionHandleType):
            if self.atom_name == ".new":
                reg_id = t.region_id

                def _wire_region_new_bound(e2: Engine, sc2: Scope, arg2: Cell, res2: Cell, rev2: bool) -> None:
                    class _RegionNewProp(Propagator):
                        def step(self, e3: Engine) -> None:
                            at = e3.read(arg2, self.scope)
                            if at is T.ANY:
                                return
                            if isinstance(at, T.TupleType) and len(at.members) == 2 and isinstance(at.members[0], T.TypeValueType):
                                elem_t = at.members[0].target
                                init_v = at.members[1]
                                if init_v is T.ANY:
                                    return
                                if isinstance(init_v, T.AssignableRefType) and not isinstance(elem_t, T.AssignableType):
                                    init_v = e3.read_ref(init_v, self.scope)
                                    if init_v is None:
                                        if not self.scope.is_failed():
                                            e3.fail_scope(self.scope, "read of uninitialized Assignable in region.new")
                                        self.done = True
                                        return
                                ref: Optional[T.WType] = (
                                    e3.alloc_pointer(elem_t.elem, init_v, self.scope, lifetime="region", owner_id=reg_id)
                                    if isinstance(elem_t, T.PointerType)
                                    else e3.alloc_assignable(elem_t, init_v, self.scope, lifetime="region", owner_id=reg_id)
                                )
                                if ref is not None:
                                    e3.narrow(res2, ref, self.scope, "region.new-pair")
                                self.done = True
                                return
                            if isinstance(at, T.TypeValueType):
                                ref2: Optional[T.WType] = (
                                    e3.alloc_pointer(at.target.elem, None, self.scope, lifetime="region", owner_id=reg_id)
                                    if isinstance(at.target, T.PointerType)
                                    else e3.alloc_assignable(at.target, None, self.scope, lifetime="region", owner_id=reg_id)
                                )
                                if ref2 is not None:
                                    e3.narrow(res2, ref2, self.scope, "region.new-type")
                                self.done = True
                                return
                            if isinstance(at, T.PointerRefType):
                                ref3 = e3.alloc_assignable(
                                    T.PointerType(at.elem), at, self.scope, lifetime="region", owner_id=reg_id
                                )
                                if ref3 is not None:
                                    e3.narrow(res2, ref3, self.scope, "region.new-ptr")
                                self.done = True
                                return
                            if isinstance(at, T.ConstantType):
                                parsed = T.parse_constant(T.NAT, at.raw)
                                if parsed is T.EMPTY:
                                    parsed = T.parse_constant(T.INT, at.raw)
                                if parsed is T.EMPTY:
                                    parsed = T.parse_constant(T.REAL, at.raw)
                                if parsed is T.EMPTY:
                                    parsed = T.parse_constant(T.STRING, at.raw)
                                if parsed is T.EMPTY:
                                    e3.fail_scope(self.scope, f"cannot infer type for region.new {at.raw}")
                                    self.done = True
                                    return
                                elem_t2 = parsed.base if isinstance(parsed, T.SingletonType) else parsed
                                ref4 = e3.alloc_assignable(elem_t2, parsed, self.scope, lifetime="region", owner_id=reg_id)
                                if ref4 is not None:
                                    e3.narrow(res2, ref4, self.scope, "region.new-lit")
                                self.done = True
                                return
                            if isinstance(at, T.SingletonType):
                                ref5 = e3.alloc_assignable(at.base, at, self.scope, lifetime="region", owner_id=reg_id)
                                if ref5 is not None:
                                    e3.narrow(res2, ref5, self.scope, "region.new-val")
                                self.done = True
                                return
                            if isinstance(at, T.StructureValueType):
                                ref6 = e3.alloc_assignable(at.struct_type, at, self.scope, lifetime="region", owner_id=reg_id)
                                if ref6 is not None:
                                    e3.narrow(res2, ref6, self.scope, "region.new-struct")
                                self.done = True
                                return

                    e2.spawn(_RegionNewProp(e2.next_prop_id(), sc2, "Region.new"), [arg2, res2])

                eng.narrow(
                    self.out,
                    T.ProcValueType(T.ArrowType(T.ANY, T.ANY, "~>>"), BuiltinProcImpl("Region.new", _wire_region_new_bound), "Region.new"),
                    self.scope,
                    "region.new-proc",
                )
                self.done = True
                return

        # 7c. Stream / ActionStream properties (`.next`, `.isEmpty`, `.toList`)
        if isinstance(t, T.StreamValueType):
            if self.atom_name == ".next":
                st, val, nxt = step_stream(eng, self.scope, t.state)
                if st == "error":
                    eng.fail_scope(self.scope, f"stream error: {val}")
                elif st == "done":
                    eng.fail_scope(self.scope, "stream exhausted (end of stream)")
                else:
                    nxt_stream = T.StreamValueType(t.elem, t.is_action, eng.next_stream_id(), nxt, t.label)
                    eng.narrow(self.out, T.make_tuple_type([val, nxt_stream]), self.scope, "stream.next")
                self.done = True
                return
            if self.atom_name == ".isEmpty":
                peek_sc = eng.new_scope(self.scope, name="stream_peek")
                st, val, _ = step_stream(eng, peek_sc, t.state)
                if st == "error":
                    eng.fail_scope(self.scope, f"stream error: {val}")
                else:
                    eng.narrow(self.out, T.SingletonType(T.BOOL, st == "done"), self.scope, "stream.isEmpty")
                self.done = True
                return
            if self.atom_name == ".toList":
                items: List[T.WType] = []
                cur_state = t.state
                max_items = 10000
                while True:
                    st, val, nxt = step_stream(eng, self.scope, cur_state)
                    if st == "error":
                        eng.fail_scope(self.scope, f"stream error: {val}")
                        self.done = True
                        return
                    if st == "done":
                        break
                    items.append(val)
                    if len(items) > max_items:
                        eng.fail_scope(
                            self.scope,
                            f"stream.toList exceeded {max_items} items (use take(n, s) for infinite streams)",
                        )
                        self.done = True
                        return
                    cur_state = nxt
                elem_t = T.join_all(items) if items else T.EMPTY
                eng.narrow(self.out, T.SingletonType(T.ListType(elem_t), tuple(items)), self.scope, "stream.toList")
                self.done = True
                return

        # 7d. Persistent MapValueType properties (`.size`, `.length`, `.has`, `.get`, `.getOr`, `.put`, `.remove`, `.keys`, `.values`, `.entries`)
        if isinstance(t, T.MapValueType):
            if self.atom_name in (".size", ".length"):
                eng.narrow(self.out, T.make_number_singleton(len(t.entries)), self.scope, "map.size")
                self.done = True
                return
            if self.atom_name == ".keys":
                ks = tuple(k for k, _ in t.entries)
                kt = T.join_all(ks) if ks else T.EMPTY
                eng.narrow(self.out, T.SingletonType(T.ListType(kt), ks), self.scope, "map.keys")
                self.done = True
                return
            if self.atom_name == ".values":
                vs = tuple(v for _, v in t.entries)
                vt = T.join_all(vs) if vs else T.EMPTY
                eng.narrow(self.out, T.SingletonType(T.ListType(vt), vs), self.scope, "map.values")
                self.done = True
                return
            if self.atom_name == ".entries":
                ps = tuple(T.make_tuple_type([k, v]) for k, v in t.entries)
                pt = T.join_all(ps) if ps else T.EMPTY
                eng.narrow(self.out, T.SingletonType(T.ListType(pt), ps), self.scope, "map.entries")
                self.done = True
                return
            if self.atom_name in (".has", ".get", ".remove"):
                m_val = t
                op_nm = self.atom_name[1:]

                def _wire_map_unary(e2: Engine, sc2: Scope, arg2: Cell, res2: Cell, rev2: bool) -> None:
                    class _MapUnaryProp(Propagator):
                        def step(self, e3: Engine) -> None:
                            kt = e3.read(arg2, self.scope)
                            if kt is T.ANY:
                                return
                            if isinstance(kt, T.AssignableRefType):
                                dv = e3.read_ref(kt, self.scope)
                                if dv is None:
                                    if not self.scope.is_failed():
                                        e3.fail_scope(self.scope, "read of uninitialized Assignable")
                                    self.done = True
                                    return
                                kt = dv if isinstance(dv, T.WType) else T.ANY
                            if isinstance(kt, T.ConstantType):
                                for cand in (T.STRING, T.NAT, T.INT, T.REAL):
                                    p = T.parse_constant(cand, kt.raw)
                                    if p is not T.EMPTY:
                                        kt = p
                                        break
                            if op_nm == "has":
                                found = any(k == kt for k, _ in m_val.entries)
                                e3.narrow(res2, T.SingletonType(T.BOOL, found), self.scope, "map.has")
                            elif op_nm == "get":
                                hit = next((v for k, v in m_val.entries if k == kt), None)
                                if hit is None:
                                    e3.fail_scope(self.scope, f"map key not found: {kt.display()}")
                                else:
                                    e3.narrow(res2, hit, self.scope, "map.get")
                            else:  # remove
                                kept = tuple((k, v) for k, v in m_val.entries if k != kt)
                                nk = T.join_all([k for k, _ in kept]) if kept else T.EMPTY
                                nv = T.join_all([v for _, v in kept]) if kept else T.EMPTY
                                e3.narrow(res2, T.MapValueType(nk, nv, kept), self.scope, "map.remove")
                            self.done = True
                    e2.spawn(_MapUnaryProp(e2.next_prop_id(), sc2, f"Map.{op_nm}"), [arg2, res2])

                ak = "=>" if op_nm == "get" else "=>>"
                eng.narrow(
                    self.out,
                    T.ProcValueType(T.ArrowType(T.ANY, T.ANY, ak), BuiltinProcImpl(f"Map.{op_nm}", _wire_map_unary), f"Map.{op_nm}"),
                    self.scope,
                    f"map.{op_nm}",
                )
                self.done = True
                return
            if self.atom_name in (".put", ".getOr"):
                m_val = t
                op_nm = self.atom_name[1:]

                def _wire_map_binary(e2: Engine, sc2: Scope, arg2: Cell, res2: Cell, rev2: bool) -> None:
                    lc = e2.new_cell(f"map_{op_nm}_k")
                    rc = e2.new_cell(f"map_{op_nm}_v")
                    e2.spawn(TupleProp(e2.next_prop_id(), sc2, (lc, rc), arg2), [lc, rc, arg2])

                    class _MapBinProp(Propagator):
                        def step(self, e3: Engine) -> None:
                            kt = e3.read(lc, self.scope)
                            vt = e3.read(rc, self.scope)
                            if kt is T.ANY or vt is T.ANY:
                                return
                            if isinstance(kt, T.AssignableRefType):
                                dv = e3.read_ref(kt, self.scope)
                                if dv is None:
                                    if not self.scope.is_failed():
                                        e3.fail_scope(self.scope, "read of uninitialized Assignable")
                                    self.done = True
                                    return
                                kt = dv if isinstance(dv, T.WType) else T.ANY
                            if isinstance(vt, T.AssignableRefType):
                                dv = e3.read_ref(vt, self.scope)
                                if dv is None:
                                    if not self.scope.is_failed():
                                        e3.fail_scope(self.scope, "read of uninitialized Assignable")
                                    self.done = True
                                    return
                                vt = dv if isinstance(dv, T.WType) else T.ANY
                            for idx_c, cur_v in enumerate((kt, vt)):
                                if isinstance(cur_v, T.ConstantType):
                                    for cand in (T.STRING, T.NAT, T.INT, T.REAL):
                                        p = T.parse_constant(cand, cur_v.raw)
                                        if p is not T.EMPTY:
                                            if idx_c == 0:
                                                kt = p
                                            else:
                                                vt = p
                                            break
                            if op_nm == "getOr":
                                hit = next((v for k, v in m_val.entries if k == kt), vt)
                                e3.narrow(res2, hit, self.scope, "map.getOr")
                            else:  # put
                                new_e: List[Tuple[T.WType, T.WType]] = []
                                replaced = False
                                for k, v in m_val.entries:
                                    if k == kt:
                                        new_e.append((kt, vt))
                                        replaced = True
                                    else:
                                        new_e.append((k, v))
                                if not replaced:
                                    new_e.append((kt, vt))
                                nk = T.join_all([k for k, _ in new_e])
                                nv = T.join_all([v for _, v in new_e])
                                e3.narrow(res2, T.MapValueType(nk, nv, tuple(new_e)), self.scope, "map.put")
                            self.done = True
                    e2.spawn(_MapBinProp(e2.next_prop_id(), sc2, f"Map.{op_nm}"), [lc, rc, res2])

                eng.narrow(
                    self.out,
                    T.ProcValueType(T.ArrowType(T.ANY, T.ANY, "=>>"), BuiltinProcImpl(f"Map.{op_nm}", _wire_map_binary), f"Map.{op_nm}"),
                    self.scope,
                    f"map.{op_nm}",
                )
                self.done = True
                return

        # 7e. Persistent FinSetValueType properties (`.size`, `.length`, `.has`, `.add`, `.remove`, `.toList`, `.union`, `.inter`, `.diff`)
        if isinstance(t, T.FinSetValueType):
            if self.atom_name in (".size", ".length"):
                eng.narrow(self.out, T.make_number_singleton(len(t.items)), self.scope, "finset.size")
                self.done = True
                return
            if self.atom_name == ".toList":
                et = T.join_all(t.items) if t.items else T.EMPTY
                eng.narrow(self.out, T.SingletonType(T.ListType(et), t.items), self.scope, "finset.toList")
                self.done = True
                return
            if self.atom_name in (".has", ".add", ".remove", ".union", ".inter", ".diff"):
                s_val = t
                op_nm = self.atom_name[1:]

                def _wire_finset_op(e2: Engine, sc2: Scope, arg2: Cell, res2: Cell, rev2: bool) -> None:
                    class _FinSetOpProp(Propagator):
                        def step(self, e3: Engine) -> None:
                            at = e3.read(arg2, self.scope)
                            if at is T.ANY:
                                return
                            if isinstance(at, T.AssignableRefType):
                                dv = e3.read_ref(at, self.scope)
                                if dv is None:
                                    if not self.scope.is_failed():
                                        e3.fail_scope(self.scope, "read of uninitialized Assignable")
                                    self.done = True
                                    return
                                at = dv if isinstance(dv, T.WType) else T.ANY
                            if isinstance(at, T.ConstantType):
                                for cand in (T.STRING, T.NAT, T.INT, T.REAL):
                                    p = T.parse_constant(cand, at.raw)
                                    if p is not T.EMPTY:
                                        at = p
                                        break
                            if op_nm == "has":
                                e3.narrow(res2, T.SingletonType(T.BOOL, at in s_val.items), self.scope, "finset.has")
                            elif op_nm == "add":
                                items = s_val.items if at in s_val.items else s_val.items + (at,)
                                e3.narrow(res2, T.FinSetValueType(T.join_all(items), items), self.scope, "finset.add")
                            elif op_nm == "remove":
                                items = tuple(x for x in s_val.items if x != at)
                                et2 = T.join_all(items) if items else T.EMPTY
                                e3.narrow(res2, T.FinSetValueType(et2, items), self.scope, "finset.remove")
                            elif op_nm in ("union", "inter", "diff"):
                                if not isinstance(at, T.FinSetValueType):
                                    e3.fail_scope(self.scope, f"FinSet.{op_nm} expects FinSet, got {at.display()}")
                                    self.done = True
                                    return
                                if op_nm == "union":
                                    out_items = list(s_val.items)
                                    for x in at.items:
                                        if x not in out_items:
                                            out_items.append(x)
                                elif op_nm == "inter":
                                    out_items = [x for x in s_val.items if x in at.items]
                                else:
                                    out_items = [x for x in s_val.items if x not in at.items]
                                et2 = T.join_all(out_items) if out_items else T.EMPTY
                                e3.narrow(res2, T.FinSetValueType(et2, tuple(out_items)), self.scope, f"finset.{op_nm}")
                            self.done = True
                    e2.spawn(_FinSetOpProp(e2.next_prop_id(), sc2, f"FinSet.{op_nm}"), [arg2, res2])

                eng.narrow(
                    self.out,
                    T.ProcValueType(T.ArrowType(T.ANY, T.ANY, "=>>"), BuiltinProcImpl(f"FinSet.{op_nm}", _wire_finset_op), f"FinSet.{op_nm}"),
                    self.scope,
                    f"finset.{op_nm}",
                )
                self.done = True
                return

        # 7f. String singleton (or quoted String literal) convenience methods
        if isinstance(t, T.ConstantType) and len(t.raw) >= 2 and t.raw[0] == '"' and t.raw[-1] == '"' and self.atom_name in (
            ".length", ".charAt", ".slice", ".startsWith", ".endsWith", ".contains",
        ):
            parsed_s = T.parse_constant(T.STRING, t.raw)
            if isinstance(parsed_s, T.SingletonType) and parsed_s.base is T.STRING:
                t = parsed_s
        if isinstance(t, T.SingletonType) and t.base is T.STRING and isinstance(t.value, str):
            s_str = t.value
            if self.atom_name == ".length":
                eng.narrow(self.out, T.make_number_singleton(len(s_str)), self.scope, "str.length")
                self.done = True
                return
            if self.atom_name == ".charAt":
                def _wire_char_at(e2: Engine, sc2: Scope, arg2: Cell, res2: Cell, rev2: bool) -> None:
                    class _CharAtProp(Propagator):
                        def step(self, e3: Engine) -> None:
                            it = e3.read(arg2, self.scope)
                            if it is T.ANY:
                                return
                            if isinstance(it, T.AssignableRefType):
                                dv = e3.read_ref(it, self.scope)
                                if dv is None:
                                    self.done = True
                                    return
                                it = dv if isinstance(dv, T.WType) else T.ANY
                            if isinstance(it, T.ConstantType):
                                it = T.parse_constant(T.NAT, it.raw)
                            if isinstance(it, T.SingletonType) and isinstance(it.value, int):
                                idx = it.value
                                if 0 <= idx < len(s_str):
                                    e3.narrow(res2, T.SingletonType(T.STRING, s_str[idx]), self.scope, "str.charAt")
                                else:
                                    e3.fail_scope(self.scope, f"String.charAt index {idx} out of bounds (length {len(s_str)})")
                                self.done = True
                    e2.spawn(_CharAtProp(e2.next_prop_id(), sc2, "String.charAt"), [arg2, res2])

                eng.narrow(
                    self.out,
                    T.ProcValueType(T.ArrowType(T.NAT, T.STRING, "=>"), BuiltinProcImpl("String.charAt", _wire_char_at), "String.charAt"),
                    self.scope,
                    "str.charAt-proc",
                )
                self.done = True
                return
            if self.atom_name == ".slice":
                def _wire_slice(e2: Engine, sc2: Scope, arg2: Cell, res2: Cell, rev2: bool) -> None:
                    lc = e2.new_cell("slice_a")
                    rc = e2.new_cell("slice_b")
                    e2.spawn(TupleProp(e2.next_prop_id(), sc2, (lc, rc), arg2), [lc, rc, arg2])

                    class _SliceProp(Propagator):
                        def step(self, e3: Engine) -> None:
                            at = e3.read(lc, self.scope)
                            bt = e3.read(rc, self.scope)
                            if at is T.ANY or bt is T.ANY:
                                return
                            if isinstance(at, T.ConstantType):
                                at = T.parse_constant(T.INT, at.raw)
                            if isinstance(bt, T.ConstantType):
                                bt = T.parse_constant(T.INT, bt.raw)
                            if isinstance(at, T.SingletonType) and isinstance(bt, T.SingletonType):
                                e3.narrow(res2, T.SingletonType(T.STRING, s_str[int(at.value):int(bt.value)]), self.scope, "str.slice")
                                self.done = True
                    e2.spawn(_SliceProp(e2.next_prop_id(), sc2, "String.slice"), [lc, rc, res2])

                eng.narrow(
                    self.out,
                    T.ProcValueType(T.ArrowType(T.ANY, T.STRING, "=>>"), BuiltinProcImpl("String.slice", _wire_slice), "String.slice"),
                    self.scope,
                    "str.slice-proc",
                )
                self.done = True
                return
            if self.atom_name in (".startsWith", ".endsWith", ".contains"):
                op_nm = self.atom_name[1:]

                def _wire_str_pred(e2: Engine, sc2: Scope, arg2: Cell, res2: Cell, rev2: bool) -> None:
                    class _StrPredProp(Propagator):
                        def step(self, e3: Engine) -> None:
                            pt = e3.read(arg2, self.scope)
                            if pt is T.ANY:
                                return
                            if isinstance(pt, T.ConstantType):
                                pt = T.parse_constant(T.STRING, pt.raw)
                            if isinstance(pt, T.SingletonType) and isinstance(pt.value, str):
                                if op_nm == "startsWith":
                                    ok = s_str.startswith(pt.value)
                                elif op_nm == "endsWith":
                                    ok = s_str.endswith(pt.value)
                                else:
                                    ok = pt.value in s_str
                                e3.narrow(res2, T.SingletonType(T.BOOL, ok), self.scope, f"str.{op_nm}")
                                self.done = True
                    e2.spawn(_StrPredProp(e2.next_prop_id(), sc2, f"String.{op_nm}"), [arg2, res2])

                eng.narrow(
                    self.out,
                    T.ProcValueType(T.ArrowType(T.STRING, T.BOOL, "=>>"), BuiltinProcImpl(f"String.{op_nm}", _wire_str_pred), f"String.{op_nm}"),
                    self.scope,
                    f"str.{op_nm}-proc",
                )
                self.done = True
                return

        # 8. TypeConstructorType properties (e.g. `Dist.uniform`, `Dist.dirac`, `Dist.pushforward`),
        # including when intersected with its kind signature (`Dist : Type <=>> Type`)
        tc_t: Optional[T.TypeConstructorType] = None
        if isinstance(t, T.TypeConstructorType):
            tc_t = t
        elif isinstance(t, T.IntersectionType):
            for m in t.members:
                if isinstance(m, T.TypeConstructorType):
                    tc_t = m
                    break
        if tc_t is not None:
            prop_val = eng.lookup_type_property(tc_t, self.atom_name)
            if prop_val is None:
                prop_val = eng.lookup_type_property(T.SymbolicType(tc_t.name), self.atom_name)
            if prop_val is not None:
                eng.narrow(self.out, prop_val, self.scope, f"ctorprop:{self.atom_name}")
                self.done = True
                return
            eng.fail_scope(self.scope, f"no property '{self.atom_name}' on type constructor {tc_t.name}")
            return

        # 9. IntervalValueType fields (`iv.lo`, `iv.hi`, `iv.width`, `iv.mid`)
        if isinstance(t, T.IntervalValueType):
            if self.atom_name == ".lo":
                eng.narrow(self.out, T.make_float64_singleton(t.lo), self.scope, "interval.lo")
                self.done = True
                return
            if self.atom_name == ".hi":
                eng.narrow(self.out, T.make_float64_singleton(t.hi), self.scope, "interval.hi")
                self.done = True
                return
            if self.atom_name == ".width":
                eng.narrow(self.out, T.make_float64_singleton(t.hi - t.lo), self.scope, "interval.width")
                self.done = True
                return
            if self.atom_name == ".mid":
                eng.narrow(self.out, T.make_float64_singleton(0.5 * (t.lo + t.hi)), self.scope, "interval.mid")
                self.done = True
                return
            eng.fail_scope(self.scope, f"no field '{self.atom_name}' on {t.display()}")
            return

        # 10. TensorValueType fields (`T.rows`, `T.cols`, `T.rank`, `T.shape`, `T.variance`, `T.at`)
        if isinstance(t, T.TensorValueType):
            if self.atom_name == ".rank":
                eng.narrow(self.out, T.make_number_singleton(t.rank, T.NAT), self.scope, "tensor.rank")
                self.done = True
                return
            if self.atom_name == ".rows":
                if t.rank < 1:
                    eng.fail_scope(self.scope, f"rank-0 tensor has no .rows")
                else:
                    eng.narrow(self.out, T.make_number_singleton(t.shape[0], T.NAT), self.scope, "tensor.rows")
                self.done = True
                return
            if self.atom_name == ".cols":
                if t.rank < 1:
                    eng.fail_scope(self.scope, f"rank-0 tensor has no .cols")
                else:
                    cols = t.shape[1] if t.rank >= 2 else 1
                    eng.narrow(self.out, T.make_number_singleton(cols, T.NAT), self.scope, "tensor.cols")
                self.done = True
                return
            if self.atom_name == ".shape":
                elems = tuple(T.make_number_singleton(d, T.NAT) for d in t.shape)
                eng.narrow(self.out, T.SingletonType(T.ListType(T.NAT), elems), self.scope, "tensor.shape")
                self.done = True
                return
            if self.atom_name == ".variance":
                elems = tuple(T.SingletonType(T.STRING, v) for v in t.variance)
                eng.narrow(self.out, T.SingletonType(T.ListType(T.STRING), elems), self.scope, "tensor.variance")
                self.done = True
                return
            if self.atom_name == ".at":
                def _wire_tensor_at(e2: Engine, sc2: Scope, arg2: Cell, res2: Cell, rev2: bool) -> None:
                    class _TensorAtProp(Propagator):
                        def step(self, e3: Engine) -> None:
                            at_v = e3.read(arg2, self.scope)
                            if at_v is T.ANY:
                                return
                            if isinstance(at_v, T.SingletonType) and isinstance(at_v.base, T.ListType):
                                raw_idxs = at_v.value
                            elif isinstance(at_v, T.TupleType):
                                raw_idxs = at_v.members
                            else:
                                raw_idxs = (at_v,)
                            if any(m is T.ANY for m in raw_idxs):
                                return
                            idxs: List[int] = []
                            for m in raw_idxs:
                                if isinstance(m, T.ConstantType):
                                    pm = T.parse_constant(T.NAT, m.raw)
                                    if isinstance(pm, T.SingletonType) and isinstance(pm.value, int):
                                        idxs.append(pm.value)
                                        continue
                                elif isinstance(m, T.SingletonType) and isinstance(m.value, int):
                                    idxs.append(m.value)
                                    continue
                                e3.fail_scope(self.scope, f"tensor index must be Nat, got {m.display()}")
                                self.done = True
                                return
                            if len(idxs) != t.rank:
                                e3.fail_scope(self.scope, f"expected {t.rank} indices for shape {t.shape}, got {len(idxs)}")
                                self.done = True
                                return
                            for ax, (ix, dim) in enumerate(zip(idxs, t.shape)):
                                if ix < 0 or ix >= dim:
                                    e3.fail_scope(self.scope, f"index {ix} out of bounds for axis {ax} (size {dim})")
                                    self.done = True
                                    return
                            e3.narrow(res2, T.make_float64_singleton(t.get_entry(tuple(idxs))), self.scope, "tensor.at")
                            self.done = True
                    e2.spawn(_TensorAtProp(e2.next_prop_id(), sc2, "Tensor.at"), [arg2, res2])

                eng.narrow(
                    self.out,
                    T.ProcValueType(T.ArrowType(T.ANY, T.FLOAT64, "=>"), BuiltinProcImpl("Tensor.at", _wire_tensor_at), "at"),
                    self.scope,
                    "tensor.at-proc",
                )
                self.done = True
                return
            eng.fail_scope(self.scope, f"no field '{self.atom_name}' on {t.display()}")
            return

        # 11. CliffordAlgType properties (`VGA3.e1`, `PGA3.e032`, `PGA3.point`, `PGA3.rotor`, `PGA3.translator`, ...)
        alg_t: Optional[T.CliffordAlgType] = None
        if isinstance(t, T.CliffordAlgType):
            alg_t = t
        elif isinstance(t, T.TypeValueType) and isinstance(t.target, T.CliffordAlgType):
            alg_t = t.target
        if alg_t is not None:
            import wga as GA
            sig = alg_t.sig
            fn = self.field_name
            if fn == "p":
                eng.narrow(self.out, T.make_number_singleton(sig.p, T.NAT), self.scope, "ga.p")
                self.done = True
                return
            if fn == "q":
                eng.narrow(self.out, T.make_number_singleton(sig.q, T.NAT), self.scope, "ga.q")
                self.done = True
                return
            if fn == "r":
                eng.narrow(self.out, T.make_number_singleton(sig.r, T.NAT), self.scope, "ga.r")
                self.done = True
                return
            if fn == "dim":
                eng.narrow(self.out, T.make_number_singleton(sig.dim, T.NAT), self.scope, "ga.dim")
                self.done = True
                return
            if fn == "one":
                if alg_t.exact:
                    eng.narrow(self.out, T.ExactMultivectorValueType(sig, ((0, GA.CFRAC_ONE),)), self.scope, "ga.one")
                else:
                    eng.narrow(self.out, T.MultivectorValueType(sig, ((0, 1.0),)), self.scope, "ga.one")
                self.done = True
                return
            if fn == "I":
                if alg_t.exact:
                    eng.narrow(self.out, T.ExactMultivectorValueType(sig, ((sig.pseudoscalar_mask, GA.CFRAC_ONE),)), self.scope, "ga.I")
                else:
                    eng.narrow(self.out, T.MultivectorValueType(sig, ((sig.pseudoscalar_mask, 1.0),)), self.scope, "ga.I")
                self.done = True
                return
            # Indexed basis vector `.vec(k)` (1-based 1..dim, unambiguous for dim >= 10 like Cl(11,1)!)
            # and `.blade([i1, i2, ...])` for multi-digit basis blades!
            if fn in ("vec", "blade"):
                def _make_idx_blade(is_blade: bool):
                    def _wire_ib(e2: Engine, sc2: Scope, arg2: Cell, res2: Cell, rev2: bool) -> None:
                        class _IdxBladeProp(Propagator):
                            def step(self, e3: Engine) -> None:
                                av = e3.read(arg2, self.scope)
                                if av is T.ANY:
                                    return
                                def _as_int(w: T.WType) -> Optional[int]:
                                    if isinstance(w, T.ConstantType):
                                        pw = T.parse_constant(T.NAT, w.raw)
                                        if isinstance(pw, T.SingletonType) and isinstance(pw.value, int):
                                            return pw.value
                                        return None
                                    if isinstance(w, T.SingletonType) and isinstance(w.value, int):
                                        return w.value
                                    return None
                                if not is_blade:
                                    k = _as_int(av)
                                    if k is None:
                                        return
                                    bit = k if sig.r >= 1 else k - 1
                                    if bit < 0 or bit >= sig.dim:
                                        e3.fail_scope(self.scope, f"{sig.display()}.vec({k}) out of range")
                                        self.done = True
                                        return
                                    if alg_t.exact:
                                        e3.narrow(res2, T.ExactMultivectorValueType(sig, ((1 << bit, GA.CFRAC_ONE),)), self.scope, "ga.vec")
                                    else:
                                        e3.narrow(res2, T.MultivectorValueType(sig, ((1 << bit, 1.0),)), self.scope, "ga.vec")
                                    self.done = True
                                    return
                                if isinstance(av, T.SingletonType) and isinstance(av.base, T.ListType):
                                    raw_is = av.value
                                elif isinstance(av, T.TupleType):
                                    raw_is = av.members
                                else:
                                    raw_is = (av,)
                                if any(m is T.ANY for m in raw_is):
                                    return
                                ks = [_as_int(m) for m in raw_is]
                                if any(k is None for k in ks):
                                    return
                                if alg_t.exact:
                                    acc_e: GA.ExactTerms = ((0, GA.CFRAC_ONE),)
                                    for k in ks:
                                        assert k is not None
                                        bit = k if sig.r >= 1 else k - 1
                                        if bit < 0 or bit >= sig.dim:
                                            e3.fail_scope(self.scope, f"{sig.display()}.blade index {k} out of range")
                                            self.done = True
                                            return
                                        acc_e = GA.ega_gp(sig, acc_e, ((1 << bit, GA.CFRAC_ONE),))
                                    e3.narrow(res2, T.ExactMultivectorValueType(sig, acc_e), self.scope, "ga.blade")
                                else:
                                    acc_f: Tuple[Tuple[int, float], ...] = ((0, 1.0),)
                                    for k in ks:
                                        assert k is not None
                                        bit = k if sig.r >= 1 else k - 1
                                        if bit < 0 or bit >= sig.dim:
                                            e3.fail_scope(self.scope, f"{sig.display()}.blade index {k} out of range")
                                            self.done = True
                                            return
                                        acc_f = GA.ga_gp(sig, acc_f, ((1 << bit, 1.0),))
                                    e3.narrow(res2, T.MultivectorValueType(sig, acc_f), self.scope, "ga.blade")
                                self.done = True
                        e2.spawn(_IdxBladeProp(e2.next_prop_id(), sc2, f"{sig.display()}.{fn}"), [arg2, res2])
                    return _wire_ib
                eng.narrow(
                    self.out,
                    T.ProcValueType(T.ArrowType(T.ANY, T.MULTIVECTOR, "=>"), BuiltinProcImpl(f"{sig.display()}.{fn}", _make_idx_blade(fn == "blade")), fn),
                    self.scope,
                    f"ga.{fn}",
                )
                self.done = True
                return
            # Dynamic basis blade lookup: `e1`, `e12`, `e032`, `e123`, `e0123`, ...
            if fn.startswith("e") and len(fn) >= 2 and fn[1:].isdigit():
                label_to_bit = {sig.bit_label(b): b for b in range(sig.dim)}
                # For dim >= 10, exact single label like `e10`, `e11`, `e12` matches basis vector first!
                if sig.dim >= 10 and fn[1:] in label_to_bit:
                    bit = label_to_bit[fn[1:]]
                    if alg_t.exact:
                        eng.narrow(self.out, T.ExactMultivectorValueType(sig, ((1 << bit, GA.CFRAC_ONE),)), self.scope, f"ga.{fn}")
                    else:
                        eng.narrow(self.out, T.MultivectorValueType(sig, ((1 << bit, 1.0),)), self.scope, f"ga.{fn}")
                    self.done = True
                    return
                digits = list(fn[1:])
                if all(d in label_to_bit for d in digits):
                    if alg_t.exact:
                        acc_emv: GA.ExactTerms = ((0, GA.CFRAC_ONE),)
                        for d in digits:
                            acc_emv = GA.ega_gp(sig, acc_emv, ((1 << label_to_bit[d], GA.CFRAC_ONE),))
                        eng.narrow(self.out, T.ExactMultivectorValueType(sig, acc_emv), self.scope, f"ga.{fn}")
                    else:
                        acc_mv: Tuple[Tuple[int, float], ...] = ((0, 1.0),)
                        for d in digits:
                            acc_mv = GA.ga_gp(sig, acc_mv, ((1 << label_to_bit[d], 1.0),))
                        eng.narrow(self.out, T.MultivectorValueType(sig, acc_mv), self.scope, f"ga.{fn}")
                    self.done = True
                    return
            # Named PGA3 helpers: `.point`, `.dir`, `.plane`, `.translator`, `.rotor`
            if fn in ("point", "dir", "plane", "translator", "rotor", "scalar"):
                def _make_alg_helper(helper_name: str):
                    def _wire_h(e2: Engine, sc2: Scope, arg2: Cell, res2: Cell, rev2: bool) -> None:
                        class _GAHelperProp(Propagator):
                            def step(self, e3: Engine) -> None:
                                av = e3.read(arg2, self.scope)
                                if av is T.ANY:
                                    return
                                def _num(w: T.WType) -> Optional[float]:
                                    if isinstance(w, T.ConstantType):
                                        pw = T.parse_constant(T.FLOAT64, w.raw)
                                        if isinstance(pw, T.SingletonType) and isinstance(pw.value, (int, float)):
                                            return float(pw.value)
                                        return None
                                    if isinstance(w, T.SingletonType) and isinstance(w.value, (int, float, Fraction)):
                                        return float(w.value)
                                    return None
                                if helper_name == "scalar":
                                    v = _num(av)
                                    if v is not None:
                                        e3.narrow(res2, T.MultivectorValueType(sig, GA._clean_terms({0: v})), self.scope, "ga.scalar")
                                        self.done = True
                                    return
                                if helper_name == "rotor":
                                    if isinstance(av, T.TupleType) and len(av.members) == 2:
                                        th = _num(av.members[0])
                                        bv = av.members[1]
                                        if th is not None and isinstance(bv, T.MultivectorValueType) and bv.sig == sig:
                                            b2 = GA.ga_gp(sig, bv.terms, bv.terms)
                                            b_unit = bv.terms
                                            if len(b2) == 1 and b2[0][0] == 0 and abs(b2[0][1]) > 1e-13:
                                                b_unit = GA.ga_scale(bv.terms, 1.0 / math.sqrt(abs(b2[0][1])))
                                            rot = GA.ga_exp(sig, GA.ga_scale(b_unit, -0.5 * th))
                                            e3.narrow(res2, T.MultivectorValueType(sig, rot), self.scope, "ga.rotor")
                                            self.done = True
                                    return
                                # Extract numeric tuple/list coords
                                if isinstance(av, T.SingletonType) and isinstance(av.base, T.ListType):
                                    raw_cs = av.value
                                elif isinstance(av, T.TupleType):
                                    raw_cs = av.members
                                else:
                                    return
                                if any(m is T.ANY for m in raw_cs):
                                    return
                                cs = [_num(m) for m in raw_cs]
                                if any(c is None for c in cs):
                                    return
                                fcs = [c for c in cs if c is not None]
                                # PGA3 (p=3, q=0, r=1): bit0=e0, bit1=e1, bit2=e2, bit3=e3
                                # e123=14, e032=-e023=-13, e013=+11, e021=-e012=-7
                                # e01=3, e02=5, e03=9
                                if sig.p == 3 and sig.q == 0 and sig.r == 1:
                                    if helper_name == "point" and len(fcs) == 3:
                                        x, y, z = fcs
                                        terms = GA._clean_terms({14: 1.0, 13: -x, 11: y, 7: -z})
                                        e3.narrow(res2, T.MultivectorValueType(sig, terms), self.scope, "pga3.point")
                                        self.done = True
                                        return
                                    if helper_name == "dir" and len(fcs) == 3:
                                        x, y, z = fcs
                                        terms = GA._clean_terms({13: -x, 11: y, 7: -z})
                                        e3.narrow(res2, T.MultivectorValueType(sig, terms), self.scope, "pga3.dir")
                                        self.done = True
                                        return
                                    if helper_name == "plane" and len(fcs) == 4:
                                        a, b, c, d = fcs
                                        terms = GA._clean_terms({2: a, 4: b, 8: c, 1: d})
                                        e3.narrow(res2, T.MultivectorValueType(sig, terms), self.scope, "pga3.plane")
                                        self.done = True
                                        return
                                    if helper_name == "translator" and len(fcs) == 3:
                                        dx, dy, dz = fcs
                                        terms = GA._clean_terms({0: 1.0, 3: -0.5 * dx, 5: -0.5 * dy, 9: -0.5 * dz})
                                        e3.narrow(res2, T.MultivectorValueType(sig, terms), self.scope, "pga3.translator")
                                        self.done = True
                                        return
                                # PGA2 (p=2, q=0, r=1): bit0=e0, bit1=e1, bit2=e2
                                # e12=6, e02=5, e01=3; point(x,y) = e12 + x*e20 + y*e01 = e12 - x*e02 + y*e01
                                if sig.p == 2 and sig.q == 0 and sig.r == 1:
                                    if helper_name == "point" and len(fcs) == 2:
                                        x, y = fcs
                                        terms = GA._clean_terms({6: 1.0, 5: -x, 3: y})
                                        e3.narrow(res2, T.MultivectorValueType(sig, terms), self.scope, "pga2.point")
                                        self.done = True
                                        return
                                    if helper_name == "translator" and len(fcs) == 2:
                                        dx, dy = fcs
                                        terms = GA._clean_terms({0: 1.0, 3: -0.5 * dx, 5: -0.5 * dy})
                                        e3.narrow(res2, T.MultivectorValueType(sig, terms), self.scope, "pga2.translator")
                                        self.done = True
                                        return
                                e3.fail_scope(self.scope, f"{sig.display()}.{helper_name} incompatible with {len(fcs)} args")
                                self.done = True
                        e2.spawn(_GAHelperProp(e2.next_prop_id(), sc2, f"{sig.display()}.{helper_name}"), [arg2, res2])
                    return _wire_h
                eng.narrow(
                    self.out,
                    T.ProcValueType(T.ArrowType(T.ANY, T.MULTIVECTOR, "=>"), BuiltinProcImpl(f"{sig.display()}.{fn}", _make_alg_helper(fn)), fn),
                    self.scope,
                    f"ga.{fn}",
                )
                self.done = True
                return
            eng.fail_scope(self.scope, f"no property '{self.atom_name}' on Clifford algebra {sig.display()}")
            return

        # 12. MultivectorValueType fields (`.scalar`, `.norm`, `.reverse`, `.dual`, `.inv`, `.alg`)
        if isinstance(t, T.MultivectorValueType):
            import wga as GA
            fn = self.field_name
            if fn == "scalar":
                eng.narrow(self.out, T.make_float64_singleton(GA.ga_scalar(t.terms)), self.scope, "mv.scalar")
                self.done = True
                return
            if fn == "norm":
                eng.narrow(self.out, T.make_float64_singleton(GA.ga_norm(t.sig, t.terms)), self.scope, "mv.norm")
                self.done = True
                return
            if fn == "reverse":
                eng.narrow(self.out, T.MultivectorValueType(t.sig, GA.ga_reverse(t.terms)), self.scope, "mv.reverse")
                self.done = True
                return
            if fn == "dual":
                eng.narrow(self.out, T.MultivectorValueType(t.sig, GA.ga_dual(t.sig, t.terms)), self.scope, "mv.dual")
                self.done = True
                return
            if fn == "alg":
                eng.narrow(self.out, T.TypeValueType(T.CliffordAlgType(t.sig)), self.scope, "mv.alg")
                self.done = True
                return
            eng.fail_scope(self.scope, f"no field '{self.atom_name}' on {t.display()}")
            return

        # 12b. ExactMultivectorValueType fields (`.scalar`, `.reverse`, `.conj`, `.isZero`, `.alg`)
        if isinstance(t, T.ExactMultivectorValueType):
            import wga as GA
            fn = self.field_name
            if fn == "scalar":
                sc = GA.ega_scalar(t.terms)
                val_w: T.WType = T.make_number_singleton(sc.re) if sc.im == 0 else T.ExactComplexValueType(sc)
                eng.narrow(self.out, val_w, self.scope, "emv.scalar")
                self.done = True
                return
            if fn == "reverse":
                eng.narrow(self.out, T.ExactMultivectorValueType(t.sig, GA.ega_reverse(t.terms)), self.scope, "emv.reverse")
                self.done = True
                return
            if fn == "conj":
                eng.narrow(self.out, T.ExactMultivectorValueType(t.sig, GA.ega_conj(t.sig, t.terms)), self.scope, "emv.conj")
                self.done = True
                return
            if fn == "isZero":
                eng.narrow(self.out, T.SingletonType(T.BOOL, len(t.terms) == 0), self.scope, "emv.isZero")
                self.done = True
                return
            if fn == "alg":
                eng.narrow(self.out, T.TypeValueType(T.CliffordAlgType(t.sig, exact=True)), self.scope, "emv.alg")
                self.done = True
                return
            eng.fail_scope(self.scope, f"no field '{self.atom_name}' on {t.display()}")
            return

        # 13. PointValueType fields (`.dim`, `.coords`, `.x`, `.y`, `.z`)
        if isinstance(t, T.PointValueType):
            fn = self.field_name
            if fn == "dim":
                eng.narrow(self.out, T.make_number_singleton(t.dim, T.NAT), self.scope, "point.dim")
                self.done = True
                return
            if fn == "coords":
                elems = tuple(T.make_float64_singleton(c) for c in t.coords)
                eng.narrow(self.out, T.SingletonType(T.ListType(T.FLOAT64), elems), self.scope, "point.coords")
                self.done = True
                return
            if fn == "x" and t.dim >= 1:
                eng.narrow(self.out, T.make_float64_singleton(t.coords[0]), self.scope, "point.x")
                self.done = True
                return
            if fn == "y" and t.dim >= 2:
                eng.narrow(self.out, T.make_float64_singleton(t.coords[1]), self.scope, "point.y")
                self.done = True
                return
            if fn == "z" and t.dim >= 3:
                eng.narrow(self.out, T.make_float64_singleton(t.coords[2]), self.scope, "point.z")
                self.done = True
                return
            eng.fail_scope(self.scope, f"no field '{self.atom_name}' on {t.display()}")
            return

        # 14. QuantityValueType fields (`.dim`)
        if isinstance(t, T.QuantityValueType):
            if self.field_name == "dim":
                eng.narrow(self.out, T.SingletonType(T.STRING, T.format_si_dim(t.dim)), self.scope, "qty.dim")
                self.done = True
                return
            eng.fail_scope(self.scope, f"no field '{self.atom_name}' on {t.display()}")
            return

        # 15. List singleton fields (`.length`, `.at(i)`)
        if isinstance(t, T.SingletonType) and isinstance(t.base, T.ListType):
            fn = self.field_name
            if fn == "length":
                eng.narrow(self.out, T.make_number_singleton(len(t.value), T.NAT), self.scope, "list.length")
                self.done = True
                return
            if fn == "at":
                elems_list = t.value

                def _wire_list_at(e2: Engine, sc2: Scope, ac2: Cell, rc2: Cell, rev: bool) -> None:
                    class _ListAtProp(Propagator):
                        def step(self, e3: Engine) -> None:
                            av = e3.read(ac2, self.scope)
                            if av is T.ANY:
                                return
                            idx: Optional[int] = None
                            if isinstance(av, T.ConstantType):
                                p = T.parse_constant(T.INT, av.raw)
                                if isinstance(p, T.SingletonType) and isinstance(p.value, int):
                                    idx = p.value
                            elif isinstance(av, T.SingletonType) and isinstance(av.value, int) and av.base in (T.NAT, T.INT):
                                idx = av.value
                            if idx is not None:
                                if not (0 <= idx < len(elems_list)):
                                    e3.fail_scope(self.scope, f"list index {idx} out of range (length {len(elems_list)})")
                                else:
                                    e3.narrow(rc2, elems_list[idx], self.scope, "list.at")
                                self.done = True
                    e2.spawn(_ListAtProp(e2.next_prop_id(), sc2, "list.at"), [ac2, rc2])

                eng.narrow(
                    self.out,
                    T.ProcValueType(T.ArrowType(T.NAT, t.base.elem, "=>"), BuiltinProcImpl("list.at", _wire_list_at), "list.at"),
                    self.scope,
                    "list.at",
                )
                self.done = True
                return
            eng.fail_scope(self.scope, f"no field '{self.atom_name}' on {t.display()}")
            return

        # 16. BosonicString oscillator algebra (`OscAlgType`) & `OscValueType`
        osc_alg = (
            t
            if isinstance(t, T.OscAlgType)
            else (t.target if isinstance(t, T.TypeValueType) and isinstance(t.target, T.OscAlgType) else None)
        )
        if osc_alg is not None:
            import wsym as S
            sig_o = osc_alg.sig
            fn = self.field_name
            if fn == "dim":
                eng.narrow(self.out, T.make_number_singleton(sig_o.dim, T.NAT), self.scope, "osc.dim")
                self.done = True
                return
            if fn == "one":
                eng.narrow(self.out, T.OscValueType(sig_o, S.osc_scalar(S.CFRAC_ONE)), self.scope, "osc.one")
                self.done = True
                return
            if fn in ("alpha", "L"):
                helper_n = fn

                def _wire_osc_helper(e2: Engine, sc2: Scope, ac2: Cell, rc2: Cell, rev: bool) -> None:
                    class _OscHProp(Propagator):
                        def step(self, e3: Engine) -> None:
                            av = e3.read(ac2, self.scope)
                            if av is T.ANY:
                                return
                            def _ex_i(x: T.WType) -> Optional[int]:
                                if isinstance(x, T.ConstantType):
                                    p = T.parse_constant(T.INT, x.raw)
                                    return p.value if isinstance(p, T.SingletonType) and isinstance(p.value, int) else None
                                if isinstance(x, T.SingletonType) and isinstance(x.value, int) and x.base in (T.NAT, T.INT):
                                    return x.value
                                return None
                            if isinstance(av, T.TupleType) and len(av.members) == 2:
                                i1, i2 = _ex_i(av.members[0]), _ex_i(av.members[1])
                                if i1 is None or i2 is None:
                                    return
                                if helper_n == "alpha":
                                    if not (1 <= i1 <= sig_o.dim):
                                        e3.fail_scope(self.scope, f"oscillator index mu={i1} out of range 1..{sig_o.dim}")
                                    else:
                                        e3.narrow(rc2, T.OscValueType(sig_o, S.osc_alpha(i1, i2)), self.scope, "osc.alpha")
                                else:
                                    e3.narrow(rc2, T.OscValueType(sig_o, S.osc_virasoro(sig_o, i1, i2)), self.scope, "osc.L")
                                self.done = True
                    e2.spawn(_OscHProp(e2.next_prop_id(), sc2, f"osc.{helper_n}"), [ac2, rc2])

                eng.narrow(
                    self.out,
                    T.ProcValueType(T.ArrowType(T.ANY, T.ANY, "=>"), BuiltinProcImpl(f"osc.{helper_n}", _wire_osc_helper), f"osc.{helper_n}"),
                    self.scope,
                    f"osc.{helper_n}",
                )
                self.done = True
                return
            eng.fail_scope(self.scope, f"no field '{self.atom_name}' on {t.display()}")
            return

        if isinstance(t, T.OscValueType):
            import wsym as S
            fn = self.field_name
            if fn == "isZero":
                eng.narrow(self.out, T.SingletonType(T.BOOL, len(t.terms) == 0), self.scope, "oscv.isZero")
                self.done = True
                return
            if fn == "vev":
                cf = S.osc_vev(t.terms)
                out_w = T.make_number_singleton(cf.re) if cf.im == 0 else T.ExactComplexValueType(cf)
                eng.narrow(self.out, out_w, self.scope, "oscv.vev")
                self.done = True
                return
            eng.fail_scope(self.scope, f"no field '{self.atom_name}' on {t.display()}")
            return

        # 17. Virasoro algebra (`VirAlgType`) & `VirValueType`
        vir_alg = (
            t
            if isinstance(t, T.VirAlgType)
            else (t.target if isinstance(t, T.TypeValueType) and isinstance(t.target, T.VirAlgType) else None)
        )
        if vir_alg is not None:
            import wsym as S
            c_ch = vir_alg.c_charge
            fn = self.field_name
            if fn == "c":
                out_c = T.make_number_singleton(c_ch.re) if c_ch.im == 0 else T.ExactComplexValueType(c_ch)
                eng.narrow(self.out, out_c, self.scope, "vir.c")
                self.done = True
                return
            if fn == "one":
                eng.narrow(self.out, T.VirValueType(c_ch, S.vir_scalar(S.CFRAC_ONE)), self.scope, "vir.one")
                self.done = True
                return
            if fn == "L":
                def _wire_vir_L(e2: Engine, sc2: Scope, ac2: Cell, rc2: Cell, rev: bool) -> None:
                    class _VirLProp(Propagator):
                        def step(self, e3: Engine) -> None:
                            av = e3.read(ac2, self.scope)
                            if av is T.ANY:
                                return
                            m_val: Optional[int] = None
                            if isinstance(av, T.ConstantType):
                                p = T.parse_constant(T.INT, av.raw)
                                if isinstance(p, T.SingletonType) and isinstance(p.value, int):
                                    m_val = p.value
                            elif isinstance(av, T.SingletonType) and isinstance(av.value, int) and av.base in (T.NAT, T.INT):
                                m_val = av.value
                            if m_val is not None:
                                e3.narrow(rc2, T.VirValueType(c_ch, S.vir_gen(m_val)), self.scope, "vir.L")
                                self.done = True
                    e2.spawn(_VirLProp(e2.next_prop_id(), sc2, "vir.L"), [ac2, rc2])

                eng.narrow(
                    self.out,
                    T.ProcValueType(T.ArrowType(T.INT, T.ANY, "=>"), BuiltinProcImpl("vir.L", _wire_vir_L), "vir.L"),
                    self.scope,
                    "vir.L",
                )
                self.done = True
                return
            eng.fail_scope(self.scope, f"no field '{self.atom_name}' on {t.display()}")
            return

        if isinstance(t, T.VirValueType):
            if self.field_name == "isZero":
                eng.narrow(self.out, T.SingletonType(T.BOOL, len(t.terms) == 0), self.scope, "virv.isZero")
                self.done = True
                return
            eng.fail_scope(self.scope, f"no field '{self.atom_name}' on {t.display()}")
            return


# ---------------------------------------------------------------------------
# Combine (`+`) and Fallback (`~`) Speculative Propagator
# ---------------------------------------------------------------------------

class CombineCallProp(Propagator):
    """Runs `(left + right)(arg) -> res` or `(left ~ right)(arg) -> res` in forked child Scopes!

    Crucial compile-time vs runtime rule:
      - Each branch runs in its own copy-on-write child `Scope`.
      - A branch is *unconditional* when it succeeded without strictly narrowing
        `arg_cell` beyond what the parent already knows.
      - In `+`:
          * If one branch fails -> commit the surviving branch!
          * If both fail -> fail parent scope!
          * If both succeed unconditionally -> intersect their outputs (fail on disagreement!).
          * If branches are still conditional (waiting on abstract `arg_cell`) ->
            conservatively narrow `res_cell` to `join(res_L, res_R)` and keep waiting
            on `arg_cell` and `res_cell`!
      - In `~`:
          * If left fails -> activate right in parent scope!
          * If left succeeds unconditionally (no active failure-prone guards and
            didn't narrow `arg_cell` beyond parent) -> commit left, discard right!
          * If left is conditional (narrowed `arg_cell`) -> wait for `arg_cell` to
            narrow further (and conservatively expose `join(res_L, res_R)` if helpful)!
    """

    def __init__(
        self,
        pid: int,
        scope: Scope,
        comb: CombinedProcImpl,
        arg_cell: Cell,
        res_cell: Cell,
        reversed_dir: bool = False,
    ) -> None:
        super().__init__(pid, scope, name=f"Combine({comb.mode})")
        self.comb = comb
        self.arg_cell = arg_cell
        self.res_cell = res_cell
        self.reversed_dir = reversed_dir
        self.scope_l: Optional[Scope] = None
        self.scope_r: Optional[Scope] = None
        self._right_spawned = False

    def _spawn_left(self, eng: Engine) -> None:
        if self.scope_l is not None:
            return
        self.scope_l = eng.new_scope(self.scope, name=f"{self.comb.mode}L")
        self.scope_l.watch_failure(self)
        wire_call_known(eng, self.scope_l, self.comb.left, self.arg_cell, self.res_cell, self.reversed_dir)
        # Watch res_cell in scope_l so we wake when left narrows output
        self.res_cell.subscribe(self)

    def _spawn_right(self, eng: Engine) -> None:
        if self.scope_r is not None:
            return
        self._right_spawned = True
        self.scope_r = eng.new_scope(self.scope, name=f"{self.comb.mode}R")
        self.scope_r.watch_failure(self)
        wire_call_known(eng, self.scope_r, self.comb.right, self.arg_cell, self.res_cell, self.reversed_dir)
        self.res_cell.subscribe(self)

    def _branch_narrowed_arg(self, eng: Engine, branch: Scope) -> bool:
        parent_arg = eng.read(self.arg_cell, self.scope)
        branch_arg = eng.read(self.arg_cell, branch)
        return branch_arg != parent_arg

    def step(self, eng: Engine) -> None:
        if self.comb.mode == "~":
            self._step_fallback(eng)
        else:
            self._step_plus(eng)

    def _step_fallback(self, eng: Engine) -> None:
        if self.scope_l is None:
            self._spawn_left(eng)
            return  # Let left's propagators run first!

        assert self.scope_l is not None
        if self.scope_l.is_failed():
            # Left failed -> run right directly in parent scope!
            self.done = True
            wire_call_known(eng, self.scope, self.comb.right, self.arg_cell, self.res_cell, self.reversed_dir)
            return

        # Did left finish cleanly without restricting arg_cell beyond parent?
        left_narrowed_arg = self._branch_narrowed_arg(eng, self.scope_l)
        left_res = eng.read(self.res_cell, self.scope_l)
        left_active = self.scope_l.has_active_propagators()

        if not left_narrowed_arg and not left_active:
            # Unconditional success of left -> commit left and discard right!
            eng.commit_scope(self.scope_l, self.scope)
            self.done = True
            return

        # If left hasn't failed yet AND arg_cell is concrete singleton, wait for left's
        # propagators to finish (we'll be re-woken if left fails or narrows res_cell).
        if not left_narrowed_arg and left_active:
            # If left already narrowed res_cell to a singleton and all guards passed
            # wait one cycle for any remaining propagators in scope_l.
            return

        # Otherwise arg_cell is still abstract and left is conditional (narrowed arg_cell):
        # spawn right speculatively to compute upper-bound `join(res_L, res_R)` while waiting!
        if not self._right_spawned:
            self._spawn_right(eng)
            return
        assert self.scope_r is not None
        if self.scope_r.is_failed():
            # Only left can ever succeed! Commit left.
            eng.commit_scope(self.scope_l, self.scope)
            self.done = True
            return
        if not self.scope_l.has_active_propagators() and not self.scope_r.has_active_propagators():
            r_l = eng.read(self.res_cell, self.scope_l)
            r_r = eng.read(self.res_cell, self.scope_r)
            if r_l is not T.ANY and r_r is not T.ANY:
                eng.narrow(self.res_cell, T.join(r_l, r_r), self.scope, "~-join")

    def _step_plus(self, eng: Engine) -> None:
        if self.scope_l is None or self.scope_r is None:
            self._spawn_left(eng)
            self._spawn_right(eng)
            return  # Let both branches execute in the worklist first!

        l_fail = self.scope_l.is_failed()
        r_fail = self.scope_r.is_failed()

        if l_fail and r_fail:
            eng.fail_scope(self.scope, "both branches of '+' failed")
            self.done = True
            return

        if l_fail and not r_fail:
            if not self.scope_r.has_active_propagators():
                eng.commit_scope(self.scope_r, self.scope)
                self.done = True
            else:
                # Forward progress from sole survivor right away!
                eng.narrow(self.res_cell, eng.read(self.res_cell, self.scope_r), self.scope, "+R-only")
                eng.narrow(self.arg_cell, eng.read(self.arg_cell, self.scope_r), self.scope, "+R-arg")
            return

        if r_fail and not l_fail:
            if not self.scope_l.has_active_propagators():
                eng.commit_scope(self.scope_l, self.scope)
                self.done = True
            else:
                eng.narrow(self.res_cell, eng.read(self.res_cell, self.scope_l), self.scope, "+L-only")
                eng.narrow(self.arg_cell, eng.read(self.arg_cell, self.scope_l), self.scope, "+L-arg")
            return

        # Neither failed yet!
        l_cond = self._branch_narrowed_arg(eng, self.scope_l)
        r_cond = self._branch_narrowed_arg(eng, self.scope_r)
        l_active = self.scope_l.has_active_propagators()
        r_active = self.scope_r.has_active_propagators()

        r_l = eng.read(self.res_cell, self.scope_l)
        r_r = eng.read(self.res_cell, self.scope_r)
        a_l = eng.read(self.arg_cell, self.scope_l)
        a_r = eng.read(self.arg_cell, self.scope_r)

        if not l_active and not r_active and ((not l_cond and not r_cond) or a_l == a_r):
            # Both branches succeeded on the exact same input -> must AGREE!
            agreed = T.meet(r_l, r_r)
            if agreed is T.EMPTY:
                eng.fail_scope(
                    self.scope,
                    f"combined ('+') procedures disagreed: {r_l.display()} vs {r_r.display()}",
                )
                self.done = True
                return
            eng.narrow(self.arg_cell, a_l, self.scope, "+-agree-arg")
            eng.narrow(self.res_cell, agreed, self.scope, "+-agree")
            self.done = True
            return

        # If one or both branches are conditional (input is still abstract),
        # safely narrow `res_cell` to `join(r_l, r_r)` and keep waiting on `arg_cell`!
        if r_l is not T.ANY and r_r is not T.ANY:
            eng.narrow(self.res_cell, T.join(r_l, r_r), self.scope, "+-join")


# ---------------------------------------------------------------------------
# Main Procedure Call Propagator (`fn(arg) -> res`)
# ---------------------------------------------------------------------------

class CallProp(Propagator):
    """Outer-inwards procedure call actor wired to `(fn_cell, arg_cell, res_cell)`.

    Waits until `fn_cell` narrows enough to dispatch, then replaces itself with
    the appropriate target propagator network (closure instantiation, builtin,
    combine, type property/constraint, or field access).
    """

    def __init__(
        self,
        pid: int,
        scope: Scope,
        fn_cell: Cell,
        arg_cell: Cell,
        res_cell: Cell,
        reversed_dir: bool = False,
    ) -> None:
        super().__init__(pid, scope, name=f"Call({fn_cell.name})")
        self.fn_cell = fn_cell
        self.arg_cell = arg_cell
        self.res_cell = res_cell
        self.reversed_dir = reversed_dir

    def step(self, eng: Engine) -> None:
        fn_t = eng.read(self.fn_cell, self.scope)
        if fn_t is T.ANY:
            return  # Wait for function to become known!

        if isinstance(fn_t, T.SymbolicType):
            eng.narrow(self.res_cell, T.SymbolicType(f"{fn_t.name}(...)"), self.scope, "sym-call")
            self.done = True
            return

        # Atom lookup (`target .field`)?
        arg_t = eng.read(self.arg_cell, self.scope)
        if isinstance(arg_t, T.SingletonType) and arg_t.base is T.ATOM:
            self.done = True
            eng.spawn(
                FieldAccessProp(eng.next_prop_id(), self.scope, self.fn_cell, arg_t.value, self.res_cell),
                [self.fn_cell, self.res_cell],
            )
            return
        if isinstance(arg_t, T.ConstantType) and T.is_atom_literal(arg_t.raw):
            eng.narrow(self.arg_cell, T.SingletonType(T.ATOM, arg_t.raw), self.scope, "atom-arg")
            self.done = True
            eng.spawn(
                FieldAccessProp(eng.next_prop_id(), self.scope, self.fn_cell, arg_t.raw, self.res_cell),
                [self.fn_cell, self.res_cell],
            )
            return

        # Known callable: ProcValueType
        if isinstance(fn_t, T.ProcValueType):
            self.done = True
            wire_call_known(eng, self.scope, fn_t, self.arg_cell, self.res_cell, self.reversed_dir)
            return

        # Callable StreamValueType (`s()` / `s(unit)` matches `Stream(X) = Unit => X * Stream(X)`)
        if isinstance(fn_t, T.StreamValueType):
            if arg_t is T.ANY:
                return
            if arg_t is not T.UNIT and not T.is_subtype(arg_t, T.UNIT):
                eng.fail_scope(self.scope, f"calling Stream expects Unit argument (), got {arg_t.display()}")
                self.done = True
                return
            st, val, nxt = step_stream(eng, self.scope, fn_t.state)
            if st == "error":
                eng.fail_scope(self.scope, f"stream error: {val}")
            elif st == "done":
                eng.fail_scope(self.scope, "stream exhausted (end of stream)")
            else:
                nxt_stream = T.StreamValueType(fn_t.elem, fn_t.is_action, eng.next_stream_id(), nxt, fn_t.label)
                eng.narrow(self.res_cell, T.make_tuple_type([val, nxt_stream]), self.scope, "stream-call")
            self.done = True
            return

        # TypeConstructorType (List(X), Tuple[...], Set(X), Assignable(X), Pointer(X)),
        # including when intersected with its kind signature (`Assignable : Type <=>> Type`)
        tc_fn: Optional[T.TypeConstructorType] = None
        if isinstance(fn_t, T.TypeConstructorType):
            tc_fn = fn_t
        elif isinstance(fn_t, T.IntersectionType):
            for m in fn_t.members:
                if isinstance(m, T.TypeConstructorType):
                    tc_fn = m
                    break
        if tc_fn is not None:
            if arg_t is T.ANY:
                return  # Wait for type argument!
            if isinstance(arg_t, T.TypeValueType):
                if tc_fn.name == "Assignable" and isinstance(arg_t.target, (T.AssignableType, T.AssignableRefType)):
                    eng.fail_scope(
                        self.scope,
                        "Assignable(Assignable(X)) is forbidden (ambiguous double dereference); "
                        "use Assignable(Pointer(X)) or Pointer(Pointer(X)) instead",
                    )
                    self.done = True
                    return
                constructed = tc_fn.ctor(arg_t.target)
                eng.narrow(self.res_cell, T.TypeValueType(constructed), self.scope, f"ctor:{tc_fn.name}")
                self.done = True
                return
            if isinstance(arg_t, T.SymbolicType):
                eng.narrow(self.res_cell, T.TypeValueType(T.SymbolicType(f"{tc_fn.name}({arg_t.name})")), self.scope)
                self.done = True
                return
            # Tuple of types for multi-parameter constructors like `Map(K, V)`
            if isinstance(arg_t, T.TupleType) and all(isinstance(m, (T.TypeValueType, T.SymbolicType)) for m in arg_t.members):
                elem_types = [m.target if isinstance(m, T.TypeValueType) else m for m in arg_t.members]
                constructed = tc_fn.ctor(T.make_tuple_type(elem_types))
                eng.narrow(self.res_cell, T.TypeValueType(constructed), self.scope, f"ctor:{tc_fn.name}")
                self.done = True
                return
            # List of types for Tuple[...]
            if isinstance(arg_t, T.SingletonType) and isinstance(arg_t.base, T.ListType):
                elem_types = [
                    e.target if isinstance(e, T.TypeValueType) else e
                    for e in arg_t.value
                ]
                constructed = tc_fn.ctor(T.make_tuple_type(elem_types))
                eng.narrow(self.res_cell, T.TypeValueType(constructed), self.scope, f"ctor:{tc_fn.name}")
                self.done = True
                return
            return

        # TypeValueType called with non-atom value: `T(x)` constrains `x : T` and returns `T`!
        if isinstance(fn_t, T.TypeValueType):
            if arg_t is T.ANY:
                # Could still turn out to be an atom property lookup! Wait unless out is constrained,
                # OR wait until arg narrows.
                return
            eng.narrow(self.arg_cell, fn_t.target, self.scope, f"type-constrain:{fn_t.target.display()}")
            eng.narrow(self.res_cell, fn_t, self.scope, "type-call-ret")
            self.done = True
            return

        # ArrowType (abstract procedure without concrete body yet): enforce signature!
        if isinstance(fn_t, T.ArrowType):
            if not self.reversed_dir:
                eng.narrow(self.arg_cell, fn_t.domain, self.scope, "arrow-dom")
                eng.narrow(self.res_cell, fn_t.codomain, self.scope, "arrow-cod")
            else:
                eng.narrow(self.arg_cell, fn_t.codomain, self.scope, "arrow-rev-dom")
                eng.narrow(self.res_cell, fn_t.domain, self.scope, "arrow-rev-cod")
            return  # Stay subscribed in case fn_cell narrows further to a ProcValueType!

        # NamespaceType waits for atom arg (handled above once arg narrows)
        if isinstance(fn_t, (T.NamespaceType, T.StructureType, T.StructureValueType)):
            return


# ---------------------------------------------------------------------------
# Closure Instantiation (with Outer-Inwards Signature & Recursion Guard)
# ---------------------------------------------------------------------------

class ClosureCallProp(Propagator):
    """Outer-inwards closure application actor.

    Step 1 (always): enforces `in_cell <= domain` and `out_cell <= codomain`.
    Step 2: expands the closure body into the current scope once safe (avoiding
    infinite compile-time unfolding of recursive calls on abstract arguments —
    if recursive with no concrete narrowing yet, it waits on `in_cell`/`out_cell`!).
    """

    def __init__(
        self,
        pid: int,
        scope: Scope,
        proc: T.ProcValueType,
        impl: ClosureImpl,
        in_cell: Cell,
        out_cell: Cell,
        call_depth_key: Tuple[int, int],
    ) -> None:
        super().__init__(pid, scope, name=f"ClosureCall({impl.name})")
        self.proc = proc
        self.impl = impl
        self.in_cell = in_cell
        self.out_cell = out_cell
        self.call_depth_key = call_depth_key
        self._signature_applied = False
        self._expanded = False

    def step(self, eng: Engine) -> None:
        if not self._signature_applied:
            self._signature_applied = True
            dom = self.proc.arrow.domain
            in_t = eng.read(self.in_cell, self.scope)
            # Implicit Algol 68 dereferencing (`Assignable(X) convertsTo X`) on closure argument!
            if (
                isinstance(in_t, T.AssignableRefType)
                and dom is not T.ANY
                and not isinstance(dom, (T.AssignableType, T.AssignableRefType, T.SymbolicType))
                and T.meet(in_t.elem, dom) is not T.EMPTY
            ):
                val = eng.read_ref(in_t, self.scope)
                if val is None:
                    if not self.scope.is_failed():
                        eng.fail_scope(self.scope, f"read of uninitialized Assignable {in_t.display()}")
                    self.done = True
                    return
                wval = val if isinstance(val, T.WType) else getattr(val, "abstract_type", T.ANY)
                self.in_cell = eng.new_cell(f"deref({self.in_cell.name})", wval, self.scope)
            eng.narrow(self.in_cell, dom, self.scope, f"dom:{self.impl.name}")
            eng.narrow(self.out_cell, self.proc.arrow.codomain, self.scope, f"cod:{self.impl.name}")
            if self.scope.is_failed():
                self.done = True
                return

        if self._expanded:
            self.done = True
            return

        # Recursion guard: count how many times this exact closure AST is already
        # active on the current scope lineage. If >= 1 and neither in_cell nor
        # out_cell has narrowed to a concrete value/literal, WAIT instead of diverging!
        node_id = id(self.impl.node)
        active_depth = _active_closure_depth(self.scope, node_id)
        in_t = eng.read(self.in_cell, self.scope)
        out_t = eng.read(self.out_cell, self.scope)

        def _is_concrete_arg(x: T.WType) -> bool:
            if isinstance(x, T.ConstantType):
                return True
            if isinstance(x, T.TupleType):
                return all(_is_concrete_arg(m) for m in x.members)
            return T.is_singleton(x)

        if active_depth >= 1 and not (_is_concrete_arg(in_t) or _is_concrete_arg(out_t)):
            # Wait for either in_cell or out_cell to narrow before unfolding recursion!
            return
        if active_depth >= 64:
            eng.fail_scope(self.scope, f"recursion depth limit exceeded in {self.impl.name}")
            self.done = True
            return

        self._expanded = True
        self.done = True
        _instantiate_closure_body(eng, self.scope, self.impl, self.in_cell, self.out_cell)


# Track active closure AST ids per scope chain (lightweight attribute on Scope)
def _active_closure_depth(scope: Scope, node_id: int) -> int:
    count = 0
    cur: Optional[Scope] = scope
    while cur is not None:
        ids = getattr(cur, "_active_closures", None)
        if ids is not None:
            count += ids.count(node_id)
        cur = cur.parent
    return count


def _record_active_closure(scope: Scope, node_id: int) -> None:
    ids = getattr(scope, "_active_closures", None)
    if ids is None:
        ids = []
        setattr(scope, "_active_closures", ids)
    ids.append(node_id)


class ParamDefCallProp(Propagator):
    """Instantiates a declarative parameterized definition `F(p1, p2, ...) = body` once arguments narrow."""

    def __init__(self, pid: int, scope: Scope, impl: ParamDefImpl, arg_cell: Cell, res_cell: Cell) -> None:
        super().__init__(pid, scope, name=f"ParamDef({impl.name})")
        self.impl = impl
        self.arg_cell = arg_cell
        self.res_cell = res_cell

    def step(self, eng: Engine) -> None:
        at = eng.read(self.arg_cell, self.scope)
        if at is T.ANY:
            return  # Wait for argument(s) to arrive!
        self.done = True
        local_env = self.impl.env_dict()
        if len(self.impl.params) == 1:
            pname, ptype_ast = self.impl.params[0]
            local_env[pname] = self.arg_cell
            if ptype_ast is not None:
                pt = _extract_header_type(ptype_ast, local_env, eng, self.scope)
                if pt not in (T.TYPE, T.CLASS, T.ANY) and not isinstance(pt, T.SymbolicType):
                    eng.narrow(self.arg_cell, pt, self.scope, f"pdef-arg:{pname}")
        else:
            p_cells = [eng.new_cell(p[0]) for p in self.impl.params]
            eng.spawn(TupleProp(eng.next_prop_id(), self.scope, p_cells, self.arg_cell), [*p_cells, self.arg_cell])
            # Synchronously split if arg_cell already holds a TupleType so immediately compiled body sees concrete types!
            if isinstance(at, T.TupleType) and len(at.members) == len(p_cells):
                for pc, mt in zip(p_cells, at.members):
                    eng.narrow(pc, mt, self.scope, "pdef-tup")
            for (pname, ptype_ast), pc in zip(self.impl.params, p_cells):
                local_env[pname] = pc
                if ptype_ast is not None:
                    pt = _extract_header_type(ptype_ast, local_env, eng, self.scope)
                    if pt not in (T.TYPE, T.CLASS, T.ANY) and not isinstance(pt, T.SymbolicType):
                        eng.narrow(pc, pt, self.scope, f"pdef-arg:{pname}")
        compile_expr(self.impl.body, local_env, eng, self.scope, self.res_cell, name_hint=self.impl.name)


def wire_call_known(
    eng: Engine,
    scope: Scope,
    fn_t: T.WType,
    arg_cell: Cell,
    res_cell: Cell,
    reversed_dir: bool = False,
) -> None:
    """Wire a known callable `fn_t` to `(arg_cell, res_cell)` in `scope`."""
    if not isinstance(fn_t, T.ProcValueType):
        fn_c = eng.new_cell("fn", fn_t, scope)
        eng.spawn(CallProp(eng.next_prop_id(), scope, fn_c, arg_cell, res_cell, reversed_dir), [fn_c, arg_cell, res_cell])
        return

    impl = fn_t.impl
    if isinstance(impl, ReversedProcImpl):
        wire_call_known(eng, scope, impl.inner, arg_cell, res_cell, not reversed_dir)
        return

    if isinstance(impl, BuiltinProcImpl):
        impl.wire(eng, scope, arg_cell, res_cell, reversed_dir)
        return

    if isinstance(impl, CombinedProcImpl):
        eng.spawn(
            CombineCallProp(eng.next_prop_id(), scope, impl, arg_cell, res_cell, reversed_dir),
            [arg_cell, res_cell],
        )
        return

    if isinstance(impl, ParamDefImpl):
        eng.spawn(
            ParamDefCallProp(eng.next_prop_id(), scope, impl, arg_cell, res_cell),
            [arg_cell, res_cell],
        )
        return

    if isinstance(impl, ClosureImpl):
        # Forward: (arg -> in_cell, res -> out_cell).
        # Backward (`reversed_dir=True`): SWAP (arg -> out_cell, res -> in_cell)!
        in_c, out_c = (res_cell, arg_cell) if reversed_dir else (arg_cell, res_cell)
        eng.spawn(
            ClosureCallProp(
                eng.next_prop_id(),
                scope,
                fn_t,
                impl,
                in_c,
                out_c,
                (id(impl.node), scope.id),
            ),
            [in_c, out_c],
        )
        return


# ---------------------------------------------------------------------------
# Pattern Binding in Decorated Closure Headers (`Nat`n`, `Complex`z * Complex`w`, `Nat 0`, `Nat(`m+1)`)
# ---------------------------------------------------------------------------

def _is_op_call(node: A.AstNode, op_id: str) -> bool:
    return (
        isinstance(node, A.AstCall)
        and isinstance(node.funct(), A.AstIdentifier)
        and node.funct().identifier == op_id
    )


OP_PRODUCT = '{(80)["*" repeating1 prepend](80)}'
OP_SCIW_MULDIV = '{(80)["*"|"/" repeating1 prepend](80)}'
OP_SPECIFY_TYPE = '{(48)[":," repeating0 prepend]() [":"] (47)}'
OP_ADD = '{(75)["+"](75)}'
OP_SUB = '{(75)["-"](76)}'
OP_MUL = '{(80)["×"](80)}'
OP_DIV = '{(80)["/"](81)}'
OP_POW = '{(85)["^"](84)}'
OP_PIPE = '{(30)["|"](29)}'
OP_FALLBACK = '{(74)["~"](74)}'
OP_SUBSET = '{(90)["//"](91)}'
OP_AT = '{["@"](95)}'
OP_COMMA = '{(40)["," repeating1 prepend](40)}'
OP_ONE_TUPLE = '{[","] (41)}'
OP_LIST_LIT = '{["["] () ["," repeating0 prepend] () ["]"]}'
OP_LIST_CONS = '{["["] () ["|"] () ["]"]}'
OP_EMPTY_LIST = '{["["] ["]"]}'
OP_UNIT = '{["("] [")"]}'
OP_REV = '{(95)["⁻¹"]}'
OP_NAMED_VAL = '{(72)["->"](71)}'
OP_CMP_FAIL = '{(60)["<"|"<="|">"|">="|"≠" repeating1 prepend](60)}'
OP_IN_FAIL = '{(60)["in"](60)}'
OP_NEW = '{["new"](95)}'
OP_LOCAL = '{["local"](95)}'
OP_STATIC = '{["static"](95)}'
OP_ASSIGN = '{(19)[":="](18)}'
OP_ADD_ASSIGN = '{(19)["+:="](18)}'
OP_SUB_ASSIGN = '{(19)["-:="](18)}'
OP_MUL_ASSIGN = '{(19)["×:="](18)}'

ACTION_OP_IDS: Set[str] = {
    OP_NEW,
    OP_LOCAL,
    OP_STATIC,
    OP_ASSIGN,
    OP_ADD_ASSIGN,
    OP_SUB_ASSIGN,
    OP_MUL_ASSIGN,
}

ARROW_OPS: Dict[str, str] = {
    '{(70)["=>"](69)}': "=>",
    '{(70)["=>>"](69)}': "=>>",
    '{(70)["<=>>"](69)}': "<=>>",
    '{(70)["<<=>>"](69)}': "<<=>>",
    '{(70)["~>"](69)}': "~>",
    '{(70)["~>>"](69)}': "~>>",
    '{(70)["🕱=>"](69)}': "🕱=>",
    '{(70)["🕱=>>"](69)}': "🕱=>>",
    '{(70)["🕱~>"](69)}': "🕱~>",
    '{(70)["🕱~>>"](69)}': "🕱~>>",
}


def _extract_product_members(node: Optional[A.AstNode]) -> Optional[Tuple[A.AstNode, ...]]:
    """Extract tuple-product members from `A * B * ...` under either `wombat.wh` or `sciw.wh`."""
    if node is None:
        return None
    if _is_op_call(node, OP_PRODUCT):
        param = node.param()
        if isinstance(param, A.AstTuple):
            return param.members
    if _is_op_call(node, OP_SCIW_MULDIV):
        param = node.param()
        if isinstance(param, A.AstTuple) and len(param.members) == 2:
            ops_n, vals_n = param.members
            ops_m = ops_n.members if isinstance(ops_n, A.AstTuple) else (ops_n,)
            if all(isinstance(o, A.AstLiteral) and o.const.strip('"') == "*" for o in ops_m):
                if isinstance(vals_n, A.AstTuple):
                    return vals_n.members
    return None


def _extract_header_type(node: Optional[A.AstNode], env: Dict[str, Cell], eng: Engine, scope: Scope) -> T.WType:
    """Compute the static outer WType of a closure domain or codomain AST (ignoring binder names)."""
    if node is None or isinstance(node, (A.AstNewIdentifier, A.AstUnderscoreId)):
        return T.ANY
    # Product `A * B * ...`
    prod_members = _extract_product_members(node)
    if prod_members is not None:
        return T.make_tuple_type(_extract_header_type(m, env, eng, scope) for m in prod_members)
    # Decorated `T`x`, `Nat 0`, `Nat(`m+1)` -> CALL(type_expr, pattern_expr)
    if isinstance(node, A.AstCall) and _looks_like_type_pattern(node):
        return _extract_header_type(node.funct(), env, eng, scope)
    # Fast path for plain identifier (Nat, String, Complex, etc.)
    if isinstance(node, A.AstIdentifier):
        c = env.get(node.identifier)
        if c is not None:
            t = eng.read(c, scope)
            if isinstance(t, T.TypeValueType):
                return t.target
            if isinstance(t, T.SymbolicType):
                return t
    # Compound type expression (e.g. Nat//[0, 1], List(X), A =>> B): evaluate in an isolated sub-scope!
    tmp_scope = eng.new_scope(scope, name="hdr_eval")
    tc = eng.new_cell("hdr_type")
    compile_expr(node, env, eng, tmp_scope, tc)
    eng.run_only(tmp_scope)
    t = eng.read(tc, tmp_scope)
    if isinstance(t, T.TypeValueType):
        return t.target
    if isinstance(t, T.SymbolicType):
        return t
    return T.ANY


def _looks_like_type_pattern(node: A.AstCall) -> bool:
    """True when `CALL(fn, arg)` in a closure domain/codomain is a decorated binding like `Nat`n` or `Nat 0`."""
    fn = node.funct()
    arg = node.param()
    # Operator calls like `List(X)`, `Nat//[0,1]`, `A =>> B`, `A * B` are type expressions, NOT bindings!
    if isinstance(fn, A.AstIdentifier):
        if fn.identifier.startswith("{") or fn.identifier in (
            "List", "Set", "MultiSet", "Tuple", "Vector", "Assignable", "Pointer",
            "Stream", "ActionStream", "Map", "FinSet",
            "Union", "Intersection", "DisjointUnion", "Total", "NamedValue",
            "Relation", "Equivalence", "Decidable", "Distinguishable",
            "StructureHom", "StructureIso", "Unique%", "Eq%", "Neq%", "Not%",
        ):
            return False
    if isinstance(arg, (A.AstNewIdentifier, A.AstNewFreeIdentifier, A.AstUnderscoreId, A.AstLiteral)):
        return True
    if _contains_new_ident(arg):
        return True
    return False


def _contains_new_ident(node: A.AstNode) -> bool:
    if isinstance(node, (A.AstNewIdentifier, A.AstNewFreeIdentifier)):
        return True
    if isinstance(node, A.AstTuple):
        return any(_contains_new_ident(m) for m in node.members)
    if isinstance(node, A.AstCall):
        return _contains_new_ident(node.funct()) or _contains_new_ident(node.param())
    if isinstance(node, A.AstEqual):
        return _contains_new_ident(node.lhs) or _contains_new_ident(node.rhs)
    return False


def _bind_header_pattern(
    node: Optional[A.AstNode],
    target_cell: Cell,
    local_env: Dict[str, Cell],
    eng: Engine,
    scope: Scope,
) -> None:
    """Wire a closure's domain or codomain pattern AST against `target_cell`."""
    if node is None or isinstance(node, A.AstUnderscoreId):
        return
    if isinstance(node, A.AstNewIdentifier):
        local_env[node.identifier] = target_cell
        return

    # Tuple product pattern `P1 * P2 * ...`
    prod_members = _extract_product_members(node)
    if prod_members is not None:
        m_cells = [eng.new_cell(f"tup_{i}") for i in range(len(prod_members))]
        eng.spawn(TupleProp(eng.next_prop_id(), scope, m_cells, target_cell), [*m_cells, target_cell])
        for m_node, m_cell in zip(prod_members, m_cells):
            _bind_header_pattern(m_node, m_cell, local_env, eng, scope)
        return

    # Decorated `TypeExpr Pattern` (e.g. `Nat`n`, `Complex`z`, `Nat 0`, `Nat(`m+1)`, `(``X => ``Y)`f`, `T _`)
    if isinstance(node, A.AstCall) and _looks_like_type_pattern(node):
        type_expr = node.funct()
        pat_expr = node.param()
        # Bind polymorphic free type vars inside arrow headers like `(``X => ``Y)`f` from target_cell's ArrowType!
        _bind_polymorphic_type_vars(type_expr, target_cell, local_env, eng, scope)
        # Constrain target_cell by TypeExpr
        t = _extract_header_type(type_expr, local_env, eng, scope)
        eng.narrow(target_cell, t, scope, "pat-type")
        # Bind pattern!
        if isinstance(pat_expr, (A.AstNewIdentifier, A.AstNewFreeIdentifier)):
            local_env[pat_expr.identifier] = target_cell
            return
        if isinstance(pat_expr, A.AstUnderscoreId):
            return
        if isinstance(pat_expr, A.AstLiteral):
            eng.narrow(target_cell, T.ConstantType(pat_expr.const), scope, "pat-lit")
            return
        # Complex pattern expression like `(`m + 1)`: compile pat_expr directly into `target_cell`!
        # Any `m` introduced inside gets its cell constrained to `t` if appropriate!
        _predeclare_pattern_vars(pat_expr, t, local_env, eng, scope)
        compile_expr(pat_expr, local_env, eng, scope, target_cell)
        return

    # Plain type annotation (no binding variable): just constrain target_cell
    t = _extract_header_type(node, local_env, eng, scope)
    eng.narrow(target_cell, t, scope, "hdr-type")


def _bind_polymorphic_type_vars(
    type_expr: A.AstNode,
    target_cell: Cell,
    local_env: Dict[str, Cell],
    eng: Engine,
    scope: Scope,
) -> None:
    """Infer free type vars (` ``X `, ` ``Y `) in a closure parameter's type from `target_cell`."""
    cur = eng.read(target_cell, scope)
    # Arrow pattern: `(``X => ``Y)` or `(``X =>> ``Y)`
    if isinstance(type_expr, A.AstCall) and isinstance(type_expr.funct(), A.AstIdentifier):
        op_id = type_expr.funct().identifier
        if op_id in ARROW_OPS and isinstance(type_expr.param(), A.AstTuple) and len(type_expr.param().members) == 2:
            dom_ast, cod_ast = type_expr.param().members
            arrow = cur.arrow if isinstance(cur, T.ProcValueType) else (cur if isinstance(cur, T.ArrowType) else None)
            if arrow is not None:
                if isinstance(dom_ast, A.AstNewFreeIdentifier):
                    local_env[dom_ast.identifier] = eng.new_cell(
                        f"``{dom_ast.identifier}", T.TypeValueType(arrow.domain), scope
                    )
                if isinstance(cod_ast, A.AstNewFreeIdentifier):
                    local_env[cod_ast.identifier] = eng.new_cell(
                        f"``{cod_ast.identifier}", T.TypeValueType(arrow.codomain), scope
                    )
            return
        # List pattern: `List(``X)`
        if op_id == "List" and isinstance(type_expr.param(), A.AstNewFreeIdentifier):
            elem_t: Optional[T.WType] = None
            if isinstance(cur, T.ListType):
                elem_t = cur.elem
            elif isinstance(cur, T.SingletonType) and isinstance(cur.base, T.ListType):
                elem_t = cur.base.elem
            if elem_t is not None:
                local_env[type_expr.param().identifier] = eng.new_cell(
                    f"``{type_expr.param().identifier}", T.TypeValueType(elem_t), scope
                )
            return


def _predeclare_pattern_vars(
    node: A.AstNode,
    hint_type: T.WType,
    env: Dict[str, Cell],
    eng: Engine,
    scope: Scope,
) -> None:
    if isinstance(node, (A.AstNewIdentifier, A.AstNewFreeIdentifier)):
        if node.identifier not in env:
            env[node.identifier] = eng.new_cell(node.identifier, hint_type, scope)
        return
    if isinstance(node, A.AstTuple):
        for m in node.members:
            _predeclare_pattern_vars(m, hint_type, env, eng, scope)
    elif isinstance(node, A.AstCall):
        _predeclare_pattern_vars(node.funct(), hint_type, env, eng, scope)
        _predeclare_pattern_vars(node.param(), hint_type, env, eng, scope)


def _type_contains_mutable_cap(t: T.WType) -> bool:
    """Return True if type `t` carries an external mutable/effect capability."""
    if isinstance(
        t,
        (T.AssignableType, T.AssignableRefType, T.PointerType, T.PointerRefType, T.RegionHandleType),
    ) or t is T.REGION:
        return True
    if isinstance(t, (T.StreamType, T.StreamValueType)) and t.is_action:
        return True
    if isinstance(t, T.TupleType):
        return any(_type_contains_mutable_cap(m) for m in t.members)
    if isinstance(t, T.ListType):
        return _type_contains_mutable_cap(t.elem)
    if isinstance(t, T.UnionType):
        return any(_type_contains_mutable_cap(m) for m in t.members)
    if isinstance(t, T.IntersectionType):
        return any(_type_contains_mutable_cap(m) for m in t.members)
    return False


def _collect_pattern_names(node: Optional[A.AstNode], out: Set[str]) -> None:
    if node is None:
        return
    if isinstance(node, (A.AstNewIdentifier, A.AstNewFreeIdentifier)):
        out.add(node.identifier)
        return
    if isinstance(node, A.AstTuple):
        for m in node.members:
            _collect_pattern_names(m, out)
    elif isinstance(node, A.AstCall):
        _collect_pattern_names(node.funct(), out)
        _collect_pattern_names(node.param(), out)


def _is_locally_encapsulated_closure(
    node: A.AstClosure,
    dom_t: T.WType,
    cod_t: T.WType,
    env: Dict[str, Cell],
    eng: Engine,
    scope: Scope,
) -> bool:
    """Return True iff closure `node` has zero observable external effects:
    its only stateful actions are confined to fresh `local` / `withRegion` slots
    created inside `node`, never reading/writing outer mutable refs, `static`, `new`,
    `delete`, or calling un-encapsulated external actions.

    Soundly justifies promoting `~>>` -> `=>>` (and `~>` -> `=>`) with private TimeOrder!
    """
    if _type_contains_mutable_cap(dom_t) or _type_contains_mutable_cap(cod_t):
        return False
    local_names: Set[str] = set()
    _collect_pattern_names(node.domain, local_names)
    _collect_pattern_names(node.codomain, local_names)

    def _collect_local_decls(n: A.AstNode, names: Set[str]) -> None:
        if isinstance(n, A.AstSemicolon):
            for s in n.stmts:
                bn = _binding_lhs_name(s)
                if bn is not None:
                    names.add(bn)
        else:
            bn = _binding_lhs_name(n)
            if bn is not None:
                names.add(bn)

    def _walk(n: A.AstNode, names: Set[str]) -> bool:
        if isinstance(n, A.AstClosure):
            cl_names = set(names)
            _collect_pattern_names(n.domain, cl_names)
            _collect_pattern_names(n.codomain, cl_names)
            _collect_local_decls(n.expr, cl_names)
            return _walk(n.expr, cl_names)
        if isinstance(n, A.AstStreamGen):
            if n.is_action:
                return False  # Returning/building an ActionStream could expose effects
            return True
        if isinstance(n, A.AstSemicolon):
            inner = set(names)
            _collect_local_decls(n, inner)
            return all(_walk(s, inner) for s in n.stmts)
        if isinstance(n, A.AstForLoop):
            if not _walk(n.stream_expr, names):
                return False
            loop_names = set(names)
            _collect_pattern_names(n.pattern, loop_names)
            _collect_local_decls(n.body, loop_names)
            return _walk(n.body, loop_names)
        if isinstance(n, A.AstEqual):
            return _walk(n.lhs, names) and _walk(n.rhs, names)
        if isinstance(n, A.AstTuple):
            return all(_walk(m, names) for m in n.members)
        if isinstance(n, A.AstSuccessTarget):
            return _walk(n.expr, names)
        if isinstance(n, A.AstIdentifier):
            if n.identifier in names:
                return True
            c = env.get(n.identifier)
            if c is not None:
                ft = eng.read(c, scope)
                if _type_contains_mutable_cap(ft):
                    return False
            return True
        if isinstance(n, A.AstCall):
            fn = n.funct()
            # `new` and `static` allocate global/heap state outside the frame -> NOT encapsulated
            if _is_op_call(n, OP_NEW) or _is_op_call(n, OP_STATIC):
                return False
            # `local` is encapsulated as long as its argument is encapsulated
            if _is_op_call(n, OP_LOCAL):
                return _walk(n.param(), names)
            # `withRegion { `r : body }` is encapsulated if its body is encapsulated (with `r` local!)
            if isinstance(fn, A.AstIdentifier) and fn.identifier == "withRegion":
                arg = n.param()
                if isinstance(arg, A.AstClosure):
                    reg_names = set(names)
                    _collect_pattern_names(arg.domain, reg_names)
                    _collect_local_decls(arg.expr, reg_names)
                    return _walk(arg.expr, reg_names)
                return False
            if isinstance(fn, A.AstIdentifier) and fn.identifier == "delete":
                return False
            if isinstance(fn, A.AstIdentifier) and fn.identifier in ("regionNew", "isAlive"):
                return _walk(n.param(), names)
            # Assignment / compound assignment: LHS must NOT be `$` or an outer ref
            if isinstance(fn, A.AstIdentifier) and fn.identifier in (OP_ASSIGN, OP_ADD_ASSIGN, OP_SUB_ASSIGN, OP_MUL_ASSIGN):
                param = n.param()
                if isinstance(param, A.AstTuple) and len(param.members) == 2:
                    lhs_m, rhs_m = param.members
                    if isinstance(lhs_m, A.AstClParam):
                        return False
                    return _walk(lhs_m, names) and _walk(rhs_m, names)
            # Calling an external Action (`~>` / `~>>`) that was NOT promoted to pure -> NOT encapsulated
            if isinstance(fn, A.AstIdentifier) and fn.identifier not in names:
                c = env.get(fn.identifier)
                if c is not None:
                    ft = eng.read(c, scope)
                    arrow = ft.arrow if isinstance(ft, T.ProcValueType) else (ft if isinstance(ft, T.ArrowType) else None)
                    if arrow is not None and "~" in arrow.kind:
                        return False
                    if _type_contains_mutable_cap(ft):
                        return False
            # Method calls like `$.set` / `$.get` on untyped `$` when domain is Any -> conservative False
            if isinstance(fn, A.AstClParam) and isinstance(n.param(), A.AstLiteral) and n.param().const in (".get", ".set", ".new"):
                return False
            return _walk(fn, names) and _walk(n.param(), names)
        return True

    _collect_local_decls(node.expr, local_names)
    return _walk(node.expr, local_names)


def _ast_uses_local(node: A.AstNode) -> bool:
    """Return True if `node` allocates a `local` reference directly (not inside a nested closure literal)."""
    if isinstance(node, A.AstClosure):
        return False
    if isinstance(node, A.AstCall):
        if _is_op_call(node, OP_LOCAL):
            return True
        return _ast_uses_local(node.funct()) or _ast_uses_local(node.param())
    if isinstance(node, A.AstEqual):
        return _ast_uses_local(node.lhs) or _ast_uses_local(node.rhs)
    if isinstance(node, A.AstTuple):
        return any(_ast_uses_local(m) for m in node.members)
    if isinstance(node, A.AstSemicolon):
        return any(_ast_uses_local(s) for s in node.stmts)
    if isinstance(node, A.AstForLoop):
        return _ast_uses_local(node.stream_expr) or _ast_uses_local(node.body)
    if isinstance(node, A.AstSuccessTarget):
        return _ast_uses_local(node.expr)
    return False


class FrameExitProp(Propagator):
    """Waits for a lexical `local` frame or `withRegion` arena scope to finish, enforces
    non-escape of owned references in the return value, frees all owned slots via
    generation bump, and commits outer mutations to the parent scope."""

    def __init__(
        self,
        pid: int,
        parent_scope: Scope,
        child_scope: Scope,
        owner_id: int,
        body_out: Cell,
        outer_out: Cell,
        label: str = "FrameExit",
        isolate_trace: bool = False,
    ) -> None:
        super().__init__(pid, parent_scope, name=f"{label}(#{owner_id})")
        self.child_scope = child_scope
        self.owner_id = owner_id
        self.body_out = body_out
        self.outer_out = outer_out
        self.isolate_trace = isolate_trace
        self._quiesced = False
        child_scope.watch_failure(self)
        child_scope.seq_watchers.append(self)

    def step(self, eng: Engine) -> None:
        if self.scope.is_failed():
            self.done = True
            return
        if self.child_scope.failed:
            if self in self.child_scope.seq_watchers:
                self.child_scope.seq_watchers.remove(self)
            eng.fail_scope(self.scope, self.child_scope.fail_reason)
            self.done = True
            return
        if self.child_scope.has_active_propagators():
            has_queued = any(
                self.child_scope.is_ancestor_of(p.scope) and not p.done
                for p in eng.queue
            )
            if has_queued or not (self._quiesced and not self.child_scope.has_pending_seq()):
                self._quiesced = False
                return
        self._quiesced = False
        if self in self.child_scope.seq_watchers:
            self.child_scope.seq_watchers.remove(self)
        res_val = eng.read(self.body_out, self.child_scope)
        if not eng.check_no_escape_from_owner(res_val, self.owner_id, self.child_scope):
            eng.fail_scope(self.scope, self.child_scope.fail_reason)
            self.done = True
            return
        eng.close_owner(self.owner_id, self.child_scope)
        if self.isolate_trace:
            # Locally effect-encapsulated pure closure: private TimeOrder does not leak to caller!
            self.child_scope.action_trace.clear()
        eng.commit_scope(self.child_scope, self.scope)
        eng.narrow(self.outer_out, res_val, self.scope, f"exit:{self.name}")
        self.done = True


def _instantiate_closure_body(
    eng: Engine,
    scope: Scope,
    impl: ClosureImpl,
    in_cell: Cell,
    out_cell: Cell,
) -> None:
    uses_local = _ast_uses_local(impl.node.expr) or impl.encapsulated
    if uses_local:
        frame_owner = eng.new_owner("local", scope.local_owner_id)
        exec_scope = eng.new_scope(scope, name=f"local_frame({impl.name})")
        exec_scope.local_owner_id = frame_owner
        cur_out = eng.read(out_cell, scope)
        exec_out = eng.new_cell("frame_out", cur_out, exec_scope)
    else:
        frame_owner = 0
        exec_scope = scope
        exec_out = out_cell

    # Use a tracking wrapper scope only for recursion depth metadata on the execution scope
    _record_active_closure(exec_scope, id(impl.node))
    local_env = impl.env_dict()
    local_env["$in"] = in_cell
    local_env["$"] = in_cell
    local_env["$out"] = exec_out

    # Bind domain & codomain header patterns (`Complex`z * Complex`w`, `Nat`fn`, `Nat(`m+1)`)
    _bind_header_pattern(impl.node.domain, in_cell, local_env, eng, exec_scope)
    _bind_header_pattern(impl.node.codomain, exec_out, local_env, eng, exec_scope)
    if exec_scope.is_failed():
        if uses_local:
            eng.fail_scope(scope, exec_scope.fail_reason)
        return

    # If the body explicitly mentions `$out` or codomain bound an identifier (like `Nat`fn`),
    # the body's trailing expression does NOT get unified with `out_cell` (per techSpec §Closures!).
    cod_binds_var = impl.node.codomain is not None and _contains_new_ident(impl.node.codomain)
    explicit_out = impl.node.expr.gotClRslt() or cod_binds_var

    # Pre-declare any top-level new identifiers introduced in the body so mutually/recursively
    # referenced local helpers (like `f2n` in `factorial`!) are visible across the block!
    _predeclare_block_idents(impl.node.expr, local_env, eng, exec_scope, shadow=True)

    if explicit_out:
        sink = eng.new_cell("body_sink")
        compile_expr(impl.node.expr, local_env, eng, exec_scope, sink)
    else:
        compile_expr(impl.node.expr, local_env, eng, exec_scope, exec_out)

    if uses_local:
        exit_prop = FrameExitProp(
            eng.next_prop_id(),
            scope,
            exec_scope,
            frame_owner,
            exec_out,
            out_cell,
            label="LocalFrameExit",
            isolate_trace=impl.encapsulated,
        )
        if exec_scope.failed or not exec_scope.has_active_propagators():
            eng.enqueue(exit_prop)


def _predeclare_block_idents(
    node: A.AstNode,
    env: Dict[str, Cell],
    eng: Engine,
    scope: Scope,
    shadow: bool = False,
) -> None:
    """Pre-allocate Cells for `x = ...` / `x : T = ...` bindings in a semicolon block
    so recursive and out-of-order constraints within the same pure block share the same Cell."""
    stmts = node.stmts if isinstance(node, A.AstSemicolon) else (node,)
    for st in stmts:
        name = _binding_lhs_name(st)
        if name is not None and (shadow or name not in env):
            env[name] = eng.new_cell(name)


def _binding_lhs_name(node: A.AstNode) -> Optional[str]:
    if isinstance(node, A.AstEqual):
        if isinstance(node.lhs, A.AstNewIdentifier):
            return node.lhs.identifier
        if _is_op_call(node.lhs, OP_SPECIFY_TYPE):
            param = node.lhs.param()
            if isinstance(param, A.AstTuple) and len(param.members) == 2:
                lhs_t = param.members[0]
                if isinstance(lhs_t, A.AstTuple) and len(lhs_t.members) == 1:
                    if isinstance(lhs_t.members[0], A.AstNewIdentifier):
                        return lhs_t.members[0].identifier
        # Declarative `f(x) = ...`
        head = _head_new_ident(node.lhs)
        if head is not None:
            return head
    elif _is_op_call(node, OP_SPECIFY_TYPE):
        param = node.param()
        if isinstance(param, A.AstTuple) and len(param.members) == 2:
            lhs_t = param.members[0]
            if isinstance(lhs_t, A.AstTuple) and len(lhs_t.members) == 1:
                if isinstance(lhs_t.members[0], A.AstNewIdentifier):
                    return lhs_t.members[0].identifier
    return None


def _head_new_ident(node: A.AstNode) -> Optional[str]:
    if isinstance(node, A.AstNewIdentifier):
        return node.identifier
    if isinstance(node, A.AstCall):
        return _head_new_ident(node.funct())
    return None


# ---------------------------------------------------------------------------
# Structure Compilation (`< : body >`, `< Parent : body >`)
# ---------------------------------------------------------------------------

def _compile_structure(
    node: A.AstStructureType,
    env: Dict[str, Cell],
    eng: Engine,
    scope: Scope,
    out_cell: Cell,
    name_hint: str = "<structure>",
) -> None:
    """Compile `< Parent : body >` into a `TypeValueType(StructureType(...))`."""
    parent_struct: Optional[T.StructureType] = None
    parent_is_symbolic = False
    if node.parent_expr is not None:
        tmp_sc = eng.new_scope(scope, name="struct_parent_eval")
        pc = eng.new_cell("struct_parent")
        compile_expr(node.parent_expr, env, eng, tmp_sc, pc)
        eng.run_only(tmp_sc)
        pt = eng.read(pc, tmp_sc)
        if isinstance(pt, T.TypeValueType) and isinstance(pt.target, T.StructureType):
            parent_struct = pt.target
        elif isinstance(pt, T.StructureType):
            parent_struct = pt
        elif isinstance(pt, (T.SymbolicType, T.TypeValueType)):
            # Symbolic parent (e.g. Equivalence(T)): build a symbolic structure
            parent_struct = T.StructureType(name=pt.display(), lineage=(pt.display(),), fields=())
            parent_is_symbolic = True

    # Build a structure evaluation environment inheriting parent fields as Cells!
    struct_env = dict(env)
    field_cells: Dict[str, Cell] = {}
    field_order: List[str] = []
    base_field: Optional[str] = parent_struct.base_field if parent_struct else None

    if parent_struct is not None:
        for fname, ftype in parent_struct.fields:
            fc = eng.new_cell(f"{name_hint}.{fname}", ftype, scope)
            field_cells[fname] = fc
            field_order.append(fname)
            struct_env[fname] = fc

    stmts = node.body.stmts if isinstance(node.body, A.AstSemicolon) else (node.body,)

    # Pass 1: allocate field cells for newly declared fields (`re : Real;`, `$base = `T : Type;`)
    for st in stmts:
        if isinstance(st, A.AstTuple) and not st.members:
            continue
        actual = st
        is_base = False
        if isinstance(st, A.AstEqual) and isinstance(st.lhs, A.AstIdentifier) and st.lhs.identifier == "$base":
            actual = st.rhs
            is_base = True
        fname = _binding_lhs_name(actual)
        if fname is None and parent_is_symbolic and isinstance(actual, A.AstEqual) and isinstance(actual.lhs, A.AstIdentifier):
            fname = actual.lhs.identifier
        if fname is not None and fname not in field_cells:
            fc = eng.new_cell(f"{name_hint}.{fname}")
            field_cells[fname] = fc
            field_order.append(fname)
            struct_env[fname] = fc
            if is_base:
                base_field = fname

    # Pass 2: compile each field declaration / constraint in the structure body!
    for st in stmts:
        if isinstance(st, A.AstTuple) and not st.members:
            continue
        actual = st
        if isinstance(st, A.AstEqual) and isinstance(st.lhs, A.AstIdentifier) and st.lhs.identifier == "$base":
            actual = st.rhs
        # `field : T` (pure type declaration inside structure)
        if _is_op_call(actual, OP_SPECIFY_TYPE):
            param = actual.param()
            assert isinstance(param, A.AstTuple) and len(param.members) == 2
            lhs_t, rhs_type_node = param.members
            items = lhs_t.members if isinstance(lhs_t, A.AstTuple) else (lhs_t,)
            tmp_sc = eng.new_scope(scope, name="field_type_eval")
            tc = eng.new_cell("field_type")
            compile_expr(rhs_type_node, struct_env, eng, tmp_sc, tc)
            eng.run_only(tmp_sc)
            ft_val = eng.read(tc, tmp_sc)
            ft = ft_val.target if isinstance(ft_val, T.TypeValueType) else (ft_val if isinstance(ft_val, T.WType) else T.ANY)
            for item in items:
                if isinstance(item, (A.AstNewIdentifier, A.AstIdentifier)):
                    fc = struct_env.get(item.identifier)
                    if fc is None:
                        fc = eng.new_cell(f"{name_hint}.{item.identifier}")
                        struct_env[item.identifier] = fc
                        field_cells[item.identifier] = fc
                        field_order.append(item.identifier)
                    # Note: for large structures (`T : Type`), store `SymbolicType(T)` or `TYPE`?
                    # If ft is TYPE/CLASS, `T` is a type-valued field; its cell holds `TYPE` (or `ft`)
                    # so expressions like `T * T =>> T` can reference `T` as a type!
                    if ft in (T.TYPE, T.CLASS):
                        eng.narrow(fc, T.TypeValueType(T.SymbolicType(item.identifier)), scope, "type-field")
                    else:
                        eng.narrow(fc, ft, scope, f"decl:{item.identifier}")
            continue
        # Otherwise compile constraint statement (e.g. `re = 0`, `first = "zero"`, `C = Complex`)
        sink = eng.new_cell("struct_stmt")
        compile_expr(actual, struct_env, eng, scope, sink)

    # Wire a propagator that keeps the StructureType in `out_cell` updated as field cells narrow!
    # Key lineage by AST node identity `id(node)` so repeated parametric instantiations like
    # `Equivalence(PolarRaw)` share the exact same nominal lineage!
    uid = f"{name_hint}@{id(node)}"
    if parent_struct is not None:
        # Sub-structure shares parent lineage; if it adds unconstrained data fields, extend lineage
        new_fields_added = any(k not in dict(parent_struct.fields) for k in field_order)
        lineage = parent_struct.lineage + ((uid,) if new_fields_added else ())
    else:
        lineage = (uid,)

    # Synchronously publish initial StructureType snapshot so immediately following
    # statements (`NamedZero = < Pair : ... >`) see the parent's declared fields!
    init_fields = tuple((k, eng.read(field_cells[k], scope)) for k in field_order)
    init_st = T.StructureType(
        name=name_hint,
        lineage=lineage,
        fields=init_fields,
        base_field=base_field,
        body_ast=node,
    )
    eng.narrow(out_cell, T.TypeValueType(init_st), scope, f"struct-init:{name_hint}")

    class _StructBuildProp(Propagator):
        def step(self, e: Engine) -> None:
            fields_snap = tuple((k, e.read(field_cells[k], self.scope)) for k in field_order)
            st_obj = T.StructureType(
                name=name_hint,
                lineage=lineage,
                fields=fields_snap,
                base_field=base_field,
                body_ast=node,
            )
            e.narrow(out_cell, T.TypeValueType(st_obj), self.scope, f"struct:{name_hint}")
            if all(T.is_singleton(ft) for _, ft in fields_snap):
                self.done = True

    eng.spawn(
        _StructBuildProp(eng.next_prop_id(), scope, name=f"Struct({name_hint})"),
        list(field_cells.values()),
    )


# ---------------------------------------------------------------------------
# AST -> Propagator Network Compiler (Outer-Inwards)
# ---------------------------------------------------------------------------

def compile_expr(
    node: A.AstNode,
    env: Dict[str, Cell],
    eng: Engine,
    scope: Scope,
    out_cell: Cell,
    name_hint: str = "",
) -> None:
    """Compile any Wombat4 AST node into propagators targeting `out_cell`."""
    if scope.is_failed():
        return

    # 1. Raw literal constant (`42`, `"hello"`, `.re`)
    if isinstance(node, A.AstLiteral):
        if T.is_atom_literal(node.const):
            eng.narrow(out_cell, T.SingletonType(T.ATOM, node.const), scope, "atom-lit")
        else:
            eng.narrow(out_cell, T.ConstantType(node.const), scope, f"lit:{node.const}")
        return

    # 2. Closure input / output specials (`$in`/`$`, `$out`)
    if isinstance(node, A.AstClParam):
        c = env.get("$in")
        if c is None:
            eng.fail_scope(scope, "$in used outside closure")
            return
        eng.spawn(EquateProp(eng.next_prop_id(), scope, c, out_cell), [c, out_cell])
        return

    if isinstance(node, A.AstClRslt):
        c = env.get("$out")
        if c is None:
            eng.fail_scope(scope, "$out used outside closure")
            return
        eng.spawn(EquateProp(eng.next_prop_id(), scope, c, out_cell), [c, out_cell])
        return

    # 3. Wildcard `_` -> unconstrained fresh cell
    if isinstance(node, A.AstUnderscoreId):
        return

    # 4. Free identifier ``T -> fresh statement-scoped symbolic type/value cell (never collides with user `x`!)
    if isinstance(node, A.AstNewFreeIdentifier):
        c = env.get(node.identifier)
        if c is None or not c.name.startswith("``"):
            c = eng.new_cell(f"``{node.identifier}", T.TypeValueType(T.SymbolicType(node.identifier)), scope)
            env[node.identifier] = c
        eng.spawn(EquateProp(eng.next_prop_id(), scope, c, out_cell), [c, out_cell])
        return

    # 5. New identifier `x
    if isinstance(node, A.AstNewIdentifier):
        c = env.get(node.identifier)
        if c is None or c.name.startswith("``"):
            c = eng.new_cell(node.identifier)
            env[node.identifier] = c
        eng.spawn(EquateProp(eng.next_prop_id(), scope, c, out_cell), [c, out_cell])
        return

    # 6. Existing identifier x
    if isinstance(node, A.AstIdentifier):
        if node.identifier == "$TBS":
            eng.narrow(out_cell, T.SymbolicType("$TBS"), scope, "$TBS")
            return
        c = env.get(node.identifier)
        if c is None:
            eng.fail_scope(scope, f"unbound identifier '{node.identifier}'")
            return
        eng.spawn(EquateProp(eng.next_prop_id(), scope, c, out_cell), [c, out_cell])
        return

    # 7. Tuple `(a, b, ...)`
    if isinstance(node, A.AstTuple):
        if not node.members:
            eng.narrow(out_cell, T.UNIT, scope, "unit")
            return
        m_cells = [eng.new_cell(f"t{i}") for i in range(len(node.members))]
        eng.spawn(TupleProp(eng.next_prop_id(), scope, m_cells, out_cell), [*m_cells, out_cell])
        for m, mc in zip(node.members, m_cells):
            compile_expr(m, env, eng, scope, mc)
        return

    # 8. Semicolon block `s1 ; s2 ; ...`
    if isinstance(node, A.AstSemicolon):
        _predeclare_block_idents(node, env, eng, scope)
        non_empty = [st for st in node.stmts if not (isinstance(st, A.AstTuple) and not st.members)]
        if not non_empty:
            eng.narrow(out_cell, T.UNIT, scope, "empty-semi")
            return
        if len(non_empty) == 1:
            compile_expr(non_empty[0], env, eng, scope, out_cell)
            return
        if _block_has_actions(non_empty, env, eng, scope):
            _compile_action_sequence(non_empty, env, eng, scope, out_cell)
            return
        for st in non_empty[:-1]:
            sink = eng.new_cell("stmt")
            compile_expr(st, env, eng, scope, sink)
            if scope is eng.root_scope:
                eng.run()
        compile_expr(non_empty[-1], env, eng, scope, out_cell)
        return

    # 9. Prefix `|` (SuccessTarget): expression must succeed (and if Bool, must be Bool.true!)
    if isinstance(node, A.AstSuccessTarget):
        compile_expr(node.expr, env, eng, scope, out_cell)

        class _SuccessCheckProp(Propagator):
            def step(self, e: Engine) -> None:
                t = e.read(out_cell, self.scope)
                if isinstance(t, T.SingletonType) and t.base is T.BOOL:
                    if t.value is False:
                        e.fail_scope(self.scope, "success target '|' received Bool.false")
                    self.done = True
                elif t is T.BOTTOM_PROP:
                    e.fail_scope(self.scope, "success target '|' received ⊥")
                    self.done = True

        eng.spawn(_SuccessCheckProp(eng.next_prop_id(), scope, "SuccessTarget"), [out_cell])
        return

    # 10. `foreach x : T, ... do body od` -> Prop placeholder (verified in proof kernel later)
    if isinstance(node, A.AstForeach):
        eng.narrow(out_cell, T.PROP, scope, "foreach")
        return

    # 10b. Stream generator `{' X : ... yield(x) ... }` (pure) / `{~' X : ... }` (action)
    if isinstance(node, A.AstStreamGen):
        _compile_stream_gen(node, env, eng, scope, out_cell, name_hint=name_hint)
        return

    # 10c. Stream / List consumer loop `for `x in s do body od`
    if isinstance(node, A.AstForLoop):
        _compile_for_loop(node, env, eng, scope, out_cell)
        return

    # 11. Structure type `< : body >` or `< Parent : body >`
    if isinstance(node, A.AstStructureType):
        _compile_structure(node, env, eng, scope, out_cell, name_hint=name_hint or "<struct>")
        return

    # 12. Closure `{ dom arrow cod : expr }` — OUTER-INWARDS (do NOT expand body yet!)
    if isinstance(node, A.AstClosure):
        arrow_kind = "=>"
        if node.arrow is not None:
            arrow_kind = (
                node.arrow.const.strip('"')
                if isinstance(node.arrow, A.AstLiteral)
                else str(node.arrow).strip()
            )
        dom_t = _extract_header_type(node.domain, env, eng, scope)
        cod_t = _extract_header_type(node.codomain, env, eng, scope)
        encapsulated = False
        # Local Effect Encapsulation (`ST` / Koka-style effect elimination):
        # A `~>>` (or `~>`) closure whose stateful operations are strictly confined to fresh
        # `local` / `withRegion` slots (touching zero outer refs, `static`, `new`, `delete`,
        # or external actions) does not interact with the caller's TimeOrder and promotes
        # soundly to pure `=>>` (or `=>`)!
        if arrow_kind in ("~>>", "~>"):
            if _is_locally_encapsulated_closure(node, dom_t, cod_t, env, eng, scope):
                arrow_kind = "=>>" if arrow_kind == "~>>" else "=>"
                encapsulated = True
        elif arrow_kind in ("=>>", "=>") and (_ast_uses_local(node.expr) or _ast_has_action(node.expr, env, eng, scope)):
            if _is_locally_encapsulated_closure(node, dom_t, cod_t, env, eng, scope):
                encapsulated = True
        arrow_t = T.ArrowType(dom_t, cod_t, arrow_kind)
        impl = ClosureImpl(
            node=node,
            env=tuple(env.items()),
            arrow_kind=arrow_kind,
            name=name_hint or "<closure>",
            encapsulated=encapsulated,
        )
        eng.narrow(out_cell, T.ProcValueType(arrow_t, impl, impl.name), scope, "closure")
        return

    # 13. Equality / Binding `lhs = rhs`
    if isinstance(node, A.AstEqual):
        _compile_equal(node, env, eng, scope, out_cell)
        return

    # 14. Procedure Call `fn(arg)`
    if isinstance(node, A.AstCall):
        # Special two-form support for `new`/`local`/`static` (e.g. `new T init`, `local(T, init)`, `static T init`)
        if _is_op_call(node, OP_NEW):
            _compile_alloc_assignable(node.param(), env, eng, scope, out_cell, label=name_hint, lifetime="heap")
            return
        if _is_op_call(node, OP_LOCAL):
            _compile_alloc_assignable(node.param(), env, eng, scope, out_cell, label=name_hint, lifetime="local")
            return
        if _is_op_call(node, OP_STATIC):
            _compile_alloc_assignable(node.param(), env, eng, scope, out_cell, label=name_hint, lifetime="static")
            return
        fn_cell = eng.new_cell(f"fn({str(node.funct())[:20]})")
        arg_cell = eng.new_cell("arg")
        compile_expr(node.funct(), env, eng, scope, fn_cell)
        # Propagate binding name_hint into `@< Struct : ... >` so `NatUnary` / `NatBinary` keep their rep_id!
        arg_hint = name_hint if _is_op_call(node, OP_AT) and isinstance(node.param(), A.AstStructureType) else ""
        compile_expr(node.param(), env, eng, scope, arg_cell, name_hint=arg_hint)
        eng.spawn(
            CallProp(eng.next_prop_id(), scope, fn_cell, arg_cell, out_cell),
            [fn_cell, arg_cell, out_cell],
        )
        return

    eng.fail_scope(scope, f"unsupported AST node: {type(node).__name__}")


def _compile_equal(
    node: A.AstEqual,
    env: Dict[str, Cell],
    eng: Engine,
    scope: Scope,
    out_cell: Cell,
) -> None:
    # Case A: `$out = rhs`
    if isinstance(node.lhs, A.AstClRslt):
        c = env.get("$out")
        if c is None:
            eng.fail_scope(scope, "$out used outside closure")
            return
        compile_expr(node.rhs, env, eng, scope, c)
        eng.spawn(EquateProp(eng.next_prop_id(), scope, c, out_cell), [c, out_cell])
        return

    # Case B: `` `x : T = rhs ``
    if _is_op_call(node.lhs, OP_SPECIFY_TYPE):
        param = node.lhs.param()
        assert isinstance(param, A.AstTuple) and len(param.members) == 2
        lhs_items, type_node = param.members
        items = lhs_items.members if isinstance(lhs_items, A.AstTuple) else (lhs_items,)
        name = items[0].identifier if len(items) == 1 and isinstance(items[0], A.AstNewIdentifier) else ""
        if name:
            var_cell = env.get(name)
            if var_cell is None or var_cell.name.startswith("``"):
                var_cell = eng.new_cell(name)
                env[name] = var_cell
            # Wire a reactive TypeAnnotProp so even forward/queued type aliases & convertsTo apply!
            tc = eng.new_cell(f"{name}:type")
            compile_expr(type_node, env, eng, scope, tc)

            if eng.conversions:
                rhs_cell = eng.new_cell(f"{name}_rhs")
                compile_expr(node.rhs, env, eng, scope, rhs_cell, name_hint=name)

                class _TypeAnnotConvProp(Propagator):
                    def __init__(self, pid: int, sc: Scope) -> None:
                        super().__init__(pid, sc, name=f"TypeAnnot({name})")
                        self._sub_attached = False
                        self._wired = False

                    def step(self, e: Engine) -> None:
                        tv = e.read(tc, self.scope)
                        if tv is T.ANY:
                            return
                        if isinstance(tv, T.TypeValueType):
                            target = tv.target
                            if isinstance(target, T.SubsetType) and not self._sub_attached:
                                self._sub_attached = True
                                e.spawn(
                                    SubsetCheckProp(
                                        e.next_prop_id(),
                                        self.scope,
                                        var_cell,
                                        extra_cells=(out_cell, rhs_cell),
                                    ),
                                    [var_cell],
                                )
                            rv = e.read(rhs_cell, self.scope)
                            if not self._wired:
                                if rv is not T.ANY and T.meet(rv, target) is T.EMPTY:
                                    conv = e.find_conversion(rv, target)
                                    if conv is not None:
                                        self._wired = True
                                        e.narrow(var_cell, target, self.scope, f"annot-conv:{name}")
                                        wire_call_known(e, self.scope, conv, rhs_cell, var_cell)
                                        self.done = True
                                        return
                                if rv is T.ANY and any(T.is_subtype(dst, target) for _, dst, _ in e.conversions):
                                    return
                                self._wired = True
                                e.narrow(var_cell, target, self.scope, f"annot:{name}")
                                e.spawn(
                                    EquateProp(e.next_prop_id(), self.scope, rhs_cell, var_cell),
                                    [rhs_cell, var_cell],
                                )
                                self.done = True
                        elif isinstance(tv, T.SymbolicType):
                            if not self._wired:
                                self._wired = True
                                e.spawn(
                                    EquateProp(e.next_prop_id(), self.scope, rhs_cell, var_cell),
                                    [rhs_cell, var_cell],
                                )
                            self.done = True

                eng.spawn(_TypeAnnotConvProp(eng.next_prop_id(), scope), [tc, rhs_cell])
            else:
                class _TypeAnnotProp(Propagator):
                    def __init__(self, pid: int, sc: Scope) -> None:
                        super().__init__(pid, sc, name=f"TypeAnnot({name})")
                        self._sub_attached = False

                    def step(self, e: Engine) -> None:
                        tv = e.read(tc, self.scope)
                        if tv is T.ANY:
                            return
                        if isinstance(tv, T.TypeValueType):
                            target = tv.target
                            if isinstance(target, T.SubsetType) and not self._sub_attached:
                                self._sub_attached = True
                                e.spawn(
                                    SubsetCheckProp(e.next_prop_id(), self.scope, var_cell, extra_cells=(out_cell,)),
                                    [var_cell],
                                )
                            e.narrow(var_cell, target, self.scope, f"annot:{name}")
                            if T.is_singleton(tv):
                                self.done = True
                        elif isinstance(tv, T.SymbolicType):
                            self.done = True

                eng.spawn(_TypeAnnotProp(eng.next_prop_id(), scope), [tc])
                compile_expr(node.rhs, env, eng, scope, var_cell, name_hint=name)

            eng.spawn(EquateProp(eng.next_prop_id(), scope, var_cell, out_cell), [var_cell, out_cell])
            return

    # Case C: `` `x = rhs ``
    if isinstance(node.lhs, A.AstNewIdentifier):
        name = node.lhs.identifier
        var_cell = env.get(name)
        if var_cell is None or var_cell.name.startswith("``"):
            var_cell = eng.new_cell(name)
            env[name] = var_cell
        # Handle self-referential builtin declarations like `` `Class = $builtin.Class : Class↑+1 ``
        if _is_op_call(node.rhs, OP_SPECIFY_TYPE):
            param = node.rhs.param()
            assert isinstance(param, A.AstTuple) and len(param.members) == 2
            lhs_items, type_node = param.members
            val_expr = lhs_items.members[0] if isinstance(lhs_items, A.AstTuple) and len(lhs_items.members) == 1 else lhs_items
            compile_expr(val_expr, env, eng, scope, var_cell, name_hint=name)
            eng.run_only(scope)
            # Also evaluate type_node (now that `name` is bound!) and verify kind compatibility
            tmp_sc = eng.new_scope(scope, name=f"kind_eval:{name}")
            tc = eng.new_cell(f"{name}:kind")
            compile_expr(type_node, env, eng, tmp_sc, tc)
            eng.run_only(tmp_sc)
            tv = eng.read(tc, tmp_sc)
            if isinstance(tv, T.TypeValueType) and tv.target not in (T.TYPE, T.CLASS, T.STRUCTURE_TYPE_KIND):
                eng.narrow(var_cell, tv.target, scope, f"rhs-annot:{name}")
            eng.spawn(EquateProp(eng.next_prop_id(), scope, var_cell, out_cell), [var_cell, out_cell])
            return
        # Handle chained equality like `` `NewTypeData = < : ... > = $builtin.NewTypeData ``
        if isinstance(node.rhs, A.AstEqual):
            compile_expr(node.rhs.lhs, env, eng, scope, var_cell, name_hint=name)
            compile_expr(node.rhs.rhs, env, eng, scope, var_cell, name_hint=name)
            eng.spawn(EquateProp(eng.next_prop_id(), scope, var_cell, out_cell), [var_cell, out_cell])
            return
        # Handle recursive DisjointUnion definitions like `` `UnaryRep = DisjointUnion(.z -> Unit, .s -> UnaryRep) ``
        if (
            isinstance(node.rhs, A.AstCall)
            and isinstance(node.rhs.funct(), A.AstIdentifier)
            and node.rhs.funct().identifier == "DisjointUnion"
        ):
            du_env = dict(env)
            du_env[name] = eng.new_cell(name, T.TypeValueType(T.RecTypeRef(name)), scope)
            raw_du_cell = eng.new_cell(f"{name}_du")
            compile_expr(node.rhs, du_env, eng, scope, raw_du_cell, name_hint=name)

            class _NameDUProp(Propagator):
                def step(self, e: Engine) -> None:
                    dt = e.read(raw_du_cell, self.scope)
                    if isinstance(dt, T.TypeValueType) and isinstance(dt.target, T.DisjointUnionType):
                        named = T.DisjointUnionType(dt.target.variants, name=name)
                        e.narrow(var_cell, T.TypeValueType(named), self.scope, f"rec-du:{name}")
                        self.done = True

            eng.spawn(_NameDUProp(eng.next_prop_id(), scope, f"NameDU({name})"), [raw_du_cell])
            eng.spawn(EquateProp(eng.next_prop_id(), scope, var_cell, out_cell), [var_cell, out_cell])
            return
        compile_expr(node.rhs, env, eng, scope, var_cell, name_hint=name)
        eng.spawn(EquateProp(eng.next_prop_id(), scope, var_cell, out_cell), [var_cell, out_cell])
        return

    # Case D: Declarative function / parameterized type definition `` `F(``T:Type, ...) = body ``
    head_new = _head_new_ident(node.lhs)
    if head_new is not None:
        var_cell = env.get(head_new)
        if var_cell is None:
            var_cell = eng.new_cell(head_new)
            env[head_new] = var_cell
        params = _extract_param_def_params(node.lhs)
        if params is not None:
            impl = ParamDefImpl(name=head_new, params=tuple(params), body=node.rhs, env=tuple(env.items()))
            eng.narrow(
                var_cell,
                T.ProcValueType(T.ArrowType(T.ANY, T.ANY, "=>>"), impl, head_new),
                scope,
                f"pdef:{head_new}",
            )
        else:
            eng.narrow(var_cell, T.SymbolicType(head_new), scope, f"decl-fn:{head_new}")
        eng.spawn(EquateProp(eng.next_prop_id(), scope, var_cell, out_cell), [var_cell, out_cell])
        return

    # Case E: General bidirectional equality constraint `lhs = rhs`!
    lhs_c = eng.new_cell("eq_lhs")
    rhs_c = eng.new_cell("eq_rhs")
    compile_expr(node.lhs, env, eng, scope, lhs_c)
    compile_expr(node.rhs, env, eng, scope, rhs_c)
    eng.spawn(EquateProp(eng.next_prop_id(), scope, lhs_c, rhs_c, out_cell), [lhs_c, rhs_c, out_cell])


def _extract_param_def_params(lhs: A.AstNode) -> Optional[List[Tuple[str, Optional[A.AstNode]]]]:
    """Extract parameter list from `` `F(``T:Type, ``U:Type) `` -> `[('T', Type), ('U', Type)]`."""
    if not isinstance(lhs, A.AstCall) or not isinstance(lhs.funct(), A.AstNewIdentifier):
        return None
    p = lhs.param()
    if _is_op_call(p, OP_COMMA) and isinstance(p.param(), A.AstTuple):
        raw_items = list(p.param().members)
    else:
        raw_items = [p]
    out: List[Tuple[str, Optional[A.AstNode]]] = []
    for item in raw_items:
        if _is_op_call(item, OP_SPECIFY_TYPE):
            sp = item.param()
            if isinstance(sp, A.AstTuple) and len(sp.members) == 2:
                lhs_t, type_ast = sp.members
                ids = lhs_t.members if isinstance(lhs_t, A.AstTuple) else (lhs_t,)
                if len(ids) == 1 and isinstance(ids[0], (A.AstNewFreeIdentifier, A.AstNewIdentifier, A.AstIdentifier)):
                    out.append((ids[0].identifier, type_ast))
                    continue
            return None
        if isinstance(item, (A.AstNewFreeIdentifier, A.AstNewIdentifier)):
            out.append((item.identifier, None))
            continue
        return None
    return out if out else None


# ---------------------------------------------------------------------------
# Type Property Lookup (`.fromConstant`, `Bool.true`, `Nat.zero`, `Nat.succ`, etc.)
# ---------------------------------------------------------------------------

_TYPE_PROPERTIES: Dict[Tuple[T.WType, str], T.WType] = {}


def register_type_property(wtype: T.WType, atom_name: str, value: T.WType) -> None:
    _TYPE_PROPERTIES[(wtype, atom_name)] = value


_DISTINGUISHABLE_PRIMS: frozenset[T.WType] = frozenset({
    T.NAT,
    T.INT,
    T.RATIONAL,
    T.REAL,
    T.FINITE_FLOAT64,
    T.BOOL,
    T.STRING,
    T.ATOM,
    T.UNIT,
    T.TIME_ORDER,
})


def _carrier_base(v: T.WType) -> T.WType:
    if isinstance(v, T.SingletonType):
        return v.base
    if isinstance(v, T.VariantSingletonType):
        return v.du_type
    if isinstance(v, T.StructureValueType):
        return v.struct_type
    if isinstance(v, T.TypeValueType):
        return T.TYPE
    if isinstance(v, T.ProcValueType):
        return v.arrow
    if v in (T.TOP_PROP, T.BOTTOM_PROP, T.PROP):
        return T.PROP
    return v


def _combine_scalars_distinguishable(v1: T.WType, v2: T.WType) -> Optional[T.WType]:
    """Combine scalar/Distinguishable values (or disjoint unions thereof):
    - Overlapping carrier types (e.g. `Nat` vs `Nat` or `Nat` vs `Int`): MUST agree
      (`T.meet(y, x) != Empty`), otherwise conflict (`None`).
    - Disjoint carrier types (e.g. `Nat//[0]` vs `String//[""]` in `Union(Nat, String)`):
      kept as disjoint branches in `Union(...)`, narrowing uniquely in any typed context.
    Commutative, associative, and idempotent regardless of fold order.
    """
    m1s = list(v1.members) if isinstance(v1, T.UnionType) else [v1]
    m2s = list(v2.members) if isinstance(v2, T.UnionType) else [v2]
    acc: List[T.WType] = list(m1s)
    for x in m2s:
        bx = _carrier_base(x)
        overlapped = False
        new_acc: List[T.WType] = []
        for y in acc:
            by = _carrier_base(y)
            if T.meet(bx, by) is not T.EMPTY:
                overlapped = True
                agreed = T.meet(y, x)
                if agreed is T.EMPTY:
                    return None
                new_acc.append(agreed)
            else:
                new_acc.append(y)
        if not overlapped:
            new_acc.append(x)
        acc = new_acc
    return T.join_all(acc)


def _derive_monoid_unit_from_op(op_t: T.WType) -> Optional[T.WType]:
    """Topos definite description for `Monoid.unit` derived from `hasUnit% : ∃!%`."""
    if isinstance(op_t, T.ProcValueType):
        if isinstance(op_t.impl, CombinedProcImpl):
            ul = _derive_monoid_unit_from_op(op_t.impl.left)
            ur = _derive_monoid_unit_from_op(op_t.impl.right)
            if ul is None or ur is None:
                return None
            return combine_property_values(ul, ur)
        if op_t.name.endswith(".add"):
            return T.SingletonType(T.NAT, 0)
        if op_t.name.endswith(".mul"):
            return T.SingletonType(T.NAT, 1)
        if op_t.name == "String.concat":
            return T.SingletonType(T.STRING, "")
    return None


def combine_structure_values(
    s1: T.StructureValueType,
    s2: T.StructureValueType,
) -> Optional[T.StructureValueType]:
    """Structurally combine two StructureValueTypes field-by-field (`s1 + s2` / `Combinable`).

    - Type fields (`TypeValueType`, e.g. `.T`): combined by `Union` (`T.join`).
    - Procedure fields (`ProcValueType`, e.g. `.op`): commutative `+` (`CombinedProcImpl`).
    - Nested `StructureValueType` / `TupleType` fields: combined recursively.
    - `Prop` fields (`⊤`, `⊥`, `Prop`): meet (`And%`).
    - Distinguishable scalar fields (e.g. `.unit`, `.re`, `.im`): overlapping carrier
      types MUST agree (conflict -> `None`); disjoint carriers (e.g. `Nat//[0]` vs
      `String//[""]`) form `Union(Nat//[0], String//[""])`.
    """
    d1 = dict(s1.values)
    d2 = dict(s2.values)
    common_names = [k for k, _ in s1.values if k in d2]
    if not common_names:
        return None
    combined_vals: List[Tuple[str, T.WType]] = []
    combined_field_types: List[Tuple[str, T.WType]] = []
    f1_types = s1.struct_type.field_dict()
    f2_types = s2.struct_type.field_dict()
    for k in common_names:
        cv = combine_property_values(d1[k], d2[k])
        if cv is None:
            return None
        combined_vals.append((k, cv))
        combined_field_types.append((k, T.join(f1_types.get(k, T.ANY), f2_types.get(k, T.ANY))))
    common_lineage: List[str] = []
    for a, b in zip(s1.struct_type.lineage, s2.struct_type.lineage):
        if a == b:
            common_lineage.append(a)
        else:
            break
    if s1.struct_type == s2.struct_type and len(common_names) == len(s1.values):
        out_st = s1.struct_type
    else:
        name = (
            common_lineage[-1]
            if common_lineage
            else f"Combined({s1.struct_type.name},{s2.struct_type.name})"
        )
        base_f = (
            s1.struct_type.base_field
            if s1.struct_type.base_field == s2.struct_type.base_field and s1.struct_type.base_field in d2
            else None
        )
        out_st = T.StructureType(
            name=name,
            lineage=tuple(common_lineage) if common_lineage else (name,),
            fields=tuple(combined_field_types),
            base_field=base_f,
        )
    return T.StructureValueType(struct_type=out_st, values=tuple(combined_vals))


def _as_prop_kind(v: T.WType) -> Optional[T.WType]:
    """Unwrap a Prop value (`$Top`, `$Bottom`, `Prop`, `Type//[$Top]`, `Bool.true/false`) to TOP_PROP/BOTTOM_PROP/PROP."""
    if v in (T.TOP_PROP, T.BOTTOM_PROP, T.PROP):
        return v
    if isinstance(v, T.TypeValueType) and v.target in (T.TOP_PROP, T.BOTTOM_PROP, T.PROP):
        return v.target
    if isinstance(v, T.SingletonType) and v.base is T.BOOL:
        return T.TOP_PROP if v.value else T.BOTTOM_PROP
    return None


def combine_property_values(v1: T.WType, v2: T.WType) -> Optional[T.WType]:
    """Canonical `Combinable` rule across all Wombat value kinds:
      - `Prop` values (`⊤`, `⊥`, `Prop`) -> `And%` (meet)
      - `Type` values -> `Union`
      - Procedures -> commutative `+` (`CombinedProcImpl`)
      - `Structure` / `Tuple` values -> field-by-field / element-by-element recursion
      - `Distinguishable` / scalar values -> equality agreement on overlapping carriers,
        disjoint `Union` across disjoint carriers.
    """
    if v1 == v2:
        return v1
    pk1, pk2 = _as_prop_kind(v1), _as_prop_kind(v2)
    if pk1 is not None and pk2 is not None and not (
        isinstance(v1, T.SingletonType) and v1.base is T.BOOL
        and isinstance(v2, T.SingletonType) and v2.base is T.BOOL
    ):
        if pk1 is T.BOTTOM_PROP or pk2 is T.BOTTOM_PROP:
            return T.BOTTOM_PROP
        if pk1 is T.TOP_PROP and pk2 is T.TOP_PROP:
            return T.TOP_PROP
        return T.PROP
    if isinstance(v1, T.TypeValueType) and isinstance(v2, T.TypeValueType):
        return T.TypeValueType(T.join(v1.target, v2.target))
    if isinstance(v1, T.ProcValueType) and isinstance(v2, T.ProcValueType):
        dom = T.join(v1.arrow.domain, v2.arrow.domain)
        cod = T.join(v1.arrow.codomain, v2.arrow.codomain)
        return T.ProcValueType(
            T.ArrowType(dom, cod, "=>"),
            CombinedProcImpl(v1, v2, "+"),
            f"({v1.name}+{v2.name})",
        )
    if isinstance(v1, T.StructureValueType) and isinstance(v2, T.StructureValueType):
        return combine_structure_values(v1, v2)
    if isinstance(v1, T.TupleType) and isinstance(v2, T.TupleType):
        if len(v1.members) != len(v2.members):
            return None
        out_m: List[T.WType] = []
        for a, b in zip(v1.members, v2.members):
            c = combine_property_values(a, b)
            if c is None:
                return None
            out_m.append(c)
        return T.TupleType(tuple(out_m))
    return _combine_scalars_distinguishable(v1, v2)


def is_type_combinable(wtype: T.WType, eng: Optional[Engine] = None) -> bool:
    """Return True iff `wtype` has a canonical `Combinable` instance."""
    if wtype in _DISTINGUISHABLE_PRIMS or wtype in (T.TYPE, T.PROP, T.EMPTY):
        return True
    if isinstance(wtype, (T.ArrowType, T.StructureType)):
        return True
    if isinstance(wtype, T.TupleType):
        return all(is_type_combinable(m, eng) for m in wtype.members)
    if isinstance(wtype, T.UnionType):
        return all(is_type_combinable(m, eng) for m in wtype.members)
    return False


def synthesize_combinable_struct(
    wtype: T.WType,
    eng: Optional[Engine] = None,
) -> Optional[T.StructureValueType]:
    """Synthesize `@<Combinable : T = wtype; combine = ...; idem% = ⊤; comm% = ⊤; assoc% = ⊤;>`."""
    if not is_type_combinable(wtype, eng):
        return None
    pname = f"{wtype.display()}.combinable.combine"

    def _wire_combine(e0: Engine, scope: Scope, arg_c: Cell, res_c: Cell, rev: bool) -> None:
        lc = e0.new_cell("combL")
        rc = e0.new_cell("combR")
        e0.spawn(TupleProp(e0.next_prop_id(), scope, (lc, rc), arg_c), [lc, rc, arg_c])

        class _CombinableProp(Propagator):
            def step(self, e: Engine) -> None:
                # Narrow inputs against carrier for Distinguishable / Tuple / Union
                if wtype in _DISTINGUISHABLE_PRIMS or isinstance(wtype, (T.TupleType, T.UnionType)):
                    e.narrow(lc, wtype, self.scope, f"{pname}-domL")
                    e.narrow(rc, wtype, self.scope, f"{pname}-domR")
                    if self.scope.is_failed():
                        self.done = True
                        return
                tl = e.read(lc, self.scope)
                tr = e.read(rc, self.scope)
                if isinstance(tl, T.AssignableRefType):
                    sv = e.read_ref(tl, self.scope)
                    if sv is None:
                        if not self.scope.is_failed():
                            e.fail_scope(self.scope, "read of uninitialized Assignable")
                        self.done = True
                        return
                    tl = sv if isinstance(sv, T.WType) else getattr(sv, "abstract_type", T.ANY)
                if isinstance(tr, T.AssignableRefType):
                    sv = e.read_ref(tr, self.scope)
                    if sv is None:
                        if not self.scope.is_failed():
                            e.fail_scope(self.scope, "read of uninitialized Assignable")
                        self.done = True
                        return
                    tr = sv if isinstance(sv, T.WType) else getattr(sv, "abstract_type", T.ANY)
                if tl is T.ANY or tr is T.ANY:
                    return
                if isinstance(tl, T.TupleType) and any(m is T.ANY for m in tl.members):
                    return
                if isinstance(tr, T.TupleType) and any(m is T.ANY for m in tr.members):
                    return
                if wtype is T.PROP:
                    pk1, pk2 = _as_prop_kind(tl), _as_prop_kind(tr)
                    if pk1 is None or pk2 is None:
                        e.fail_scope(self.scope, f"Prop.combinable.combine expects Props, got {tl.display()} and {tr.display()}")
                    elif pk1 is T.BOTTOM_PROP or pk2 is T.BOTTOM_PROP:
                        e.narrow(res_c, T.BOTTOM_PROP, self.scope, pname)
                    elif pk1 is T.TOP_PROP and pk2 is T.TOP_PROP:
                        e.narrow(res_c, T.TOP_PROP, self.scope, pname)
                    else:
                        e.narrow(res_c, T.PROP, self.scope, pname)
                    self.done = True
                    return
                if wtype is T.TYPE and not (isinstance(tl, T.TypeValueType) and isinstance(tr, T.TypeValueType)):
                    e.fail_scope(self.scope, f"Type.combinable.combine expects Types, got {tl.display()} and {tr.display()}")
                    self.done = True
                    return
                if isinstance(wtype, T.ArrowType) and not (isinstance(tl, T.ProcValueType) and isinstance(tr, T.ProcValueType)):
                    e.fail_scope(self.scope, f"Arrow combinable expects procedures, got {tl.display()} and {tr.display()}")
                    self.done = True
                    return
                if isinstance(wtype, T.StructureType) and not (isinstance(tl, T.StructureValueType) and isinstance(tr, T.StructureValueType)):
                    e.fail_scope(self.scope, f"{wtype.name}.combinable expects structure values, got {tl.display()} and {tr.display()}")
                    self.done = True
                    return
                comb = combine_property_values(tl, tr)
                if comb is None:
                    e.fail_scope(self.scope, f"{pname} disagreement: {tl.display()} vs {tr.display()}")
                else:
                    e.narrow(res_c, comb, self.scope, pname)
                self.done = True

        e0.spawn(_CombinableProp(e0.next_prop_id(), scope, pname), [lc, rc, res_c])

    comb_arrow = T.ArrowType(T.TupleType((wtype, wtype)), wtype, "=>")
    comb_proc = T.ProcValueType(comb_arrow, BuiltinProcImpl(pname, _wire_combine), pname)
    st = T.StructureType(
        name="Combinable",
        lineage=("Combinable",),
        fields=(
            ("T", T.TYPE),
            ("combine", comb_arrow),
            ("idem%", T.PROP),
            ("comm%", T.PROP),
            ("assoc%", T.PROP),
        ),
        base_field="T",
    )
    return T.StructureValueType(
        struct_type=st,
        values=(
            ("T", T.TypeValueType(wtype)),
            ("combine", comb_proc),
            ("idem%", T.TOP_PROP),
            ("comm%", T.TOP_PROP),
            ("assoc%", T.TOP_PROP),
        ),
    )


def lookup_type_property(wtype: T.WType, atom_name: str) -> Optional[T.WType]:
    if (wtype, atom_name) in _TYPE_PROPERTIES:
        return _TYPE_PROPERTIES[(wtype, atom_name)]
    # DisjointUnion tag constructors: `Total(Y).succeed` -> proc `Y <=>> Total(Y)`
    if isinstance(wtype, T.DisjointUnionType):
        vt = wtype.get_variant(atom_name)
        if vt is not None:
            def _wire_inject(eng: Engine, scope: Scope, arg_c: Cell, res_c: Cell, rev: bool) -> None:
                in_c, out_c = (res_c, arg_c) if rev else (arg_c, res_c)

                class _InjectProp(Propagator):
                    def step(self, e: Engine) -> None:
                        e.narrow(in_c, vt, self.scope, f"du-arg:{atom_name}")
                        e.narrow(out_c, wtype, self.scope, f"du-out:{atom_name}")
                        if self.scope.is_failed():
                            self.done = True
                            return
                        at = e.read(in_c, self.scope)
                        rt = e.read(out_c, self.scope)
                        # Backward check/extract: if out_c is already a tagged variant!
                        if isinstance(rt, T.VariantSingletonType):
                            if rt.tag != atom_name:
                                e.fail_scope(self.scope, f"DisjointUnion tag mismatch: {rt.tag} vs {atom_name}")
                                self.done = True
                                return
                            e.narrow(in_c, rt.payload, self.scope, f"du-proj:{atom_name}")
                            at = e.read(in_c, self.scope)
                        # Forward inject / refine: push narrowed `in_c` into `out_c`!
                        if at is not T.ANY:
                            target_v = T.VariantSingletonType(wtype, atom_name, at)
                            e.narrow(out_c, target_v, self.scope, f"du-inj:{atom_name}")
                            if T.is_singleton(at) and e.read(out_c, self.scope) == target_v:
                                self.done = True

                eng.spawn(_InjectProp(eng.next_prop_id(), scope, f"DU{atom_name}"), [in_c, out_c])

            return T.ProcValueType(
                T.ArrowType(vt, wtype, "<=>>"),
                BuiltinProcImpl(f"DU{atom_name}", _wire_inject),
                f"{wtype.display()}{atom_name}",
            )
    # Assignable(X).get and Assignable(X).set type properties
    if isinstance(wtype, T.AssignableType):
        if atom_name == ".get":
            return make_assignable_get_proc(wtype.elem)
        if atom_name == ".set":
            return make_assignable_set_proc(wtype.elem)
    return None


# ---------------------------------------------------------------------------
# Action Sequencing (`;` for Actions), `new`, and `Assignable(X).get/.set`
# ---------------------------------------------------------------------------

def _ast_has_action(node: A.AstNode, env: Dict[str, Cell], eng: Engine, scope: Scope) -> bool:
    """Return True if `node` contains an action operator (`new`, `:=`, `+:=`, ...),
    a call to an action arrow (`~>`, `~>>`), or `.get`/`.set` on an Assignable."""
    if isinstance(node, (A.AstClosure, A.AstStreamGen)):
        return False  # Closure & stream literals are values; their body runs only when called/pulled!
    if isinstance(node, A.AstForLoop):
        if _ast_has_action(node.stream_expr, env, eng, scope) or _ast_has_action(node.body, env, eng, scope):
            return True
        if isinstance(node.stream_expr, A.AstIdentifier):
            c = env.get(node.stream_expr.identifier)
            if c is not None:
                st = eng.read(c, scope)
                if isinstance(st, (T.StreamType, T.StreamValueType)) and st.is_action:
                    return True
        return False
    if isinstance(node, A.AstCall):
        fn = node.funct()
        if isinstance(fn, A.AstIdentifier):
            if fn.identifier in ACTION_OP_IDS or fn.identifier in ("delete", "isAlive", "withRegion", "regionNew"):
                return True
            c = env.get(fn.identifier)
            if c is not None:
                ft = eng.read(c, scope)
                arrow = ft.arrow if isinstance(ft, T.ProcValueType) else (ft if isinstance(ft, T.ArrowType) else None)
                if arrow is not None and "~" in arrow.kind:
                    return True
                if isinstance(ft, (T.AssignableType, T.AssignableRefType)):
                    return True
        if (
            isinstance(node.param(), A.AstLiteral)
            and node.param().const in (".get", ".set", ".new", ".isAlive")
            and not (isinstance(fn, A.AstIdentifier) and fn.identifier == "$builtin")
        ):
            return True
        return _ast_has_action(fn, env, eng, scope) or _ast_has_action(node.param(), env, eng, scope)
    if isinstance(node, A.AstEqual):
        return _ast_has_action(node.lhs, env, eng, scope) or _ast_has_action(node.rhs, env, eng, scope)
    if isinstance(node, A.AstTuple):
        return any(_ast_has_action(m, env, eng, scope) for m in node.members)
    if isinstance(node, A.AstSemicolon):
        return any(_ast_has_action(s, env, eng, scope) for s in node.stmts)
    if isinstance(node, A.AstSuccessTarget):
        return _ast_has_action(node.expr, env, eng, scope)
    return False


def _block_has_actions(stmts: Sequence[A.AstNode], env: Dict[str, Cell], eng: Engine, scope: Scope) -> bool:
    return any(_ast_has_action(st, env, eng, scope) for st in stmts)


class SeqStepProp(Propagator):
    """Sequences statements in an action `;` block strictly left-to-right in `TimeOrder`."""

    def __init__(
        self,
        pid: int,
        scope: Scope,
        stmts: Sequence[A.AstNode],
        env: Dict[str, Cell],
        out_cell: Cell,
    ) -> None:
        super().__init__(pid, scope, name=f"ActionSeq({len(stmts)})")
        self.stmts = tuple(stmts)
        self.env = env
        self.out_cell = out_cell
        self.idx = -1
        self.step_start_prop = len(scope.propagators)
        self.step_start_child = len(scope.children)
        self._quiesced = False
        scope.seq_watchers.append(self)

    def _current_step_done(self) -> bool:
        if self._quiesced:
            return True
        for p in self.scope.propagators[self.step_start_prop :]:
            if p is self:
                continue
            if not p.done:
                return False
        for ch in self.scope.children[self.step_start_child :]:
            if not ch.failed and ch.has_active_propagators():
                return False
        return True

    def step(self, eng: Engine) -> None:
        if self.scope.is_failed():
            self.done = True
            return
        if self.idx >= 0 and not self._current_step_done():
            return
        self._quiesced = False
        self.idx += 1
        self.step_start_prop = len(self.scope.propagators)
        self.step_start_child = len(self.scope.children)
        if self.idx >= len(self.stmts) - 1:
            if self in self.scope.seq_watchers:
                self.scope.seq_watchers.remove(self)
            self.done = True
            compile_expr(self.stmts[-1], self.env, eng, self.scope, self.out_cell)
            return
        sink = eng.new_cell(f"act_stmt_{self.idx}")
        compile_expr(self.stmts[self.idx], self.env, eng, self.scope, sink)
        # Re-check in case statement compiled synchronously with zero pending propagators
        if self._current_step_done():
            eng.enqueue(self)


def _compile_action_sequence(
    stmts: Sequence[A.AstNode],
    env: Dict[str, Cell],
    eng: Engine,
    scope: Scope,
    out_cell: Cell,
) -> None:
    prop = SeqStepProp(eng.next_prop_id(), scope, stmts, env, out_cell)
    eng.enqueue(prop)


def _compile_alloc_assignable(
    arg_node: A.AstNode,
    env: Dict[str, Cell],
    eng: Engine,
    scope: Scope,
    out_cell: Cell,
    label: str = "",
    lifetime: str = "heap",
) -> None:
    """Compile `new`/`local`/`static` in all forms: `kw T`, `kw T initVal`, `kw(T, initVal)`, or `kw initVal`."""
    owner_id = scope.local_owner_id if lifetime == "local" else 0
    kw = "new" if lifetime == "heap" else lifetime

    # Check for two-arg space/juxtaposition form `new Nat 0` or `local List(Nat) [1, 2]`!
    if isinstance(arg_node, A.AstCall) and not _is_op_call(arg_node, OP_COMMA):
        fn_ast = arg_node.funct()
        val_ast = arg_node.param()
        if not (isinstance(val_ast, A.AstLiteral) and T.is_atom_literal(val_ast.const)):
            # Probe whether `fn_ast` evaluates to a concrete `TypeValueType` (e.g. `Nat`, `List(Nat)`),
            # as opposed to a `TypeConstructorType` like `List` in `new List(Nat)`!
            tmp_sc = eng.new_scope(scope, name=f"{kw}_probe")
            fn_c = eng.new_cell(f"{kw}_fn")
            compile_expr(fn_ast, env, eng, tmp_sc, fn_c)
            eng.run_only(tmp_sc)
            ft = eng.read(fn_c, tmp_sc)
            if isinstance(ft, T.TypeValueType):
                val_c = eng.new_cell(f"{kw}_init")
                compile_expr(val_ast, env, eng, scope, val_c)

                class _AllocTwoArgProp(Propagator):
                    def step(self, e: Engine) -> None:
                        vt = e.read(val_c, self.scope)
                        if vt is T.ANY:
                            return
                        elem_check = ft.target.elem if isinstance(ft.target, T.PointerType) else ft.target
                        if isinstance(vt, T.AssignableRefType) and not isinstance(elem_check, T.AssignableType):
                            vt = e.read_ref(vt, self.scope)
                            if vt is None:
                                if not self.scope.is_failed():
                                    e.fail_scope(self.scope, f"read of uninitialized Assignable in {kw}")
                                self.done = True
                                return
                        if isinstance(ft.target, T.PointerType):
                            ref: Optional[T.WType] = e.alloc_pointer(
                                ft.target.elem, vt, self.scope, label=label, lifetime=lifetime, owner_id=owner_id
                            )
                        else:
                            ref = e.alloc_assignable(
                                ft.target, vt, self.scope, label=label, lifetime=lifetime, owner_id=owner_id
                            )
                        if ref is not None:
                            e.narrow(out_cell, ref, self.scope, f"{kw}-init")
                        self.done = True

                eng.spawn(_AllocTwoArgProp(eng.next_prop_id(), scope, f"{kw}({ft.target.display()})"), [val_c])
                return

    # Single-argument form: `kw T`, `kw(T, v)`, or `kw v`
    arg_c = eng.new_cell(f"{kw}_arg")
    compile_expr(arg_node, env, eng, scope, arg_c)

    class _AllocSingleProp(Propagator):
        def step(self, e: Engine) -> None:
            at = e.read(arg_c, self.scope)
            if at is T.ANY:
                return
            # `kw(T, v)`
            if isinstance(at, T.TupleType) and len(at.members) == 2 and isinstance(at.members[0], T.TypeValueType):
                elem_t = at.members[0].target
                init_v = at.members[1]
                if init_v is T.ANY:
                    return
                elem_check2 = elem_t.elem if isinstance(elem_t, T.PointerType) else elem_t
                if isinstance(init_v, T.AssignableRefType) and not isinstance(elem_check2, T.AssignableType):
                    init_v = e.read_ref(init_v, self.scope)
                    if init_v is None:
                        if not self.scope.is_failed():
                            e.fail_scope(self.scope, f"read of uninitialized Assignable in {kw}")
                        self.done = True
                        return
                if isinstance(elem_t, T.PointerType):
                    ref_p: Optional[T.WType] = e.alloc_pointer(
                        elem_t.elem, init_v, self.scope, label=label, lifetime=lifetime, owner_id=owner_id
                    )
                else:
                    ref_p = e.alloc_assignable(
                        elem_t, init_v, self.scope, label=label, lifetime=lifetime, owner_id=owner_id
                    )
                if ref_p is not None:
                    e.narrow(out_cell, ref_p, self.scope, f"{kw}-pair")
                self.done = True
                return
            # `kw T` or `kw Pointer(T)` (uninitialized)
            if isinstance(at, T.TypeValueType):
                if isinstance(at.target, T.PointerType):
                    ref_u: Optional[T.WType] = e.alloc_pointer(
                        at.target.elem, None, self.scope, label=label, lifetime=lifetime, owner_id=owner_id
                    )
                else:
                    ref_u = e.alloc_assignable(
                        at.target, None, self.scope, label=label, lifetime=lifetime, owner_id=owner_id
                    )
                if ref_u is not None:
                    e.narrow(out_cell, ref_u, self.scope, f"{kw}-type")
                self.done = True
                return
            # `kw p` where `p : Pointer(T)` -> allocates `Assignable(Pointer(T))` initialized to `p`!
            if isinstance(at, T.PointerRefType):
                ref_ptr = e.alloc_assignable(
                    T.PointerType(at.elem), at, self.scope, label=label, lifetime=lifetime, owner_id=owner_id
                )
                if ref_ptr is not None:
                    e.narrow(out_cell, ref_ptr, self.scope, f"{kw}-ptr")
                self.done = True
                return
            # `kw v` (infer element type from initial value!)
            if isinstance(at, T.ConstantType):
                parsed = T.parse_constant(T.NAT, at.raw)
                if parsed is T.EMPTY:
                    parsed = T.parse_constant(T.INT, at.raw)
                if parsed is T.EMPTY:
                    parsed = T.parse_constant(T.REAL, at.raw)
                if parsed is T.EMPTY:
                    parsed = T.parse_constant(T.STRING, at.raw)
                if parsed is T.EMPTY:
                    e.fail_scope(self.scope, f"cannot infer type for {kw} {at.raw}")
                    self.done = True
                    return
                elem_t = parsed.base if isinstance(parsed, T.SingletonType) else parsed
                ref = e.alloc_assignable(elem_t, parsed, self.scope, label=label, lifetime=lifetime, owner_id=owner_id)
                if ref is not None:
                    e.narrow(out_cell, ref, self.scope, f"{kw}-lit")
                self.done = True
                return
            if isinstance(at, T.SingletonType):
                ref = e.alloc_assignable(at.base, at, self.scope, label=label, lifetime=lifetime, owner_id=owner_id)
                if ref is not None:
                    e.narrow(out_cell, ref, self.scope, f"{kw}-val")
                self.done = True
                return
            if isinstance(at, T.StructureValueType):
                ref = e.alloc_assignable(
                    at.struct_type, at, self.scope, label=label, lifetime=lifetime, owner_id=owner_id
                )
                if ref is not None:
                    e.narrow(out_cell, ref, self.scope, f"{kw}-struct")
                self.done = True
                return

    eng.spawn(_AllocSingleProp(eng.next_prop_id(), scope, f"Alloc({kw})"), [arg_c])


def make_assignable_get_proc(elem: T.WType) -> T.ProcValueType:
    """Construct `Assignable(elem).get : Assignable(elem) ~>> elem`."""
    def _wire_get(eng: Engine, scope: Scope, arg_c: Cell, res_c: Cell, rev: bool) -> None:
        class _GetProp(Propagator):
            def step(self, e: Engine) -> None:
                at = e.read(arg_c, self.scope)
                if at is T.ANY:
                    return
                if isinstance(at, T.AssignableRefType):
                    val = e.read_ref(at, self.scope)
                    if val is None:
                        if not self.scope.is_failed():
                            e.fail_scope(self.scope, f"read of uninitialized Assignable {at.display()}")
                    else:
                        wval = val if isinstance(val, T.WType) else getattr(val, "abstract_type", T.ANY)
                        e.narrow(res_c, wval, self.scope, "Assignable.get")
                    self.done = True
                    return
                if isinstance(at, T.AssignableType):
                    e.narrow(res_c, at.elem, self.scope, "Assignable.get-type")
                    return
                e.fail_scope(self.scope, f"Assignable.get expected Assignable, got {at.display()}")
                self.done = True

        eng.spawn(_GetProp(eng.next_prop_id(), scope, "Assignable.get"), [arg_c, res_c])

    return T.ProcValueType(
        T.ArrowType(T.AssignableType(elem), elem, "~>>"),
        BuiltinProcImpl(f"Assignable({elem.display()}).get", _wire_get),
        f"Assignable({elem.display()}).get",
    )


def make_assignable_set_proc(elem: T.WType) -> T.ProcValueType:
    """Construct `Assignable(elem).set : (Assignable(elem) * elem) ~>> elem`."""
    def _wire_set(eng: Engine, scope: Scope, arg_c: Cell, res_c: Cell, rev: bool) -> None:
        lc = eng.new_cell("set_ref")
        rc = eng.new_cell("set_val")
        eng.spawn(TupleProp(eng.next_prop_id(), scope, (lc, rc), arg_c), [lc, rc, arg_c])

        class _SetProp(Propagator):
            def step(self, e: Engine) -> None:
                lt = e.read(lc, self.scope)
                rt = e.read(rc, self.scope)
                if lt is T.ANY or rt is T.ANY:
                    return
                if not isinstance(lt, T.AssignableRefType):
                    e.fail_scope(self.scope, f"Assignable.set expected Assignable handle, got {lt.display()}")
                    self.done = True
                    return
                if isinstance(rt, T.AssignableRefType):
                    rt = e.read_ref(rt, self.scope)
                    if rt is None:
                        if not self.scope.is_failed():
                            e.fail_scope(self.scope, "read of uninitialized Assignable")
                        self.done = True
                        return
                written = e.write_ref(lt, rt, self.scope)
                if written is not None and isinstance(written, T.WType):
                    e.narrow(res_c, written, self.scope, "Assignable.set")
                self.done = True

        eng.spawn(_SetProp(eng.next_prop_id(), scope, "Assignable.set"), [lc, rc, res_c])

    return T.ProcValueType(
        T.ArrowType(T.TupleType((T.AssignableType(elem), elem)), elem, "~>>"),
        BuiltinProcImpl(f"Assignable({elem.display()}).set", _wire_set),
        f"Assignable({elem.display()}).set",
    )



# ---------------------------------------------------------------------------
# Lazy Streams (`{' ... }` pure, `{~' ... }` action), `yield`, and `for`
# ---------------------------------------------------------------------------

def _is_yield_call(node: A.AstNode) -> bool:
    return (
        isinstance(node, A.AstCall)
        and isinstance(node.funct(), A.AstIdentifier)
        and node.funct().identifier == "yield"
    )


def _is_yield_from_call(node: A.AstNode) -> bool:
    return (
        isinstance(node, A.AstCall)
        and isinstance(node.funct(), A.AstIdentifier)
        and node.funct().identifier == "yieldFrom"
    )


def _ast_contains_yield(node: A.AstNode) -> bool:
    if isinstance(node, (A.AstClosure, A.AstStreamGen)):
        return False
    if _is_yield_call(node) or _is_yield_from_call(node):
        return True
    if isinstance(node, A.AstForLoop):
        return _ast_contains_yield(node.stream_expr) or _ast_contains_yield(node.body)
    if isinstance(node, A.AstSemicolon):
        return any(_ast_contains_yield(s) for s in node.stmts)
    if isinstance(node, A.AstEqual):
        return _ast_contains_yield(node.lhs) or _ast_contains_yield(node.rhs)
    if isinstance(node, A.AstTuple):
        return any(_ast_contains_yield(m) for m in node.members)
    if isinstance(node, A.AstSuccessTarget):
        return _ast_contains_yield(node.expr)
    if isinstance(node, A.AstCall):
        fb = _extract_fallback_call(node)
        if fb is not None:
            branches, arg_n = fb
            if _ast_contains_yield(arg_n):
                return True
            return any(isinstance(b, A.AstClosure) and _ast_contains_yield(b.expr) for b in branches)
        return _ast_contains_yield(node.funct()) or _ast_contains_yield(node.param())
    return False


def _flatten_fallback_expr(node: A.AstNode) -> Optional[List[A.AstNode]]:
    """Flatten a `~` fallback chain `A ~ B ~ C` into `[A, B, C]`."""
    if _is_op_call(node, OP_FALLBACK) or _is_op_call(node, '{(74)["~" ](74)}'):
        param = node.param()
        if isinstance(param, A.AstTuple) and len(param.members) == 2:
            left_l = _flatten_fallback_expr(param.members[0])
            right_l = _flatten_fallback_expr(param.members[1])
            return (left_l if left_l is not None else [param.members[0]]) + (
                right_l if right_l is not None else [param.members[1]]
            )
    return None


def _extract_fallback_call(node: A.AstNode) -> Optional[Tuple[List[A.AstNode], A.AstNode]]:
    """Match either `(C1 ~ C2 ~ ...)(arg)` or `arg | (C1 ~ C2 ~ ...)`."""
    if isinstance(node, A.AstCall):
        if _is_op_call(node, OP_PIPE):
            param = node.param()
            if isinstance(param, A.AstTuple) and len(param.members) == 2:
                branches = _flatten_fallback_expr(param.members[1])
                if branches is not None:
                    return branches, param.members[0]
        else:
            branches = _flatten_fallback_expr(node.funct())
            if branches is not None:
                return branches, node.param()
    return None


def _is_fresh_binding_lhs(node: A.AstNode) -> bool:
    """True when `lhs` of `lhs = rhs` introduces only fresh binder(s), so `=` cannot fail as a guard."""
    if isinstance(node, (A.AstNewIdentifier, A.AstNewFreeIdentifier, A.AstUnderscoreId)):
        return True
    if _is_op_call(node, OP_SPECIFY_TYPE):
        param = node.param()
        if isinstance(param, A.AstTuple) and len(param.members) == 2:
            lhs_t = param.members[0]
            if isinstance(lhs_t, A.AstTuple):
                return all(_is_fresh_binding_lhs(m) for m in lhs_t.members)
            return _is_fresh_binding_lhs(lhs_t)
    if _is_op_call(node, OP_COMMA):
        param = node.param()
        if isinstance(param, A.AstTuple):
            return all(_is_fresh_binding_lhs(m) for m in param.members)
    if isinstance(node, A.AstTuple):
        return all(_is_fresh_binding_lhs(m) for m in node.members)
    return False


def _is_total_pattern(node: Optional[A.AstNode]) -> bool:
    """True when a closure/for pattern binds unconditionally (cannot fail on matching)."""
    if node is None or isinstance(node, (A.AstNewIdentifier, A.AstNewFreeIdentifier, A.AstUnderscoreId)):
        return True
    prod = _extract_product_members(node)
    if prod is not None:
        return all(_is_total_pattern(m) for m in prod)
    if isinstance(node, A.AstCall) and _looks_like_type_pattern(node):
        return isinstance(node.param(), (A.AstNewIdentifier, A.AstNewFreeIdentifier, A.AstUnderscoreId))
    if isinstance(node, A.AstIdentifier):
        return True
    return False


_TOTAL_BUILTIN_NAMES: Set[str] = {
    "+", "-", "×", "^", "+'/-'", "×'/'", "sciw+/-", "sciw*/", "sciwNeg", "sciw^",
    ",", ",_", "[...]", "[h|t]", "->", "cmpBool", "cmpProp",
    "nTuple", "oneTuple", "listOperator", "prependList", "namedValue", "product",
    "$builtin.product", "$builtin.specifyType",
    "specifyType", "specifyTypeBool", "specifyTypeProp", "inBool", "inProp",
    "compareChainBool", "compareChainProp", "And%", "Or%", "Not%", "Implies%", "Iff%",
    "Forall%", "Exists%", "ExistsUnique%", "Totalise", "take", "takeStream", "isAlive",
    "yield", "yieldFrom", "pipe", "unionInfix", "intersectionInfix",
    "sqrt", "sin", "cos", "tan", "exp", "log", "abs",
}


def _is_proc_total(ft: T.WType) -> bool:
    """Return True if `ft` is known to be a total procedure or total action."""
    if isinstance(ft, T.ProcValueType):
        if isinstance(ft.impl, CombinedProcImpl) and ft.impl.mode == "~":
            return _is_proc_total(ft.impl.right)
        if isinstance(ft.impl, BuiltinProcImpl) and ft.impl.name in _TOTAL_BUILTIN_NAMES:
            return True
        return ft.arrow.kind in ("=>>", "<=>>", "<<=>>", "~>>", "🕱=>>", "🕱~>>")
    if isinstance(ft, T.ArrowType):
        return ft.kind in ("=>>", "<=>>", "<<=>>", "~>>", "🕱=>>", "🕱~>>")
    return True


def _check_stream_purity(
    node: A.AstNode,
    env: Dict[str, Cell],
    eng: Engine,
    scope: Scope,
) -> Optional[str]:
    """Verify a pure `{' ... }` stream generator performs no side-effecting actions.

    Returns an error string if impure, or None if pure.
    """
    if isinstance(node, (A.AstClosure, A.AstStreamGen)):
        return None
    if isinstance(node, A.AstForLoop):
        err = _check_stream_purity(node.stream_expr, env, eng, scope)
        if err:
            return err
        if isinstance(node.stream_expr, A.AstIdentifier):
            c = env.get(node.stream_expr.identifier)
            if c is not None:
                st = eng.read(c, scope)
                if isinstance(st, (T.StreamType, T.StreamValueType)) and st.is_action:
                    return (
                        f"pure stream {{' ... }} cannot iterate over side-effectful ActionStream "
                        f"'{node.stream_expr.identifier}'; use action stream {{~' ... }} instead"
                    )
        return _check_stream_purity(node.body, env, eng, scope)
    if isinstance(node, A.AstSemicolon):
        for s in node.stmts:
            err = _check_stream_purity(s, env, eng, scope)
            if err:
                return err
        return None
    if isinstance(node, A.AstEqual):
        return _check_stream_purity(node.lhs, env, eng, scope) or _check_stream_purity(node.rhs, env, eng, scope)
    if isinstance(node, A.AstTuple):
        for m in node.members:
            err = _check_stream_purity(m, env, eng, scope)
            if err:
                return err
        return None
    if isinstance(node, A.AstSuccessTarget):
        return _check_stream_purity(node.expr, env, eng, scope)
    if isinstance(node, A.AstCall):
        # Immediately invoked fallback branches `(C1 ~ C2)(arg)` or `arg | (C1 ~ C2)`
        fb = _extract_fallback_call(node)
        if fb is not None:
            branches, arg_n = fb
            err = _check_stream_purity(arg_n, env, eng, scope)
            if err:
                return err
            for b in branches:
                if isinstance(b, A.AstClosure):
                    err_b = _check_stream_purity(b.expr, env, eng, scope)
                    if err_b:
                        return err_b
                else:
                    err_b = _check_stream_purity(b, env, eng, scope)
                    if err_b:
                        return err_b
            return None
        fn = node.funct()
        if isinstance(fn, A.AstIdentifier):
            if fn.identifier in ACTION_OP_IDS or fn.identifier in ("delete", "isAlive", "withRegion", "regionNew"):
                return (
                    f"pure stream {{' ... }} cannot perform side-effecting action '{fn.identifier}'; "
                    f"use action stream {{~' ... }} instead"
                )
            c = env.get(fn.identifier)
            if c is not None:
                ft = eng.read(c, scope)
                arrow = ft.arrow if isinstance(ft, T.ProcValueType) else (ft if isinstance(ft, T.ArrowType) else None)
                if arrow is not None and "~" in arrow.kind:
                    return (
                        f"pure stream {{' ... }} cannot call action '{fn.identifier}' ({arrow.kind}); "
                        f"use action stream {{~' ... }} instead"
                    )
                if isinstance(ft, (T.AssignableType, T.AssignableRefType, T.PointerType, T.PointerRefType)):
                    return (
                        f"pure stream {{' ... }} cannot access mutable reference '{fn.identifier}'; "
                        f"use action stream {{~' ... }} instead"
                    )
        if (
            isinstance(node.param(), A.AstLiteral)
            and node.param().const in (".get", ".set", ".new", ".isAlive")
            and not (isinstance(fn, A.AstIdentifier) and fn.identifier == "$builtin")
        ):
            return (
                f"pure stream {{' ... }} cannot perform mutable reference action '{node.param().const}'; "
                f"use action stream {{~' ... }} instead"
            )
        if _is_yield_from_call(node) and isinstance(node.param(), A.AstIdentifier):
            c = env.get(node.param().identifier)
            if c is not None:
                st = eng.read(c, scope)
                if isinstance(st, (T.StreamType, T.StreamValueType)) and st.is_action:
                    return (
                        f"pure stream {{' ... }} cannot yieldFrom side-effectful ActionStream "
                        f"'{node.param().identifier}'; use action stream {{~' ... }} instead"
                    )
        return _check_stream_purity(fn, env, eng, scope) or _check_stream_purity(node.param(), env, eng, scope)
    if isinstance(node, A.AstIdentifier):
        c = env.get(node.identifier)
        if c is not None:
            ft = eng.read(c, scope)
            if isinstance(ft, (T.AssignableRefType, T.PointerRefType)):
                return (
                    f"pure stream {{' ... }} cannot read mutable reference '{node.identifier}'; "
                    f"use action stream {{~' ... }} instead"
                )
    return None


def _check_stream_body_total(
    node: A.AstNode,
    env: Dict[str, Cell],
    eng: Engine,
    scope: Scope,
) -> Optional[str]:
    """Statically verify that a stream generator body (and every expression containing `yield`)
    is total and cannot fail. Returns an error string if a potential failure is found, or None."""
    if isinstance(node, (A.AstClosure, A.AstStreamGen)):
        return None
    if isinstance(node, A.AstSemicolon):
        for s in node.stmts:
            err = _check_stream_body_total(s, env, eng, scope)
            if err:
                return err
        return None
    if isinstance(node, A.AstForLoop):
        if not _is_total_pattern(node.pattern):
            return (
                f"stream generator body must be total (cannot fail): 'for' pattern '{node.pattern}' "
                f"may fail to match"
            )
        err_s = _check_stream_body_total(node.stream_expr, env, eng, scope)
        if err_s:
            return err_s
        return _check_stream_body_total(node.body, env, eng, scope)
    if isinstance(node, A.AstEqual):
        if not _is_fresh_binding_lhs(node.lhs):
            return (
                f"stream generator body must be total (cannot fail): equality guard '{node}' may fail; "
                f"wrap guards in a total fallback '{{ : guard; ... }} ~ {{ : ... }}'"
            )
        return _check_stream_body_total(node.rhs, env, eng, scope)
    if isinstance(node, A.AstTuple):
        for m in node.members:
            err = _check_stream_body_total(m, env, eng, scope)
            if err:
                return err
        return None
    if isinstance(node, A.AstSuccessTarget):
        return _check_stream_body_total(node.expr, env, eng, scope)
    if isinstance(node, A.AstCall):
        if _is_yield_call(node) or _is_yield_from_call(node):
            return _check_stream_body_total(node.param(), env, eng, scope)

        # Total guarded fallback `(C1 ~ C2 ~ ... ~ Ck)(arg)` or `arg | (C1 ~ C2 ~ ... ~ Ck)`:
        # C1..C_{k-1} may have guards BEFORE any `yield`, NEVER after `yield`;
        # final fallback C_k MUST be completely total!
        fb = _extract_fallback_call(node)
        if fb is not None:
            branches, arg_n = fb
            err_a = _check_stream_body_total(arg_n, env, eng, scope)
            if err_a:
                return err_a
            for idx, br in enumerate(branches):
                is_last = idx == len(branches) - 1
                if isinstance(br, A.AstClosure):
                    if is_last:
                        if not _is_total_pattern(br.domain):
                            return (
                                "stream generator body must be total (cannot fail): "
                                "final fallback branch of '~' has a partial pattern that may fail"
                            )
                        err_last = _check_stream_body_total(br.expr, env, eng, scope)
                        if err_last:
                            return (
                                "stream generator body must be total (cannot fail): "
                                f"final fallback branch of '~' may still fail ({err_last})"
                            )
                    else:
                        # Non-final branch: guards allowed BEFORE first yield, NOT in/after yield!
                        stmts = br.expr.stmts if isinstance(br.expr, A.AstSemicolon) else (br.expr,)
                        seen_yield = False
                        for st in stmts:
                            if _ast_contains_yield(st):
                                seen_yield = True
                            if seen_yield:
                                err_y = _check_stream_body_total(st, env, eng, scope)
                                if err_y:
                                    return (
                                        "stream generator body must be total (cannot fail): "
                                        f"expression containing or following yield inside '~' branch may fail ({err_y})"
                                    )
                elif is_last and isinstance(br, A.AstIdentifier):
                    c = env.get(br.identifier)
                    if c is not None:
                        ft = eng.read(c, scope)
                        if not _is_proc_total(ft):
                            return (
                                "stream generator body must be total (cannot fail): "
                                f"final fallback '{br.identifier}' is partial and may fail"
                            )
            return None

        # `@⊥` (or `@P` on arbitrary non-structure/non-⊤ Prop) may fail!
        if _is_op_call(node, OP_AT):
            p = node.param()
            if isinstance(p, A.AstStructureType):
                return None
            if isinstance(p, A.AstIdentifier) and p.identifier in ("$Top", '{["⊤"]}'):
                return None
            if isinstance(p, A.AstIdentifier) and p.identifier in ("$Bottom", '{["⊥"]}'):
                return "stream generator body must be total (cannot fail): '@⊥' always fails"
            return (
                f"stream generator body must be total (cannot fail): '@{p}' may fail; "
                f"wrap in a total fallback '{{ : ... }} ~ {{ : ... }}'"
            )

        # Fail-or-left comparison / membership operators (`<`, `>`, `<=`, `>=`, `≠`, `in`)
        if _is_op_call(node, OP_CMP_FAIL) or _is_op_call(node, OP_IN_FAIL):
            return (
                f"stream generator body must be total (cannot fail): partial guard '{node}' may fail; "
                f"wrap in a total fallback '{{ : guard; ... }} ~ {{ : ... }}' or use Bool comparisons ('<?', '==', 'in?')"
            )

        # Direct call to an inline closure literal
        fn = node.funct()
        if isinstance(fn, A.AstClosure):
            if not _is_total_pattern(fn.domain):
                return "stream generator body must be total (cannot fail): inline closure has partial pattern"
            err_a = _check_stream_body_total(node.param(), env, eng, scope)
            if err_a:
                return err_a
            return _check_stream_body_total(fn.expr, env, eng, scope)

        # Direct call to a bound procedure / stream
        if isinstance(fn, A.AstIdentifier):
            c = env.get(fn.identifier)
            if c is not None:
                ft = eng.read(c, scope)
                if isinstance(ft, (T.StreamType, T.StreamValueType)):
                    return (
                        f"stream generator body must be total (cannot fail): calling stream '{fn.identifier}' "
                        f"directly fails on end-of-stream; use 'for `x in {fn.identifier} do ... od' or 'yieldFrom({fn.identifier})'"
                    )
                if isinstance(ft, (T.ProcValueType, T.ArrowType)) and not _is_proc_total(ft):
                    kind = ft.arrow.kind if isinstance(ft, T.ProcValueType) else ft.kind
                    return (
                        f"stream generator body must be total (cannot fail): call to partial procedure "
                        f"'{fn.identifier}' ({kind}) may fail; prove totality ('=>>'/'~>>') or wrap with '~' / Totalise"
                    )

        # `.next` on a stream is partial (fails on exhaustion)
        if isinstance(node.param(), A.AstLiteral) and node.param().const == ".next":
            return (
                "stream generator body must be total (cannot fail): '.next' fails on end-of-stream; "
                "use 'for `x in s do ... od' or wrap in a total '~' fallback"
            )

        return _check_stream_body_total(fn, env, eng, scope) or _check_stream_body_total(node.param(), env, eng, scope)
    return None


# --- Immutable Lazy Continuation Frames for Streams ---

@dataclass(frozen=True)
class _StmtFrame:
    node: A.AstNode
    env: Tuple[Tuple[str, Cell], ...]


@dataclass(frozen=True)
class _ForFrame:
    pattern: A.AstNode
    iter_state: Any
    iter_elem: T.WType
    iter_is_action: bool
    body: A.AstNode
    env: Tuple[Tuple[str, Cell], ...]


@dataclass(frozen=True)
class _YieldFromFrame:
    iter_state: Any
    iter_elem: T.WType
    iter_is_action: bool


@dataclass(frozen=True)
class _ListIterState:
    items: Tuple[T.WType, ...]
    idx: int


@dataclass(frozen=True)
class _TakeIterState:
    remaining: int
    inner_state: Any
    inner_elem: T.WType
    inner_is_action: bool


@dataclass(frozen=True)
class _GenState:
    frames: Tuple[Any, ...]
    elem_type: T.WType
    is_action: bool


def _to_iter_state(val: T.WType) -> Optional[Tuple[Any, T.WType, bool]]:
    """Extract `(iter_state, elem_type, is_action)` from a `StreamValueType`, `List`, or `FinSetValueType`."""
    if isinstance(val, T.StreamValueType):
        return val.state, val.elem, val.is_action
    if isinstance(val, T.SingletonType) and isinstance(val.base, T.ListType) and isinstance(val.value, tuple):
        return _ListIterState(val.value, 0), val.base.elem, False
    if isinstance(val, T.FinSetValueType):
        return _ListIterState(val.items, 0), val.elem, False
    return None


def _coerce_stream_item(val: T.WType, elem_type: T.WType, eng: Engine, scope: Scope) -> Optional[T.WType]:
    """Validate and narrow a yielded item against the stream's element type."""
    if isinstance(val, T.AssignableRefType) and not isinstance(elem_type, (T.AssignableType, T.AssignableRefType)):
        dv = eng.read_ref(val, scope)
        if dv is None:
            if not scope.is_failed():
                eng.fail_scope(scope, f"read of uninitialized Assignable {val.display()} in yield")
            return None
        val = dv if isinstance(dv, T.WType) else getattr(dv, "abstract_type", T.ANY)
    if elem_type is T.ANY:
        if isinstance(val, T.ConstantType):
            for cand in (T.NAT, T.INT, T.REAL, T.STRING):
                parsed = T.parse_constant(cand, val.raw)
                if parsed is not T.EMPTY:
                    return parsed
        return val
    if isinstance(val, T.ConstantType):
        parsed = T.parse_constant(elem_type, val.raw)
        if parsed is T.EMPTY:
            eng.fail_scope(scope, f"yielded constant {val.raw} does not fit Stream({elem_type.display()})")
            return None
        return parsed
    narrowed = T.meet(val, elem_type)
    if narrowed is T.EMPTY:
        eng.fail_scope(scope, f"yielded value {val.display()} does not fit Stream({elem_type.display()})")
        return None
    return narrowed


def step_stream(
    eng: Engine,
    scope: Scope,
    state: Any,
    max_internal_steps: int = 20000,
) -> Tuple[str, Any, Any]:
    """Advance a lazy stream by at most ONE yielded element.

    Returns:
      - `("yield", item_wtype, next_state)`
      - `("done", None, None)` on clean generator exit (end-of-stream)
      - `("error", reason, None)` on any failure inside the generator (NEVER swallowed as end-of-stream!)
    """
    if isinstance(state, _ListIterState):
        if state.idx >= len(state.items):
            return ("done", None, None)
        return ("yield", state.items[state.idx], _ListIterState(state.items, state.idx + 1))

    if isinstance(state, _TakeIterState):
        if state.remaining <= 0:
            return ("done", None, None)
        st, val, nxt = step_stream(eng, scope, state.inner_state, max_internal_steps=max_internal_steps)
        if st == "yield":
            return ("yield", val, _TakeIterState(state.remaining - 1, nxt, state.inner_elem, state.inner_is_action))
        return (st, val, nxt)

    if not isinstance(state, _GenState):
        return ("error", f"invalid stream state: {type(state).__name__}", None)

    stack: List[Any] = list(state.frames)
    steps = 0
    while stack:
        steps += 1
        if steps > max_internal_steps:
            return ("error", "stream step limit exceeded (non-productive loop without yield)", None)
        fr = stack.pop()

        if isinstance(fr, _YieldFromFrame):
            if not state.is_action and fr.iter_is_action:
                return (
                    "error",
                    "pure stream {' ... } cannot yieldFrom side-effectful ActionStream; use {~' ... } instead",
                    None,
                )
            st, item, rest_iter = step_stream(eng, scope, fr.iter_state)
            if st == "error":
                return ("error", item, None)
            if st == "done":
                continue
            check_sc = eng.new_scope(scope, name="yieldFrom_item")
            narrowed = _coerce_stream_item(item, state.elem_type, eng, check_sc)
            if check_sc.failed or narrowed is None:
                return ("error", check_sc.fail_reason or "yieldFrom element type mismatch", None)
            eng.commit_scope(check_sc, scope)
            stack.append(_YieldFromFrame(rest_iter, fr.iter_elem, fr.iter_is_action))
            return ("yield", narrowed, _GenState(tuple(stack), state.elem_type, state.is_action))

        if isinstance(fr, _ForFrame):
            if not state.is_action and fr.iter_is_action:
                return (
                    "error",
                    "pure stream {' ... } cannot iterate over side-effectful ActionStream; use {~' ... } instead",
                    None,
                )
            st, item, rest_iter = step_stream(eng, scope, fr.iter_state)
            if st == "error":
                return ("error", item, None)
            if st == "done":
                continue
            # Push remaining loop continuation before pushing this iteration's body
            stack.append(_ForFrame(fr.pattern, rest_iter, fr.iter_elem, fr.iter_is_action, fr.body, fr.env))
            iter_env = dict(fr.env)
            pat_sc = eng.new_scope(scope, name="for_bind")
            item_cell = eng.new_cell("for_item", item, pat_sc)
            _bind_header_pattern(fr.pattern, item_cell, iter_env, eng, pat_sc)
            eng.run_only(pat_sc)
            if pat_sc.failed:
                return ("error", pat_sc.fail_reason, None)
            eng.commit_scope(pat_sc, scope)
            stack.append(_StmtFrame(fr.body, tuple(iter_env.items())))
            continue

        if isinstance(fr, _StmtFrame):
            node = fr.node
            env_dict = dict(fr.env)

            # Sequence `s1; s2; ...` — pre-declare block bindings so later stmts see earlier `x = ...`
            if isinstance(node, A.AstSemicolon):
                _predeclare_block_idents(node, env_dict, eng, scope, shadow=True)
                shared_env = tuple(env_dict.items())
                for s in reversed(node.stmts):
                    stack.append(_StmtFrame(s, shared_env))
                continue

            # `yield(expr)`
            if _is_yield_call(node):
                eval_sc = eng.new_scope(scope, name="yield_eval")
                yc = eng.new_cell("yield_val")
                compile_expr(node.param(), env_dict, eng, eval_sc, yc)
                eng.run_only(eval_sc)
                if eval_sc.failed:
                    return ("error", eval_sc.fail_reason, None)
                raw_v = eng.read(yc, eval_sc)
                narrowed = _coerce_stream_item(raw_v, state.elem_type, eng, eval_sc)
                if eval_sc.failed or narrowed is None:
                    return ("error", eval_sc.fail_reason or "yield type mismatch", None)
                eng.commit_scope(eval_sc, scope)
                return ("yield", narrowed, _GenState(tuple(stack), state.elem_type, state.is_action))

            # `yieldFrom(streamExpr)`
            if _is_yield_from_call(node):
                eval_sc = eng.new_scope(scope, name="yieldFrom_eval")
                sc_cell = eng.new_cell("yieldFrom_src")
                compile_expr(node.param(), env_dict, eng, eval_sc, sc_cell)
                eng.run_only(eval_sc)
                if eval_sc.failed:
                    return ("error", eval_sc.fail_reason, None)
                src_v = eng.read(sc_cell, eval_sc)
                eng.commit_scope(eval_sc, scope)
                it = _to_iter_state(src_v)
                if it is None:
                    return ("error", f"yieldFrom expects a Stream or List, got {src_v.display()}", None)
                inner_state, inner_elem, inner_is_act = it
                if not state.is_action and inner_is_act:
                    return (
                        "error",
                        "pure stream {' ... } cannot yieldFrom side-effectful ActionStream; use {~' ... } instead",
                        None,
                    )
                # Tail-call optimization for recursive streams (`yieldFrom(natsFrom(n + 1))`)!
                if not stack and isinstance(inner_state, _GenState) and T.is_subtype(inner_elem, state.elem_type):
                    stack.extend(inner_state.frames)
                else:
                    stack.append(_YieldFromFrame(inner_state, inner_elem, inner_is_act))
                continue

            # `for pat in streamExpr do body od` inside a generator (lazy!)
            if isinstance(node, A.AstForLoop):
                eval_sc = eng.new_scope(scope, name="for_src_eval")
                sc_cell = eng.new_cell("for_src")
                compile_expr(node.stream_expr, env_dict, eng, eval_sc, sc_cell)
                eng.run_only(eval_sc)
                if eval_sc.failed:
                    return ("error", eval_sc.fail_reason, None)
                src_v = eng.read(sc_cell, eval_sc)
                eng.commit_scope(eval_sc, scope)
                it = _to_iter_state(src_v)
                if it is None:
                    return ("error", f"for expects a Stream or List, got {src_v.display()}", None)
                inner_state, inner_elem, inner_is_act = it
                if not state.is_action and inner_is_act:
                    return (
                        "error",
                        "pure stream {' ... } cannot iterate over side-effectful ActionStream; use {~' ... } instead",
                        None,
                    )
                stack.append(_ForFrame(node.pattern, inner_state, inner_elem, inner_is_act, node.body, fr.env))
                continue

            # Guarded `~` fallback branch containing `yield` (`(C1 ~ C2)(arg)` or `arg | (C1 ~ C2)`)
            fb = _extract_fallback_call(node)
            if fb is not None and _ast_contains_yield(node):
                branches, arg_n = fb
                arg_sc = eng.new_scope(scope, name="gen_fb_arg")
                arg_c = eng.new_cell("gen_fb_arg")
                compile_expr(arg_n, env_dict, eng, arg_sc, arg_c)
                eng.run_only(arg_sc)
                if arg_sc.failed:
                    return ("error", arg_sc.fail_reason, None)
                arg_val = eng.read(arg_c, arg_sc)
                eng.commit_scope(arg_sc, scope)

                matched = False
                for bi, br in enumerate(branches):
                    if not isinstance(br, A.AstClosure):
                        return ("error", f"unsupported non-closure branch in generator fallback: {br}", None)
                    try_sc = eng.new_scope(scope, name=f"gen_branch_{bi}")
                    br_env = dict(env_dict)
                    in_c = eng.new_cell("br_in", arg_val, try_sc)
                    br_env["$"] = in_c
                    br_env["$in"] = in_c
                    _bind_header_pattern(br.domain, in_c, br_env, eng, try_sc)
                    if try_sc.failed:
                        continue
                    _predeclare_block_idents(br.expr, br_env, eng, try_sc, shadow=True)
                    stmts = br.expr.stmts if isinstance(br.expr, A.AstSemicolon) else (br.expr,)
                    # Split into guard prefix (before first yield-containing stmt) and yield tail
                    first_yield_idx = len(stmts)
                    for si, st in enumerate(stmts):
                        if _ast_contains_yield(st):
                            first_yield_idx = si
                            break
                    guard_stmts = stmts[:first_yield_idx]
                    tail_stmts = stmts[first_yield_idx:]
                    guard_ok = True
                    for gs in guard_stmts:
                        sink_c = eng.new_cell("gen_guard_sink")
                        compile_expr(gs, br_env, eng, try_sc, sink_c)
                        eng.run_only(try_sc)
                        if try_sc.failed:
                            guard_ok = False
                            break
                    if not guard_ok:
                        continue
                    # This branch's guards succeeded! Commit & push tail onto continuation stack!
                    eng.commit_scope(try_sc, scope)
                    tail_env = tuple(br_env.items())
                    for ts in reversed(tail_stmts):
                        stack.append(_StmtFrame(ts, tail_env))
                    matched = True
                    break
                if not matched:
                    return ("error", "all fallback branches failed inside stream generator", None)
                continue

            # Regular non-yield statement (e.g. `` `x = expr ``, `counter +:= 1`, `unit`)
            step_sc = eng.new_scope(scope, name="gen_stmt")
            sink_c = eng.new_cell("gen_sink")
            compile_expr(node, env_dict, eng, step_sc, sink_c)
            eng.run_only(step_sc)
            if step_sc.failed:
                return ("error", step_sc.fail_reason, None)
            eng.commit_scope(step_sc, scope)
            continue

    return ("done", None, None)


def _compile_stream_gen(
    node: A.AstStreamGen,
    env: Dict[str, Cell],
    eng: Engine,
    scope: Scope,
    out_cell: Cell,
    name_hint: str = "",
) -> None:
    """Compile `{' X : body }` (pure) or `{~' X : body }` (side-effectful action stream)."""
    elem_t: T.WType = T.ANY
    if node.elem_type is not None:
        elem_t = _extract_header_type(node.elem_type, env, eng, scope)
        if scope.is_failed():
            return

    # 1. Static purity check for pure `{' ... }` streams
    if not node.is_action:
        impure_err = _check_stream_purity(node.expr, env, eng, scope)
        if impure_err is not None:
            eng.fail_scope(scope, impure_err)
            return

    # 2. Static non-failing totality check for ALL stream generators (`{'` and `{~'`)
    tot_err = _check_stream_body_total(node.expr, env, eng, scope)
    if tot_err is not None:
        eng.fail_scope(scope, tot_err)
        return

    gen_state = _GenState(
        frames=(_StmtFrame(node.expr, tuple(env.items())),),
        elem_type=elem_t,
        is_action=node.is_action,
    )
    stream_val = T.StreamValueType(
        elem=elem_t,
        is_action=node.is_action,
        stream_id=eng.next_stream_id(),
        state=gen_state,
        label=name_hint,
    )
    eng.narrow(out_cell, stream_val, scope, "stream-gen")


def _compile_for_loop(
    node: A.AstForLoop,
    env: Dict[str, Cell],
    eng: Engine,
    scope: Scope,
    out_cell: Cell,
) -> None:
    """Compile `for `x in s do body od`, consuming any `Stream`, `ActionStream`, or `List`."""
    src_cell = eng.new_cell("for_stream")
    compile_expr(node.stream_expr, env, eng, scope, src_cell)

    class _ForLoopProp(Propagator):
        def step(self, e: Engine) -> None:
            st_val = e.read(src_cell, self.scope)
            if st_val is T.ANY:
                return
            it = _to_iter_state(st_val)
            if it is None:
                if isinstance(st_val, (T.StreamType, T.ListType)):
                    return  # Wait for concrete stream/list value
                e.fail_scope(self.scope, f"'for' expects a Stream, ActionStream, or List, got {st_val.display()}")
                self.done = True
                return
            iter_state, _iter_elem, _iter_is_act = it
            results: List[T.WType] = []
            max_iters = 10000
            while True:
                status, item, next_state = step_stream(e, self.scope, iter_state)
                if status == "error":
                    e.fail_scope(self.scope, f"stream error in 'for': {item}")
                    self.done = True
                    return
                if status == "done":
                    break
                if len(results) >= max_iters:
                    e.fail_scope(
                        self.scope,
                        f"'for' loop exceeded {max_iters} iterations (use takeStream(n, s) for infinite streams)",
                    )
                    self.done = True
                    return
                iter_sc = e.new_scope(self.scope, name=f"for_iter_{len(results)}")
                iter_env = dict(env)
                item_c = e.new_cell("for_item", item, iter_sc)
                _bind_header_pattern(node.pattern, item_c, iter_env, e, iter_sc)
                if iter_sc.failed:
                    e.fail_scope(self.scope, iter_sc.fail_reason)
                    self.done = True
                    return
                _predeclare_block_idents(node.body, iter_env, e, iter_sc, shadow=True)
                iter_out = e.new_cell("for_body_out")
                compile_expr(node.body, iter_env, e, iter_sc, iter_out)
                e.run_only(iter_sc)
                if iter_sc.failed:
                    e.fail_scope(self.scope, iter_sc.fail_reason)
                    self.done = True
                    return
                val_out = e.read(iter_out, iter_sc)
                e.commit_scope(iter_sc, self.scope)
                results.append(val_out)
                iter_state = next_state
            elem_out = T.join_all(results) if results else T.EMPTY
            e.narrow(out_cell, T.SingletonType(T.ListType(elem_out), tuple(results)), self.scope, "for-done")
            self.done = True

    eng.spawn(_ForLoopProp(eng.next_prop_id(), scope, "ForLoop"), [src_cell])
