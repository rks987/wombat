# wtla.py -- Executable TLA+ Runtime Trace Monitor & Mini-TLC Finite-State Model Checker
#
# Implements Chunk 5c of Wombat4's TLA+ integration (docs/techSpec.typ §8.3):
#   1. Runtime Trace Monitor (`check_trace_property`):
#        Evaluates □% (Always), ◇% (Eventually), ◇□% (EventuallyAlways),
#        □◇% (AlwaysEventually), ↝% (LeadsTo), Until%, WeakUntil%, and Boolean
#        combinations over any `Engine.state_trace` produced by Chunk 5a Actions.
#   2. Mini-TLC Finite-State Model Checker (`TlaModelChecker`, `check_tla_ast`):
#        Extracts TLA+ State structures, Init, Next, vars, WF%/SF% fairness, and
#        safety/liveness obligations directly from parsed Wombat4 ASTs.
#        - BFS reachability explores the state graph with shortest parent paths
#          for minimal safety counterexample traces (`□% Inv`).
#        - Tarjan SCC + iterative WF%/SF% fairness pruning checks liveness
#          (`◇% P`, `◇□% P`, `□◇% P`, `P ↝% Q`) and constructs concrete
#          stem + cycle fair-lasso counterexamples when violated!

from __future__ import annotations

from collections import deque
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Callable, Dict, Iterable, List, Optional, Sequence, Set, Tuple

import wast as A
import wtype as T
import wengine as E


# ---------------------------------------------------------------------------
# Immutable Hashable State Representation
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class TlaState:
    """Immutable hashable state mapping variable names -> Python ground values."""
    fields: Tuple[Tuple[str, Any], ...]

    @staticmethod
    def from_dict(d: Dict[str, Any]) -> TlaState:
        return TlaState(tuple(sorted(d.items(), key=lambda kv: kv[0])))

    def as_dict(self) -> Dict[str, Any]:
        return dict(self.fields)

    def get(self, name: str) -> Any:
        for k, v in self.fields:
            if k == name:
                return v
        raise KeyError(f"State has no field '{name}' (available: {[k for k, _ in self.fields]})")

    def display(self) -> str:
        parts = []
        for k, v in self.fields:
            if isinstance(v, bool):
                vs = "true" if v else "false"
            elif isinstance(v, str):
                vs = repr(v)
            else:
                vs = str(v)
            parts.append(f"{k}={vs}")
        return "{" + ", ".join(parts) + "}"

    def __str__(self) -> str:
        return self.display()


def snapshot_to_tla_state(snap: E.StateSnapshot) -> TlaState:
    """Convert a Chunk 5a `Engine.StateSnapshot` into a `TlaState`."""
    d: Dict[str, Any] = {}
    for rid, lbl, val in snap.store:
        key = lbl or f"#{rid}"
        if isinstance(val, T.WType):
            ok, pyv = T.extract_python_value(val)
            d[key] = pyv if ok else val
        else:
            d[key] = val
    return TlaState.from_dict(d)


# ---------------------------------------------------------------------------
# Executable Temporal Formula Language (`TempExpr`)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class TempExpr:
    def display(self) -> str:
        return repr(self)


@dataclass(frozen=True)
class StatePred(TempExpr):
    fn: Callable[[TlaState], bool] = field(compare=False, hash=False)
    label: str = "P"

    def display(self) -> str:
        return self.label


@dataclass(frozen=True)
class TNot(TempExpr):
    inner: TempExpr

    def display(self) -> str:
        return f"Not%({self.inner.display()})"


@dataclass(frozen=True)
class TAnd(TempExpr):
    left: TempExpr
    right: TempExpr

    def display(self) -> str:
        return f"({self.left.display()} And% {self.right.display()})"


@dataclass(frozen=True)
class TOr(TempExpr):
    left: TempExpr
    right: TempExpr

    def display(self) -> str:
        return f"({self.left.display()} Or% {self.right.display()})"


@dataclass(frozen=True)
class TImplies(TempExpr):
    ant: TempExpr
    cons: TempExpr

    def display(self) -> str:
        return f"({self.ant.display()} Implies% {self.cons.display()})"


@dataclass(frozen=True)
class TIff(TempExpr):
    left: TempExpr
    right: TempExpr

    def display(self) -> str:
        return f"({self.left.display()} Iff% {self.right.display()})"


@dataclass(frozen=True)
class Always(TempExpr):
    inner: TempExpr

    def display(self) -> str:
        return f"□%({self.inner.display()})"


@dataclass(frozen=True)
class Eventually(TempExpr):
    inner: TempExpr

    def display(self) -> str:
        return f"◇%({self.inner.display()})"


@dataclass(frozen=True)
class EventuallyAlways(TempExpr):
    inner: TempExpr

    def display(self) -> str:
        return f"◇□%({self.inner.display()})"


@dataclass(frozen=True)
class AlwaysEventually(TempExpr):
    inner: TempExpr

    def display(self) -> str:
        return f"□◇%({self.inner.display()})"


@dataclass(frozen=True)
class LeadsTo(TempExpr):
    left: TempExpr
    right: TempExpr

    def display(self) -> str:
        return f"({self.left.display()} ↝% {self.right.display()})"


@dataclass(frozen=True)
class Until(TempExpr):
    left: TempExpr
    right: TempExpr
    weak: bool = False

    def display(self) -> str:
        op = "WeakUntil%" if self.weak else "Until%"
        return f"({self.left.display()} {op} {self.right.display()})"


# ---------------------------------------------------------------------------
# 1. Runtime Trace Monitor (for Chunk 5a Action Traces)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class TraceCheckResult:
    ok: bool
    property_name: str
    formula: str
    trace_len: int
    failing_index: Optional[int] = None
    failing_state: Optional[TlaState] = None
    message: str = ""


def eval_temporal_on_trace(expr: TempExpr, states: Sequence[TlaState], i: int = 0) -> bool:
    """Evaluate a TLA+ temporal expression at index `i` over finite trace `states`."""
    n = len(states)
    if n == 0 or i >= n:
        return isinstance(expr, (Always, AlwaysEventually))
    if isinstance(expr, StatePred):
        return bool(expr.fn(states[i]))
    if isinstance(expr, TNot):
        return not eval_temporal_on_trace(expr.inner, states, i)
    if isinstance(expr, TAnd):
        return eval_temporal_on_trace(expr.left, states, i) and eval_temporal_on_trace(expr.right, states, i)
    if isinstance(expr, TOr):
        return eval_temporal_on_trace(expr.left, states, i) or eval_temporal_on_trace(expr.right, states, i)
    if isinstance(expr, TImplies):
        return (not eval_temporal_on_trace(expr.ant, states, i)) or eval_temporal_on_trace(expr.cons, states, i)
    if isinstance(expr, TIff):
        return eval_temporal_on_trace(expr.left, states, i) == eval_temporal_on_trace(expr.right, states, i)
    if isinstance(expr, Always):
        return all(eval_temporal_on_trace(expr.inner, states, k) for k in range(i, n))
    if isinstance(expr, Eventually):
        return any(eval_temporal_on_trace(expr.inner, states, k) for k in range(i, n))
    if isinstance(expr, EventuallyAlways):
        return any(all(eval_temporal_on_trace(expr.inner, states, k) for k in range(j, n)) for j in range(i, n))
    if isinstance(expr, AlwaysEventually):
        return all(any(eval_temporal_on_trace(expr.inner, states, k) for k in range(j, n)) for j in range(i, n))
    if isinstance(expr, LeadsTo):
        return all(
            (not eval_temporal_on_trace(expr.left, states, j))
            or any(eval_temporal_on_trace(expr.right, states, k) for k in range(j, n))
            for j in range(i, n)
        )
    if isinstance(expr, Until):
        strong = any(
            eval_temporal_on_trace(expr.right, states, j)
            and all(eval_temporal_on_trace(expr.left, states, k) for k in range(i, j))
            for j in range(i, n)
        )
        if strong:
            return True
        if expr.weak:
            return all(eval_temporal_on_trace(expr.left, states, k) for k in range(i, n))
        return False
    raise ValueError(f"Unsupported temporal expression: {expr}")


def check_trace_property(
    trace: Sequence[Any],
    prop: TempExpr,
    name: str = "TraceProp",
) -> TraceCheckResult:
    """Monitor a temporal property over a recorded `Engine.state_trace` or list of `TlaState`s."""
    states: List[TlaState] = [
        s if isinstance(s, TlaState) else snapshot_to_tla_state(s) for s in trace
    ]
    ok = eval_temporal_on_trace(prop, states, 0)
    if ok:
        return TraceCheckResult(
            ok=True,
            property_name=name,
            formula=prop.display(),
            trace_len=len(states),
            message=f"OK ({len(states)} states)",
        )
    # Locate the first witness index of failure for diagnostics
    fail_idx: Optional[int] = None
    if isinstance(prop, Always):
        for k in range(len(states)):
            if not eval_temporal_on_trace(prop.inner, states, k):
                fail_idx = k
                break
    elif isinstance(prop, LeadsTo):
        for j in range(len(states)):
            if eval_temporal_on_trace(prop.left, states, j) and not any(
                eval_temporal_on_trace(prop.right, states, k) for k in range(j, len(states))
            ):
                fail_idx = j
                break
    else:
        fail_idx = 0 if states else None
    fail_state = states[fail_idx] if fail_idx is not None and fail_idx < len(states) else None
    msg = f"VIOLATED {prop.display()}"
    if fail_idx is not None and fail_state is not None:
        msg += f" at step {fail_idx}: {fail_state.display()}"
    return TraceCheckResult(
        ok=False,
        property_name=name,
        formula=prop.display(),
        trace_len=len(states),
        failing_index=fail_idx,
        failing_state=fail_state,
        message=msg,
    )


# ---------------------------------------------------------------------------
# 2. Mini-TLC Finite-State Model Checker (BFS Safety + Tarjan Fair-Lasso Liveness)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class FairnessSpec:
    """Weak (`WF%`) or Strong (`SF%`) fairness over a sub-action `action_succs` & projection `vars_fn`."""
    kind: str  # "WF%" or "SF%"
    label: str
    vars_fn: Callable[[TlaState], Any] = field(compare=False, hash=False)
    action_succs: Callable[[TlaState], Iterable[TlaState]] = field(compare=False, hash=False)

    def non_stuttering_succs(self, s: TlaState) -> List[TlaState]:
        vs = self.vars_fn(s)
        return [sp for sp in self.action_succs(s) if self.vars_fn(sp) != vs]


@dataclass
class ModelCheckResult:
    property_name: str
    kind: str  # "safety" or "liveness"
    formula: str
    ok: bool
    states_explored: int
    edges_explored: int
    counterexample_stem: List[TlaState] = field(default_factory=list)
    counterexample_cycle: List[TlaState] = field(default_factory=list)
    message: str = ""


def _tarjan_sccs(nodes: Set[TlaState], adj: Dict[TlaState, Set[TlaState]]) -> List[Set[TlaState]]:
    """Iterative Tarjan's strongly connected components algorithm on induced subgraph `nodes`."""
    index_counter = 0
    indices: Dict[TlaState, int] = {}
    lowlink: Dict[TlaState, int] = {}
    on_stack: Set[TlaState] = set()
    stack: List[TlaState] = []
    sccs: List[Set[TlaState]] = []

    for start in nodes:
        if start in indices:
            continue
        # Explicit call stack: (node, iterator_over_neighbors)
        call_stack: List[Tuple[TlaState, List[TlaState], int]] = []
        indices[start] = lowlink[start] = index_counter
        index_counter += 1
        stack.append(start)
        on_stack.add(start)
        nbrs = [v for v in adj.get(start, ()) if v in nodes]
        call_stack.append((start, nbrs, 0))

        while call_stack:
            u, u_nbrs, pos = call_stack[-1]
            if pos < len(u_nbrs):
                call_stack[-1] = (u, u_nbrs, pos + 1)
                w = u_nbrs[pos]
                if w not in indices:
                    indices[w] = lowlink[w] = index_counter
                    index_counter += 1
                    stack.append(w)
                    on_stack.add(w)
                    w_nbrs = [v for v in adj.get(w, ()) if v in nodes]
                    call_stack.append((w, w_nbrs, 0))
                elif w in on_stack:
                    if indices[w] < lowlink[u]:
                        lowlink[u] = indices[w]
            else:
                call_stack.pop()
                if lowlink[u] == indices[u]:
                    comp: Set[TlaState] = set()
                    while True:
                        w = stack.pop()
                        on_stack.remove(w)
                        comp.add(w)
                        if w == u:
                            break
                    sccs.append(comp)
                if call_stack:
                    parent_u = call_stack[-1][0]
                    if lowlink[u] < lowlink[parent_u]:
                        lowlink[parent_u] = lowlink[u]
    return sccs


class TlaModelChecker:
    """Explicit-state TLC-style model checker over finite Wombat4 TLA+ specs."""

    def __init__(
        self,
        init_states: Sequence[TlaState],
        next_fn: Callable[[TlaState], Iterable[TlaState]],
        vars_fn: Optional[Callable[[TlaState], Any]] = None,
        fairness: Sequence[FairnessSpec] = (),
        max_states: int = 20000,
    ) -> None:
        self.init_states: List[TlaState] = list(dict.fromkeys(init_states))
        self.next_fn = next_fn
        self.vars_fn = vars_fn or (lambda s: s)
        self.fairness: List[FairnessSpec] = list(fairness)
        self.max_states = max_states

        self.reachable: Set[TlaState] = set()
        self.adj: Dict[TlaState, Set[TlaState]] = {}
        self.parent: Dict[TlaState, Optional[TlaState]] = {}
        self.edge_count: int = 0
        self._explored: bool = False
        # Precomputed fairness lookup per reachable state
        self._fair_nonstut: List[Dict[TlaState, Set[TlaState]]] = []

    def explore(self) -> None:
        """BFS explore all reachable states, adding stuttering self-loops for `[Next]_v`."""
        if self._explored:
            return
        q: deque[TlaState] = deque()
        for s0 in self.init_states:
            if s0 not in self.reachable:
                self.reachable.add(s0)
                self.parent[s0] = None
                q.append(s0)

        while q:
            if len(self.reachable) > self.max_states:
                raise RuntimeError(f"TLA+ model checker exceeded max_states={self.max_states}")
            s = q.popleft()
            succs: Set[TlaState] = {s}  # Stuttering self-loop `[Next]_v`
            for sp in self.next_fn(s):
                succs.add(sp)
                if sp not in self.reachable:
                    self.reachable.add(sp)
                    self.parent[sp] = s
                    q.append(sp)
            self.adj[s] = succs
            self.edge_count += len(succs)

        # Precompute non-stuttering successor sets for each fairness constraint
        self._fair_nonstut = []
        for fspec in self.fairness:
            table: Dict[TlaState, Set[TlaState]] = {}
            for s in self.reachable:
                table[s] = {sp for sp in fspec.non_stuttering_succs(s) if sp in self.reachable}
            self._fair_nonstut.append(table)

        self._explored = True

    def _shortest_path_from_init(self, target: TlaState) -> List[TlaState]:
        path: List[TlaState] = []
        cur: Optional[TlaState] = target
        while cur is not None:
            path.append(cur)
            cur = self.parent.get(cur)
        path.reverse()
        return path

    def _shortest_path_in(
        self,
        starts: Iterable[TlaState],
        targets: Set[TlaState],
        allowed: Set[TlaState],
    ) -> Optional[List[TlaState]]:
        q: deque[TlaState] = deque()
        prev: Dict[TlaState, Optional[TlaState]] = {}
        for s in starts:
            if s in allowed:
                if s in targets:
                    return [s]
                prev[s] = None
                q.append(s)
        while q:
            u = q.popleft()
            for v in self.adj.get(u, ()):
                if v in allowed and v not in prev:
                    prev[v] = u
                    if v in targets:
                        path: List[TlaState] = [v]
                        cur: Optional[TlaState] = u
                        while cur is not None:
                            path.append(cur)
                            cur = prev[cur]
                        path.reverse()
                        return path
                    q.append(v)
        return None

    def _is_nontrivial_scc(self, comp: Set[TlaState]) -> bool:
        if len(comp) > 1:
            return True
        only = next(iter(comp))
        return only in self.adj.get(only, ())

    def _find_fair_scc(
        self,
        allowed: Set[TlaState],
        must_hit: Optional[Set[TlaState]] = None,
    ) -> Optional[Set[TlaState]]:
        """Find a nontrivial fair SCC inside `allowed` (intersecting `must_hit` if given).

        Implements exact iterative WF%/SF% pruning:
          - WF%(v, A): satisfied iff some state in C disables ⟨A⟩_v OR some edge in C takes ⟨A⟩_v.
          - SF%(v, A): satisfied iff NO state in C enables ⟨A⟩_v OR some edge in C takes ⟨A⟩_v;
            if violated, remove all states enabling ⟨A⟩_v from C and re-decompose sub-SCCs!
        """
        work: deque[Set[TlaState]] = deque([set(allowed)])
        while work:
            sub = work.popleft()
            if not sub:
                continue
            for comp in _tarjan_sccs(sub, self.adj):
                if not self._is_nontrivial_scc(comp):
                    continue
                if must_hit is not None and comp.isdisjoint(must_hit):
                    continue
                pruned = False
                rejected = False
                for f_idx, fspec in enumerate(self.fairness):
                    ftab = self._fair_nonstut[f_idx]
                    # Is a non-stuttering A-edge taken inside `comp`?
                    taken = any(
                        any(v in comp for v in ftab.get(u, ()))
                        for u in comp
                    )
                    if taken:
                        continue
                    enabled_states = {u for u in comp if ftab.get(u)}
                    if fspec.kind == "WF%":
                        # Violated iff enabled at EVERY state in `comp`
                        if len(enabled_states) == len(comp):
                            rejected = True
                            break
                    else:  # "SF%"
                        # Violated iff enabled at ANY state in `comp` -> prune enabled states & re-check sub-SCCs!
                        if enabled_states:
                            remaining = comp - enabled_states
                            if remaining:
                                work.append(remaining)
                            pruned = True
                            break
                if not rejected and not pruned:
                    return comp
        return None

    def _build_cycle_in_scc(self, comp: Set[TlaState], start: TlaState) -> List[TlaState]:
        """Construct a concrete witness cycle inside fair SCC `comp` starting & returning to `start`."""
        if len(comp) == 1:
            return [start]
        # Collect required waypoints: at least one taken edge for each fairness spec that needs it
        waypoints: List[Tuple[TlaState, TlaState]] = []
        for f_idx, fspec in enumerate(self.fairness):
            ftab = self._fair_nonstut[f_idx]
            enabled_states = {u for u in comp if ftab.get(u)}
            needs_edge = (
                (fspec.kind == "WF%" and len(enabled_states) == len(comp))
                or (fspec.kind == "SF%" and len(enabled_states) > 0)
            )
            if needs_edge:
                for u in comp:
                    hits = [v for v in ftab.get(u, ()) if v in comp]
                    if hits:
                        waypoints.append((u, hits[0]))
                        break
        # Walk from start -> each waypoint edge -> back to start
        cycle: List[TlaState] = [start]
        cur = start
        for u, v in waypoints:
            seg = self._shortest_path_in([cur], {u}, comp)
            if seg:
                cycle.extend(seg[1:])
            cycle.append(v)
            cur = v
        # If cycle is still length 1 (no waypoints needed), take one non-self step inside `comp`
        if len(cycle) == 1:
            for nxt in self.adj.get(cur, ()):
                if nxt in comp and nxt != cur:
                    cycle.append(nxt)
                    cur = nxt
                    break
        back = self._shortest_path_in([cur], {start}, comp)
        if back and len(back) > 1:
            cycle.extend(back[1:-1])
        return cycle

    # --- Public Property Checkers ---

    def check_safety(self, inv_fn: Callable[[TlaState], bool], name: str = "Safety", label: str = "Inv") -> ModelCheckResult:
        """Check `□% Inv`: every reachable state must satisfy `inv_fn`."""
        self.explore()
        # BFS order guarantees shortest counterexample trace!
        q: deque[TlaState] = deque(self.init_states)
        seen: Set[TlaState] = set(self.init_states)
        while q:
            s = q.popleft()
            if not inv_fn(s):
                trace = self._shortest_path_from_init(s)
                return ModelCheckResult(
                    property_name=name,
                    kind="safety",
                    formula=f"□%({label})",
                    ok=False,
                    states_explored=len(self.reachable),
                    edges_explored=self.edge_count,
                    counterexample_stem=trace,
                    message=f"Safety violated at {s.display()} (minimal trace length {len(trace)})",
                )
            for nxt in self.adj.get(s, ()):
                if nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)
        return ModelCheckResult(
            property_name=name,
            kind="safety",
            formula=f"□%({label})",
            ok=True,
            states_explored=len(self.reachable),
            edges_explored=self.edge_count,
            message=f"OK ({len(self.reachable)} reachable states, {self.edge_count} transitions)",
        )

    def check_eventually(self, pred_fn: Callable[[TlaState], bool], name: str = "Eventually", label: str = "P") -> ModelCheckResult:
        """Check `◇% P`: no fair lasso from Init stays forever inside `¬P`."""
        self.explore()
        not_p = {s for s in self.reachable if not pred_fn(s)}
        # Restrict to states reachable from Init staying inside `not_p`
        q: deque[TlaState] = deque(s for s in self.init_states if s in not_p)
        reach_not_p: Set[TlaState] = set(q)
        while q:
            u = q.popleft()
            for v in self.adj.get(u, ()):
                if v in not_p and v not in reach_not_p:
                    reach_not_p.add(v)
                    q.append(v)
        bad_scc = self._find_fair_scc(reach_not_p)
        if bad_scc is not None:
            stem = self._shortest_path_in(self.init_states, bad_scc, reach_not_p) or [next(iter(bad_scc))]
            cycle = self._build_cycle_in_scc(bad_scc, stem[-1])
            return ModelCheckResult(
                property_name=name,
                kind="liveness",
                formula=f"◇%({label})",
                ok=False,
                states_explored=len(self.reachable),
                edges_explored=self.edge_count,
                counterexample_stem=stem,
                counterexample_cycle=cycle,
                message=f"Liveness ◇%({label}) violated by fair lasso (stem={len(stem)}, cycle={len(cycle)})",
            )
        return ModelCheckResult(
            property_name=name,
            kind="liveness",
            formula=f"◇%({label})",
            ok=True,
            states_explored=len(self.reachable),
            edges_explored=self.edge_count,
            message=f"OK ({len(self.reachable)} reachable states)",
        )

    def check_eventually_always(self, pred_fn: Callable[[TlaState], bool], name: str = "EventuallyAlways", label: str = "P") -> ModelCheckResult:
        """Check `◇□% P`: no fair lasso visits `¬P` infinitely often."""
        self.explore()
        not_p = {s for s in self.reachable if not pred_fn(s)}
        bad_scc = self._find_fair_scc(self.reachable, must_hit=not_p)
        if bad_scc is not None:
            hit = next(iter(bad_scc & not_p))
            stem = self._shortest_path_from_init(hit)
            cycle = self._build_cycle_in_scc(bad_scc, hit)
            return ModelCheckResult(
                property_name=name,
                kind="liveness",
                formula=f"◇□%({label})",
                ok=False,
                states_explored=len(self.reachable),
                edges_explored=self.edge_count,
                counterexample_stem=stem,
                counterexample_cycle=cycle,
                message=f"Liveness ◇□%({label}) violated by fair lasso visiting ¬({label}) at {hit.display()}",
            )
        return ModelCheckResult(
            property_name=name,
            kind="liveness",
            formula=f"◇□%({label})",
            ok=True,
            states_explored=len(self.reachable),
            edges_explored=self.edge_count,
            message=f"OK ({len(self.reachable)} reachable states)",
        )

    def check_always_eventually(self, pred_fn: Callable[[TlaState], bool], name: str = "AlwaysEventually", label: str = "P") -> ModelCheckResult:
        """Check `□◇% P`: no fair lasso stays permanently inside `¬P`."""
        self.explore()
        not_p = {s for s in self.reachable if not pred_fn(s)}
        bad_scc = self._find_fair_scc(not_p)
        if bad_scc is not None:
            entry = next(iter(bad_scc))
            stem = self._shortest_path_from_init(entry)
            cycle = self._build_cycle_in_scc(bad_scc, entry)
            return ModelCheckResult(
                property_name=name,
                kind="liveness",
                formula=f"□◇%({label})",
                ok=False,
                states_explored=len(self.reachable),
                edges_explored=self.edge_count,
                counterexample_stem=stem,
                counterexample_cycle=cycle,
                message=f"Liveness □◇%({label}) violated by fair lasso trapped in ¬({label}) at {entry.display()}",
            )
        return ModelCheckResult(
            property_name=name,
            kind="liveness",
            formula=f"□◇%({label})",
            ok=True,
            states_explored=len(self.reachable),
            edges_explored=self.edge_count,
            message=f"OK ({len(self.reachable)} reachable states)",
        )

    def check_leads_to(
        self,
        p_fn: Callable[[TlaState], bool],
        q_fn: Callable[[TlaState], bool],
        name: str = "LeadsTo",
        p_label: str = "P",
        q_label: str = "Q",
    ) -> ModelCheckResult:
        """Check `P ↝% Q` (`□%(P Implies% ◇% Q)`): from every reachable `P ∧ ¬Q` state,
        no fair lasso can stay permanently inside `¬Q`."""
        self.explore()
        not_q = {s for s in self.reachable if not q_fn(s)}
        p_and_not_q = {s for s in not_q if p_fn(s)}
        if not p_and_not_q:
            return ModelCheckResult(
                property_name=name,
                kind="liveness",
                formula=f"({p_label} ↝% {q_label})",
                ok=True,
                states_explored=len(self.reachable),
                edges_explored=self.edge_count,
                message=f"OK ({len(self.reachable)} reachable states)",
            )
        # States reachable from `p_and_not_q` while staying inside `not_q`
        q: deque[TlaState] = deque(p_and_not_q)
        reach_from_p: Set[TlaState] = set(p_and_not_q)
        while q:
            u = q.popleft()
            for v in self.adj.get(u, ()):
                if v in not_q and v not in reach_from_p:
                    reach_from_p.add(v)
                    q.append(v)
        bad_scc = self._find_fair_scc(reach_from_p)
        if bad_scc is not None:
            mid_path = self._shortest_path_in(p_and_not_q, bad_scc, reach_from_p) or [next(iter(bad_scc))]
            prefix = self._shortest_path_from_init(mid_path[0])
            stem = prefix + mid_path[1:]
            cycle = self._build_cycle_in_scc(bad_scc, stem[-1])
            return ModelCheckResult(
                property_name=name,
                kind="liveness",
                formula=f"({p_label} ↝% {q_label})",
                ok=False,
                states_explored=len(self.reachable),
                edges_explored=self.edge_count,
                counterexample_stem=stem,
                counterexample_cycle=cycle,
                message=f"Liveness ({p_label} ↝% {q_label}) violated from {mid_path[0].display()} (stem={len(stem)}, cycle={len(cycle)})",
            )
        return ModelCheckResult(
            property_name=name,
            kind="liveness",
            formula=f"({p_label} ↝% {q_label})",
            ok=True,
            states_explored=len(self.reachable),
            edges_explored=self.edge_count,
            message=f"OK ({len(self.reachable)} reachable states)",
        )

    def check_temp_expr(self, expr: TempExpr, name: str = "Prop") -> ModelCheckResult:
        """Dispatch a top-level temporal property (`□%`, `◇%`, `◇□%`, `□◇%`, `↝%`, or `And%`)."""
        if isinstance(expr, Always) and isinstance(expr.inner, StatePred):
            return self.check_safety(expr.inner.fn, name=name, label=expr.inner.label)
        if isinstance(expr, Eventually) and isinstance(expr.inner, StatePred):
            return self.check_eventually(expr.inner.fn, name=name, label=expr.inner.label)
        if isinstance(expr, EventuallyAlways) and isinstance(expr.inner, StatePred):
            return self.check_eventually_always(expr.inner.fn, name=name, label=expr.inner.label)
        if isinstance(expr, AlwaysEventually) and isinstance(expr.inner, StatePred):
            return self.check_always_eventually(expr.inner.fn, name=name, label=expr.inner.label)
        if isinstance(expr, LeadsTo) and isinstance(expr.left, StatePred) and isinstance(expr.right, StatePred):
            return self.check_leads_to(
                expr.left.fn,
                expr.right.fn,
                name=name,
                p_label=expr.left.label,
                q_label=expr.right.label,
            )
        if isinstance(expr, Always) and isinstance(expr.inner, TImplies):
            if isinstance(expr.inner.ant, StatePred) and isinstance(expr.inner.cons, Eventually) and isinstance(expr.inner.cons.inner, StatePred):
                return self.check_leads_to(
                    expr.inner.ant.fn,
                    expr.inner.cons.inner.fn,
                    name=name,
                    p_label=expr.inner.ant.label,
                    q_label=expr.inner.cons.inner.label,
                )
        raise ValueError(f"Unsupported model-checking temporal goal shape: {expr.display()}")


# ---------------------------------------------------------------------------
# 3. Direct Wombat4 AST Extractor & Evaluator for TLA+ Specs
# ---------------------------------------------------------------------------

OP_SPECIFY_TYPE = '{(48)[":," repeating0 prepend]() [":"] (47)}'
OP_PRODUCT = '{(80)["*" repeating1 prepend](80)}'
OP_COMMA = '{(40)["," repeating1 prepend](40)}'
OP_AND_PROP = '{(55)["And%"](55)}'
OP_OR_PROP = '{(54)["Or%"](54)}'
OP_IMPLIES = '{(52)["Implies%"](51)}'
OP_IFF = '{(51)["Iff%"](51)}'
OP_CMP_PROP = '{(60)["<%"|"<=%"|">%"|">=%"|"=%"|"≠%" repeating1 prepend](60)}'
OP_IN_PROP = '{(60)["in%"](60)}'
OP_LIST_LIT = '{["["] () ["," repeating0 prepend] () ["]"]}'
OP_ADD = '{(75)["+"](75)}'
OP_SUB = '{(75)["-"](76)}'
OP_MUL = '{(80)["×"](80)}'
OP_DIV = '{(80)["/"](81)}'
OP_POW = '{(85)["^"](84)}'
OP_TOP = '{["⊤"]}'
OP_BOTTOM = '{["⊥"]}'
OP_ALWAYS = '{["□%"](95)}'
OP_EVENTUALLY = '{["◇%"](95)}'
OP_EVENTUALLY_ALWAYS = '{["◇□%"](95)}'
OP_ALWAYS_EVENTUALLY = '{["□◇%"](95)}'
OP_LEADS_TO = '{(51)["↝%"](50)}'
OP_STEP_STUTTER = '{["["] () ["]_"](95)}'


def _op_id(node: A.AstNode) -> Optional[str]:
    if isinstance(node, A.AstCall) and isinstance(node.funct(), A.AstIdentifier):
        return node.funct().identifier
    return None


def _flatten_tuple(node: A.AstNode) -> List[A.AstNode]:
    if _op_id(node) == OP_COMMA and isinstance(node, A.AstCall):
        p = node.param()
        return list(p.members) if isinstance(p, A.AstTuple) else [p]
    if isinstance(node, A.AstTuple):
        return list(node.members)
    return [node]


def _extract_closure_param_names(dom: Optional[A.AstNode]) -> List[str]:
    if dom is None:
        return []
    parts = _flatten_tuple(dom.param()) if (_op_id(dom) == OP_PRODUCT and isinstance(dom, A.AstCall)) else [dom]
    names: List[str] = []
    for p in parts:
        if isinstance(p, A.AstCall) and isinstance(p.param(), (A.AstNewIdentifier, A.AstNewFreeIdentifier)):
            names.append(p.param().identifier)
        elif isinstance(p, (A.AstNewIdentifier, A.AstIdentifier)):
            names.append(p.identifier)
    return names


class _WombatTlaEvaluator:
    """Evaluates pure Wombat4 expressions, state predicates, and Init/Next step constraints."""

    def __init__(self, defs: Dict[str, A.AstNode], state_fields: Dict[str, List[str]]) -> None:
        self.defs = defs
        self.state_fields = state_fields

    def eval_val(self, node: A.AstNode, env: Dict[str, Any]) -> Any:
        if isinstance(node, A.AstLiteral):
            raw = node.const
            if raw.startswith('"') and raw.endswith('"'):
                return raw[1:-1]
            if raw.startswith("."):
                return raw
            if "." in raw:
                return Fraction(raw)
            return int(raw)
        if isinstance(node, A.AstIdentifier):
            if node.identifier in env:
                return env[node.identifier]
            if node.identifier in self.defs:
                return self.eval_val(self.defs[node.identifier], env)
            raise KeyError(f"Unbound identifier in TLA+ expression: {node.identifier}")
        if isinstance(node, A.AstTuple):
            return tuple(self.eval_val(m, env) for m in node.members)
        if isinstance(node, A.AstCall):
            op = _op_id(node)
            if op == OP_COMMA:
                return tuple(self.eval_val(m, env) for m in _flatten_tuple(node))
            if op == OP_LIST_LIT:
                return [self.eval_val(m, env) for m in _flatten_tuple(node.param())]
            if op in (OP_ADD, OP_SUB, OP_MUL, OP_DIV, OP_POW):
                p = node.param()
                assert isinstance(p, A.AstTuple) and len(p.members) == 2
                lv = self.eval_val(p.members[0], env)
                rv = self.eval_val(p.members[1], env)
                if op == OP_ADD:
                    return lv + rv
                if op == OP_SUB:
                    return lv - rv
                if op == OP_MUL:
                    return lv * rv
                if op == OP_DIV:
                    return Fraction(lv, rv)
                return lv ** rv
            # Dot access: `Bool.true`, `Bool.false`, `Nat.zero`, `s.n`
            if isinstance(node.param(), A.AstLiteral) and node.param().const.startswith("."):
                attr = node.param().const[1:]
                fn = node.funct()
                if isinstance(fn, A.AstIdentifier):
                    if fn.identifier == "Bool":
                        if attr == "true":
                            return True
                        if attr == "false":
                            return False
                    if fn.identifier == "Nat" and attr == "zero":
                        return 0
                obj = self.eval_val(fn, env)
                if isinstance(obj, TlaState):
                    return obj.get(attr)
                if isinstance(obj, dict):
                    return obj[attr]
                raise KeyError(f"Cannot access '.{attr}' on {obj!r}")
            # `Nat.succ(x)`
            if isinstance(node.funct(), A.AstCall) and isinstance(node.funct().funct(), A.AstIdentifier):
                if node.funct().funct().identifier == "Nat" and isinstance(node.funct().param(), A.AstLiteral) and node.funct().param().const == ".succ":
                    return self.eval_val(node.param(), env) + 1
            # Closure application
            if isinstance(node.funct(), A.AstIdentifier) and node.funct().identifier in self.defs:
                target = self.defs[node.funct().identifier]
                if isinstance(target, A.AstClosure):
                    pnames = _extract_closure_param_names(target.domain)
                    raw_args = _flatten_tuple(node.param()) if len(pnames) > 1 else [node.param()]
                    sub_env = dict(env)
                    for pn, an in zip(pnames, raw_args):
                        sub_env[pn] = self.eval_val(an, env)
                    return self.eval_val(target.expr, sub_env)
        raise ValueError(f"Unsupported value expression in TLA+ evaluator: {node}")

    def eval_prop(self, node: A.AstNode, env: Dict[str, Any]) -> bool:
        if isinstance(node, A.AstIdentifier):
            if node.identifier in ("$Top", OP_TOP, "⊤"):
                return True
            if node.identifier in ("$Bottom", OP_BOTTOM, "⊥"):
                return False
            if node.identifier in self.defs:
                return self.eval_prop(self.defs[node.identifier], env)
        if isinstance(node, A.AstCall):
            op = _op_id(node)
            if op == OP_TOP:
                return True
            if op == OP_BOTTOM:
                return False
            if op == OP_AND_PROP:
                p = node.param()
                assert isinstance(p, A.AstTuple) and len(p.members) == 2
                return self.eval_prop(p.members[0], env) and self.eval_prop(p.members[1], env)
            if op == OP_OR_PROP:
                p = node.param()
                assert isinstance(p, A.AstTuple) and len(p.members) == 2
                return self.eval_prop(p.members[0], env) or self.eval_prop(p.members[1], env)
            if op == OP_IMPLIES:
                p = node.param()
                assert isinstance(p, A.AstTuple) and len(p.members) == 2
                return (not self.eval_prop(p.members[0], env)) or self.eval_prop(p.members[1], env)
            if op == OP_IFF:
                p = node.param()
                assert isinstance(p, A.AstTuple) and len(p.members) == 2
                return self.eval_prop(p.members[0], env) == self.eval_prop(p.members[1], env)
            if op == "Not%":
                return not self.eval_prop(node.param(), env)
            if op == OP_IN_PROP:
                p = node.param()
                assert isinstance(p, A.AstTuple) and len(p.members) == 2
                val = self.eval_val(p.members[0], env)
                coll = self.eval_val(p.members[1], env)
                return val in coll
            if op == OP_CMP_PROP:
                p = node.param()
                assert isinstance(p, A.AstTuple) and len(p.members) == 2
                ops = _flatten_tuple(p.members[0])
                vals = [self.eval_val(v, env) for v in _flatten_tuple(p.members[1])]
                for i, ot in enumerate(ops):
                    osym = ot.const.strip('"') if isinstance(ot, A.AstLiteral) else str(ot).strip('"')
                    a, b = vals[i], vals[i + 1]
                    if osym == "=%":
                        if not (a == b and type(a) is type(b) if isinstance(a, bool) or isinstance(b, bool) else a == b):
                            return False
                    elif osym == "≠%":
                        if a == b and (not (isinstance(a, bool) ^ isinstance(b, bool))):
                            return False
                    elif osym == "<%":
                        if not (a < b):
                            return False
                    elif osym == "<=%":
                        if not (a <= b):
                            return False
                    elif osym == ">%":
                        if not (a > b):
                            return False
                    elif osym == ">=%":
                        if not (a >= b):
                            return False
                    else:
                        raise ValueError(f"Unknown comparison op: {osym}")
                return True
            # Named predicate call `P(s)` or `Next(s, s')`
            if isinstance(node.funct(), A.AstIdentifier) and node.funct().identifier in self.defs:
                target = self.defs[node.funct().identifier]
                if isinstance(target, A.AstClosure):
                    pnames = _extract_closure_param_names(target.domain)
                    raw_args = _flatten_tuple(node.param()) if len(pnames) > 1 else [node.param()]
                    sub_env = dict(env)
                    for pn, an in zip(pnames, raw_args):
                        sub_env[pn] = self.eval_val(an, env)
                    return self.eval_prop(target.expr, sub_env)
        val = self.eval_val(node, env)
        if isinstance(val, bool):
            return val
        raise ValueError(f"Unsupported Prop expression in TLA+ evaluator: {node}")

    # --- Constraint Solver for `Init(s)` and `Next(s, s')` ---

    def _is_target_field_access(self, node: A.AstNode, target_var: str) -> Optional[str]:
        if (
            isinstance(node, A.AstCall)
            and isinstance(node.funct(), A.AstIdentifier)
            and node.funct().identifier == target_var
            and isinstance(node.param(), A.AstLiteral)
            and node.param().const.startswith(".")
        ):
            return node.param().const[1:]
        return None

    def _split_disjuncts(self, node: A.AstNode) -> List[A.AstNode]:
        if _op_id(node) == OP_OR_PROP and isinstance(node, A.AstCall):
            p = node.param()
            assert isinstance(p, A.AstTuple) and len(p.members) == 2
            return self._split_disjuncts(p.members[0]) + self._split_disjuncts(p.members[1])
        return [node]

    def _split_conjuncts(self, node: A.AstNode) -> List[A.AstNode]:
        if _op_id(node) == OP_AND_PROP and isinstance(node, A.AstCall):
            p = node.param()
            assert isinstance(p, A.AstTuple) and len(p.members) == 2
            return self._split_conjuncts(p.members[0]) + self._split_conjuncts(p.members[1])
        return [node]

    def _solve_target_state(
        self,
        body: A.AstNode,
        target_var: str,
        base_env: Dict[str, Any],
        field_names: Sequence[str],
    ) -> List[TlaState]:
        """Solve a DNF/conjunctive state or step formula for all assignments to `target_var`'s fields."""
        # Expand top-level `Or%` branches; also handle named StepProp/StateProp calls inside `Or%`
        results: List[TlaState] = []
        seen: Set[TlaState] = set()

        def _solve_conj_list(conjuncts: List[A.AstNode], partial: Dict[str, Any]) -> None:
            # Expand any named predicate calls or nested `Or%` inside conjuncts
            if not conjuncts:
                if all(fn in partial for fn in field_names):
                    st = TlaState.from_dict({fn: partial[fn] for fn in field_names})
                    if st not in seen:
                        seen.add(st)
                        results.append(st)
                return

            # First check for nested `Or%` to branch cleanly
            for i, c in enumerate(conjuncts):
                if _op_id(c) == OP_OR_PROP:
                    rest = conjuncts[:i] + conjuncts[i + 1 :]
                    for br in self._split_disjuncts(c):
                        _solve_conj_list(self._split_conjuncts(br) + rest, dict(partial))
                    return
                # Unfold named StepProp/StateProp call `SubAct(s, s')`
                if isinstance(c, A.AstCall) and isinstance(c.funct(), A.AstIdentifier) and c.funct().identifier in self.defs:
                    callee = self.defs[c.funct().identifier]
                    if isinstance(callee, A.AstClosure):
                        pnames = _extract_closure_param_names(callee.domain)
                        raw_args = _flatten_tuple(c.param()) if len(pnames) > 1 else [c.param()]
                        if len(pnames) == len(raw_args):
                            # Check if target_var is passed directly as one of the arguments
                            target_param = None
                            sub_env = dict(base_env)
                            for pn, an in zip(pnames, raw_args):
                                if isinstance(an, A.AstIdentifier) and an.identifier == target_var:
                                    target_param = pn
                                else:
                                    sub_env[pn] = self.eval_val(an, {**base_env, target_var: partial})
                            if target_param is not None:
                                sub_states = self._solve_target_state(callee.expr, target_param, sub_env, field_names)
                                rest = conjuncts[:i] + conjuncts[i + 1 :]
                                for ss in sub_states:
                                    merged = dict(partial)
                                    ok = True
                                    for k, v in ss.fields:
                                        if k in merged and merged[k] != v:
                                            ok = False
                                            break
                                        merged[k] = v
                                    if ok:
                                        _solve_conj_list(rest, merged)
                                return

            # Iteratively evaluate pure guards and solve `target.f =% expr` / `target.f in% [...]`
            remaining = list(conjuncts)
            cur = dict(partial)
            progress = True
            while progress and remaining:
                progress = False
                next_rem: List[A.AstNode] = []
                env_now = {**base_env, target_var: cur}
                for c in remaining:
                    # Try `target.f =% expr` (or `expr =% target.f`)
                    if _op_id(c) == OP_CMP_PROP and isinstance(c, A.AstCall):
                        p = c.param()
                        assert isinstance(p, A.AstTuple) and len(p.members) == 2
                        ops = _flatten_tuple(p.members[0])
                        vals = _flatten_tuple(p.members[1])
                        if len(ops) == 1:
                            osym = ops[0].const.strip('"') if isinstance(ops[0], A.AstLiteral) else str(ops[0]).strip('"')
                            if osym == "=%":
                                fl = self._is_target_field_access(vals[0], target_var)
                                fr = self._is_target_field_access(vals[1], target_var)
                                if fl is not None and fl not in cur:
                                    try:
                                        rv = self.eval_val(vals[1], env_now)
                                        cur[fl] = rv
                                        env_now[target_var] = cur
                                        progress = True
                                        continue
                                    except KeyError:
                                        pass
                                elif fr is not None and fr not in cur:
                                    try:
                                        lv = self.eval_val(vals[0], env_now)
                                        cur[fr] = lv
                                        env_now[target_var] = cur
                                        progress = True
                                        continue
                                    except KeyError:
                                        pass
                    # Try `target.f in% [v1, v2, ...]` -> branch!
                    if _op_id(c) == OP_IN_PROP and isinstance(c, A.AstCall):
                        p = c.param()
                        assert isinstance(p, A.AstTuple) and len(p.members) == 2
                        fl = self._is_target_field_access(p.members[0], target_var)
                        if fl is not None and fl not in cur:
                            try:
                                choices = self.eval_val(p.members[1], env_now)
                                idx_c = remaining.index(c)
                                rest_after = next_rem + remaining[idx_c + 1 :]
                                for ch in choices:
                                    nxt_cur = dict(cur)
                                    nxt_cur[fl] = ch
                                    _solve_conj_list(rest_after, nxt_cur)
                                return
                            except KeyError:
                                pass
                    # Try evaluating `c` directly as a guard/check!
                    try:
                        ok = self.eval_prop(c, env_now)
                        if not ok:
                            return  # Branch pruned!
                        progress = True
                        continue
                    except KeyError:
                        next_rem.append(c)
                remaining = next_rem

            if remaining:
                # Could not resolve remaining constraints (missing field binding)
                return
            if all(fn in cur for fn in field_names):
                st = TlaState.from_dict({fn: cur[fn] for fn in field_names})
                if st not in seen:
                    seen.add(st)
                    results.append(st)

        for disj in self._split_disjuncts(body):
            _solve_conj_list(self._split_conjuncts(disj), {})
        return results

    def make_state_pred_fn(self, pred_node: A.AstNode) -> Tuple[Callable[[TlaState], bool], str]:
        if isinstance(pred_node, A.AstIdentifier) and pred_node.identifier in self.defs:
            label = pred_node.identifier
            target = self.defs[label]
            if isinstance(target, A.AstClosure):
                fn, _ = self.make_state_pred_fn(target)
                return fn, label
        if isinstance(pred_node, A.AstClosure):
            pnames = _extract_closure_param_names(pred_node.domain)
            sname = pnames[0] if pnames else "$in"
            body = pred_node.expr

            def _fn(state: TlaState) -> bool:
                return self.eval_prop(body, {sname: state})

            return _fn, str(body)
        raise ValueError(f"Expected StateProp closure or identifier, got: {pred_node}")

    def make_vars_fn(self, vars_node: A.AstNode) -> Callable[[TlaState], Any]:
        if isinstance(vars_node, A.AstIdentifier) and vars_node.identifier in self.defs:
            vars_node = self.defs[vars_node.identifier]
        if isinstance(vars_node, A.AstClosure):
            pnames = _extract_closure_param_names(vars_node.domain)
            sname = pnames[0] if pnames else "$in"
            body = vars_node.expr
            return lambda state: self.eval_val(body, {sname: state})
        return lambda state: state

    def make_step_succs_fn(self, step_node: A.AstNode, field_names: Sequence[str]) -> Tuple[Callable[[TlaState], List[TlaState]], str]:
        label = step_node.identifier if isinstance(step_node, A.AstIdentifier) else "Next"
        if isinstance(step_node, A.AstIdentifier) and step_node.identifier in self.defs:
            step_node = self.defs[step_node.identifier]
        if isinstance(step_node, A.AstClosure):
            pnames = _extract_closure_param_names(step_node.domain)
            if len(pnames) != 2:
                raise ValueError(f"StepProp closure must take 2 state parameters (s, s'), got {pnames}")
            s_pre, s_post = pnames[0], pnames[1]
            body = step_node.expr

            def _succs(state: TlaState) -> List[TlaState]:
                return self._solve_target_state(body, s_post, {s_pre: state}, field_names)

            return _succs, label
        raise ValueError(f"Expected StepProp closure or identifier, got: {step_node}")


@dataclass
class ExtractedTlaSpec:
    name: str
    state_type_name: str
    field_names: List[str]
    init_node: A.AstNode
    next_node: A.AstNode
    vars_node: A.AstNode
    fairness_nodes: List[Tuple[str, A.AstNode, A.AstNode]]  # (kind, vars_node, action_node)


@dataclass
class TlaFileReport:
    results: List[ModelCheckResult] = field(default_factory=list)
    errors: List[str] = field(default_factory=list)

    @property
    def ok(self) -> bool:
        return len(self.errors) == 0 and all(r.ok for r in self.results)


def _extract_struct_field_names(node: A.AstStructureType) -> List[str]:
    fields: List[str] = []
    stmts = node.body.stmts if isinstance(node.body, A.AstSemicolon) else (node.body,)
    for st in stmts:
        if _op_id(st) == OP_SPECIFY_TYPE and isinstance(st, A.AstCall):
            p = st.param()
            assert isinstance(p, A.AstTuple) and len(p.members) == 2
            lhs_ids = p.members[0]
            ids = lhs_ids.members if isinstance(lhs_ids, A.AstTuple) else (lhs_ids,)
            for idn in ids:
                if isinstance(idn, (A.AstNewIdentifier, A.AstIdentifier)):
                    fields.append(idn.identifier)
    return fields


def _parse_spec_conjuncts(
    node: A.AstNode,
) -> Tuple[Optional[A.AstNode], Optional[A.AstNode], Optional[A.AstNode], List[Tuple[str, A.AstNode, A.AstNode]]]:
    """Decompose `Init And% □%[Next]_vars And% WF%(vars, Act1) And% ...`."""
    conjs: List[A.AstNode] = []

    def _collect(n: A.AstNode) -> None:
        if _op_id(n) == OP_AND_PROP and isinstance(n, A.AstCall):
            p = n.param()
            assert isinstance(p, A.AstTuple) and len(p.members) == 2
            _collect(p.members[0])
            _collect(p.members[1])
        else:
            conjs.append(n)

    _collect(node)
    init_n: Optional[A.AstNode] = None
    next_n: Optional[A.AstNode] = None
    vars_n: Optional[A.AstNode] = None
    fairs: List[Tuple[str, A.AstNode, A.AstNode]] = []
    for c in conjs:
        op = _op_id(c)
        if op in (OP_ALWAYS, "Always%") and isinstance(c, A.AstCall):
            inner = c.param()
            if _op_id(inner) in (OP_STEP_STUTTER, "StepStutter") and isinstance(inner, A.AstCall):
                args = _flatten_tuple(inner.param())
                if len(args) == 2:
                    next_n, vars_n = args[0], args[1]
                    continue
        if op in ("WF%", "SF%") and isinstance(c, A.AstCall):
            args = _flatten_tuple(c.param())
            if len(args) == 2:
                fairs.append((op, args[0], args[1]))
                continue
        if init_n is None:
            init_n = c
    return init_n, next_n, vars_n, fairs


def _ast_to_temp_expr(node: A.AstNode, ev: _WombatTlaEvaluator) -> TempExpr:
    op = _op_id(node)
    if op in (OP_ALWAYS, "Always%") and isinstance(node, A.AstCall):
        return Always(_ast_to_temp_expr(node.param(), ev))
    if op in (OP_EVENTUALLY, "Eventually%") and isinstance(node, A.AstCall):
        return Eventually(_ast_to_temp_expr(node.param(), ev))
    if op in (OP_EVENTUALLY_ALWAYS, "EventuallyAlways%") and isinstance(node, A.AstCall):
        return EventuallyAlways(_ast_to_temp_expr(node.param(), ev))
    if op in (OP_ALWAYS_EVENTUALLY, "AlwaysEventually%") and isinstance(node, A.AstCall):
        return AlwaysEventually(_ast_to_temp_expr(node.param(), ev))
    if op in (OP_LEADS_TO, "LeadsTo%") and isinstance(node, A.AstCall):
        args = _flatten_tuple(node.param())
        if len(args) == 2:
            return LeadsTo(_ast_to_temp_expr(args[0], ev), _ast_to_temp_expr(args[1], ev))
    if op == OP_IMPLIES and isinstance(node, A.AstCall):
        p = node.param()
        assert isinstance(p, A.AstTuple) and len(p.members) == 2
        return TImplies(_ast_to_temp_expr(p.members[0], ev), _ast_to_temp_expr(p.members[1], ev))
    if op == OP_AND_PROP and isinstance(node, A.AstCall):
        p = node.param()
        assert isinstance(p, A.AstTuple) and len(p.members) == 2
        return TAnd(_ast_to_temp_expr(p.members[0], ev), _ast_to_temp_expr(p.members[1], ev))
    if op == OP_OR_PROP and isinstance(node, A.AstCall):
        p = node.param()
        assert isinstance(p, A.AstTuple) and len(p.members) == 2
        return TOr(_ast_to_temp_expr(p.members[0], ev), _ast_to_temp_expr(p.members[1], ev))
    if op == "Not%" and isinstance(node, A.AstCall):
        return TNot(_ast_to_temp_expr(node.param(), ev))
    fn, label = ev.make_state_pred_fn(node)
    return StatePred(fn, label)


def check_tla_ast(root: A.AstClosure, max_states: int = 20000) -> TlaFileReport:
    """Discover and model-check every `Spec Implies% TemporalGoal` property in a Wombat4 AST!"""
    report = TlaFileReport()
    defs: Dict[str, A.AstNode] = {}
    state_fields: Dict[str, List[str]] = {}
    specs: Dict[str, ExtractedTlaSpec] = {}
    obligations: List[Tuple[str, str, A.AstNode]] = []  # (prop_name, spec_name, goal_ast)

    stmts = root.expr.stmts if isinstance(root.expr, A.AstSemicolon) else (root.expr,)
    for st in stmts:
        if not isinstance(st, A.AstEqual):
            continue
        # Annotated binding `` `name : Type = rhs ``
        if _op_id(st.lhs) == OP_SPECIFY_TYPE and isinstance(st.lhs, A.AstCall):
            p = st.lhs.param()
            assert isinstance(p, A.AstTuple) and len(p.members) == 2
            lhs_ids, type_node = p.members
            ids = lhs_ids.members if isinstance(lhs_ids, A.AstTuple) else (lhs_ids,)
            if len(ids) == 1 and isinstance(ids[0], A.AstNewIdentifier):
                name = ids[0].identifier
                defs[name] = st.rhs
                if _op_id(type_node) == "TempProp" and isinstance(type_node, A.AstCall):
                    st_arg = type_node.param()
                    st_name = st_arg.identifier if isinstance(st_arg, A.AstIdentifier) else ""
                    if st_name in state_fields:
                        init_n, next_n, vars_n, fairs = _parse_spec_conjuncts(st.rhs)
                        if init_n is not None and next_n is not None and vars_n is not None:
                            specs[name] = ExtractedTlaSpec(
                                name=name,
                                state_type_name=st_name,
                                field_names=state_fields[st_name],
                                init_node=init_n,
                                next_node=next_n,
                                vars_node=vars_n,
                                fairness_nodes=fairs,
                            )
            continue

        # Unannotated binding `` `name = rhs ``
        if isinstance(st.lhs, A.AstNewIdentifier):
            name = st.lhs.identifier
            defs[name] = st.rhs
            if isinstance(st.rhs, A.AstStructureType):
                fnames = _extract_struct_field_names(st.rhs)
                if fnames:
                    state_fields[name] = fnames
            elif _op_id(st.rhs) == OP_IMPLIES and isinstance(st.rhs, A.AstCall):
                p = st.rhs.param()
                assert isinstance(p, A.AstTuple) and len(p.members) == 2
                if isinstance(p.members[0], A.AstIdentifier) and p.members[0].identifier in specs:
                    obligations.append((name, p.members[0].identifier, p.members[1]))

    ev = _WombatTlaEvaluator(defs, state_fields)
    checkers: Dict[str, TlaModelChecker] = {}

    for prop_name, spec_name, goal_ast in obligations:
        spec = specs[spec_name]
        try:
            if spec_name not in checkers:
                # Solve initial states
                init_target = defs.get(spec.init_node.identifier, spec.init_node) if isinstance(spec.init_node, A.AstIdentifier) else spec.init_node
                if not isinstance(init_target, A.AstClosure):
                    raise ValueError(f"Spec '{spec_name}' Init must be a StateProp closure")
                init_pnames = _extract_closure_param_names(init_target.domain)
                init_var = init_pnames[0] if init_pnames else "$in"
                init_states = ev._solve_target_state(init_target.expr, init_var, {}, spec.field_names)
                if not init_states:
                    raise ValueError(f"Spec '{spec_name}' Init produced 0 initial states")

                next_fn, _ = ev.make_step_succs_fn(spec.next_node, spec.field_names)
                vars_fn = ev.make_vars_fn(spec.vars_node)
                fairness_specs: List[FairnessSpec] = []
                for fkind, fv_node, fa_node in spec.fairness_nodes:
                    f_succs, f_label = ev.make_step_succs_fn(fa_node, spec.field_names)
                    fairness_specs.append(FairnessSpec(fkind, f_label, ev.make_vars_fn(fv_node), f_succs))

                mc = TlaModelChecker(
                    init_states=init_states,
                    next_fn=next_fn,
                    vars_fn=vars_fn,
                    fairness=fairness_specs,
                    max_states=max_states,
                )
                mc.explore()
                checkers[spec_name] = mc

            mc = checkers[spec_name]
            texpr = _ast_to_temp_expr(goal_ast, ev)
            res = mc.check_temp_expr(texpr, name=prop_name)
            report.results.append(res)
        except Exception as exc:
            report.errors.append(f"{prop_name} ({spec_name}): {exc}")

    return report
