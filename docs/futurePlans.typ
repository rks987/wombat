#set document(title: "Wombat4 Future Plans and Long-Term Architecture")
#set page(margin: (x: 2.2cm, y: 2.2cm), numbering: "1")
#set text(
  font: ("Libertinus Serif", "STIX Two Text", "Symbola", "Noto Sans Symbols 2", "Noto Sans Math"),
  size: 10.5pt,
)
#show raw: set text(
  font: ("DejaVu Sans Mono", "Noto Sans Mono", "Symbola", "Noto Sans Symbols 2", "Noto Sans Math"),
)
#show raw.where(block: true): it => block(
  fill: luma(246),
  stroke: 0.5pt + luma(215),
  inset: 8pt,
  radius: 4pt,
  width: 100%,
  text(size: 8.8pt, it),
)
#set heading(numbering: "1.1")

#align(center)[
  #text(size: 18pt, weight: "bold")[Wombat4 Future Plans]
  #v(0.3em)
  #text(size: 10.5pt, style: "italic", fill: luma(80))[
    Long-Term Design Goals, Verification Architecture, and Roadmap
  ]
]
#v(0.6em)

This living document records long-term architectural goals for Wombat4 — ideas to keep in mind as the compiler, proof checker, and standard library mature, and concrete milestones to work toward over time.

= Specifying Intended Behavior — and Proving "Nothing More"

A central ambition of Wombat4 is that a programmer should be able to specify the *intended behavior* of a program in clear mathematics and then *prove* that the implementation does what is specified — *and nothing more*.

This goal splits cleanly into two distinct obligations:
1. *Does what is intended* — functional correctness (pre/postconditions, algebraic laws) and liveness/termination (progress actually occurs; the program cannot satisfy its spec vacuously by looping or doing nothing).
2. *And nothing more* — the classical *Frame Problem*: no undocumented state mutations, no ambient global side effects, no unexpected external I/O, and (where security matters) no secret information leakage.

Because Wombat4 already separates pure timeless mathematics (`=>>`, `=>`, `<=>>`, `<<=>>`) from stateful/interactive actions (`~>>`, `~>`), explicit `Assignable(X)` / `Pointer(X)` references, Mitchell--Bénabou `Prop` proofs, and `TlaSpec` temporal specifications, the foundation is already well aligned. This chapter sets out the complete design we should work toward.

== Pure Computations (`A =>> B`): "Nothing More" by Construction

Inside Wombat4's timeless Topos, pure procedures (`=>`, `=>>`, `<=>>`, `<<=>>`) have *no access* to `TimeOrder`, `Assignable` mutation (`:=`), or external I/O. Purity therefore solves the "nothing more" half automatically: the *only* observable effect of a pure procedure is its return value.

- *Specification via refinement types (`//`) and `Prop`:*
  ```wombat
  `sort : (List(Real) // Pre) =>> (List(Real) // { : isSorted($) });
  `sortSpec% : ∀%{ List(Real)`xs =>> Prop :
    isSorted(sort(xs)) And% sameMultiSet(xs, sort(xs))
  };
  ```
- *Totality vs. partiality:* `=>>` guarantees termination on the domain (total correctness), whereas `=>` guarantees partial correctness (whenever execution succeeds, the postcondition holds).
- *Internal work vs. observable behavior:* Connecting directly to *Structure, Stuff, and Property* (see `docs/techSpec.typ`), a pure specification constrains only the observable input/output relation up to unique isomorphism (`∃!%`). Internal choices — temporary data structures, representation switching, memoization, or algorithm strategy — are existentially hidden and do not violate "nothing more".

== Stateful & Interactive Actions (`A ~>> B`): Solving the Frame Problem

Once an `Action` can mutate `Assignable(X)` cells or interact with the outside world, a postcondition alone (such as `acct.balance' == acct.balance + amount`) is *insufficient*: a buggy or malicious implementation could also drain a second account, corrupt unrelated memory, or transmit secrets over the network while still satisfying the postcondition.

Proving *"does X and nothing more"* for stateful and interactive programs requires three complementary layers.

=== Layer 1: Closed Behavioral Specifications (`TlaSpec` + `UNCHANGED`)

In Lamport's TLA+ (already integrated in Wombat4 via `TlaSpec` and `src/wtla.py`), a specification defines the *closed* set of all permitted state transitions:
$ "Spec" equiv "Init" and square["Next"]_"vars" and "Fairness" $

- *Safety ($square["Next"]_"vars"$) enforces "nothing more":* every permitted transition is explicitly enumerated in `Next`, and every step specifies `UNCHANGED` on all state variables it does not touch. Any undocumented write or illegal transition violates `Next`.
- *Liveness (`WF%`, `SF%`, `◇%`, `↝%`) enforces "what is intended":* fairness rules out the trivial do-nothing behavior that vacuously satisfies every safety invariant.
- *Stutter-invariance (`[Next]_vars`):* internal implementation steps that leave abstract observable variables unchanged are treated as stuttering steps, allowing concrete implementations to refine abstract specs without forbidding local computation.
- *Refinement proof:* proving an implementation meets its specification reduces to a single logical implication in `Prop`:
  ```wombat
  `implRefinesSpec% : ImplSpec Implies% AbstractSpec(absMap);
  ```
  meaning every concrete execution trace maps (via the refinement mapping `absMap`, hiding private state via `∃%`) onto a legal behavior of the abstract specification.

=== Layer 2: Object-Capabilities, Effect Footprints, and Separation Logic

Writing explicit `UNCHANGED` clauses for every unrelated variable in a large system does not scale. Modular *"nothing more"* proofs require combining *Object-Capabilities* with *Separation Logic*:

1. *No ambient global authority:* An `Action` can mutate only those `Assignable(X)` / `Pointer(X)` references or I/O handles explicitly passed to it as arguments (plus fresh heap allocations created with `new` inside its own scope). If a resource capability is not passed in, it is *statically impossible* for the action to touch it.
2. *Explicit Effect / Footprint Annotations:* Extend `~>>` signatures with a declared footprint — the exact subset of passed capabilities the action may read, write, or invoke:
   ```wombat
   # Target future syntax sketch:
   `transfer : (Assignable(Nat)`from * Assignable(Nat)`to * Nat`amt)
               ~>>[modifies(from, to), io(∅)] Unit;
   ```
   Anything outside `modifies(from, to)` is statically guaranteed unchanged without any per-variable proof boilerplate.
3. *Separating Conjunction & the Frame Rule:* Because `Assignable(X)` and `Pointer(X)` make references first-class, aliasing must be tracked. A separating conjunction `r1 ↦ v1 * r2 ↦ v2` asserts that `r1` and `r2` occupy disjoint heap regions. Once a local Hoare triple `{P} act {Q}` is proved on the small footprint `P`, the *Frame Rule* lifts it automatically to every disjoint piece of program state `F`:
   $ frac({P} space "act" space {Q}, {P * F} space "act" space {Q * F}) $
   This is the compositional heart of proving *"and nothing more"*.

=== Layer 3: Closed I/O Protocols and Non-Interference

For programs interacting with the external environment (files, sockets, sensors, clocks, hardware):

- *Closed Trace / Protocol Specifications:* Model external I/O as a `TimeOrder` event trace (algebraic effect / free monad / session type). The specification defines a closed protocol automaton of permitted external interactions; any unpermitted I/O action is ill-typed or fails verification.
- *Non-Interference (Information-Flow Confidentiality):* Requiring that a program *"does not leak secret input `H` into public output `L`"* is a *2-run hyperproperty* (not expressible on a single execution trace):
  $ forall s_1, s_2. space (s_1 =_L s_2) arrow.double ("run"(P, s_1) =_L "run"(P, s_2)) $
  In Wombat4 this can be specified directly as a universal `Prop` over pairs of runs (self-composition) and enforced statically by taint/security-lattice refinement types (`Secret(T)` vs `Public(T)`).

== The Three-Tier Verification Ladder

To keep verification practical for ordinary developers while preserving mathematical rigor for critical systems, Wombat4 should target a three-tier ladder where as much proof effort as possible is pushed downward into automatic tiers:

#table(
  columns: (auto, 1fr, 1fr, auto),
  inset: 5pt,
  [*Tier*], [*What It Guarantees*], [*Wombat4 Mechanism*], [*User Effort*],
  [*1. Static / Structural*],
  [Purity (`=>>`), capability confinement (no unpassed refs or I/O), non-aliasing, refinement bounds (`//`), dimensional/torsor safety],
  [Type & lattice narrowing, capability/footprint checker, linearity/separation checks at compile time],
  [Automatic],
  [*2. Push-Button Automated*],
  [Finite-state safety, `UNCHANGED`, liveness (`WF%`/`SF%`), finite refinement `Impl Implies% Spec`, linear/algebraic VCs],
  [Mini-TLC (`--check-tla`) + future SMT solver backend (e.g. Z3) discharging `Init ⇒ Inv` and `Inv ∧ Next ⇒ Inv'`],
  [Low (write spec + invariant)],
  [*3. Formal Proof (`Prop`)*],
  [Unbounded-state refinement mappings, termination ranking functions, representation equivalence (`∃!%`), non-interference],
  [Mitchell--Bénabou proof checker (`--strict-proofs`) with `$TBS` hole tracking and compositional proof tactics],
  [Targeted (core specs only)],
)

== Concrete Milestones to Work Toward

To realize this chapter incrementally inside Wombat4, we break the work into five progressive milestones:

1. *Milestone V1 — Static Capability & Footprint Checker:*
   Enforce no-ambient-mutable-state scoping and add optional `modifies(...)` / `reads(...)` / `io(...)` footprint annotations on `~>>` actions, automatically rejecting any write or I/O outside the declared footprint.
2. *Milestone V2 — Automatic `UNCHANGED` & Refinement Checking in `wtla.py`:*
   Extend `--check-tla` so `TlaSpec` checks explicit `UNCHANGED` frame conditions and verifies finite-state refinement mappings `ImplSpec Implies% AbstractSpec(absMap)` (including stutter-invariance and witness counterexample traces on failure).
3. *Milestone V3 — Separation / Non-Aliasing Annotations for `Assignable` & `Pointer`:*
   Introduce a `disjoint(r1, r2)` predicate and separating-conjunction frame rule so local action proofs compose cleanly across heap-allocated structures.
4. *Milestone V4 — Closed `TimeOrder` I/O Protocols (Effect Handlers / Session Types):*
   Represent external I/O capabilities as typed `TimeOrder` effect interfaces with protocol automata checked against the emitted `action_trace`, plus optional self-composition checks for non-interference.
5. *Milestone V5 — SMT Discharge Backend for Unbounded Inductive Proofs:*
   Bridge Wombat4 `Prop` verification conditions (`Init Implies% Inv`, `Inv And% Next Implies% Inv'`, ranking-function decrease) to an external SMT solver (e.g. Z3) while recording machine-checkable proof certificates back into `--strict-proofs`.

= Future Chapters _(Placeholder)_

Additional long-term architectural chapters — such as separate compilation & binary `.wi` interfaces, native/WASM code generation for verified pure and `sciw` kernels, representation-switching runtime optimization guided by `∃!%` proofs, and interactive proof-assistant LSP support — will be appended here as the project evolves.
