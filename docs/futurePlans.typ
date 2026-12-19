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

= Native & LLVM Compilation: Turning Rich Information into Machine Speed

Wombat4's current Python engine (`src/wengine.py`) executes programs as a general outer-inward propagator / actor network with copy-on-write child scopes. That architecture is ideal for prototyping, bidirectional narrowing, and proof exploration, but it is orders of magnitude slower than native machine code.

Paradoxically, Wombat4 gives an optimizing native compiler (targeting LLVM IR, Cranelift, or direct x86\_64/AArch64/GPU assembly) *far more* static semantic information — and *far more* implementation freedom — than C, C++, or even Rust. When that information is exploited properly, Wombat4 programs can match or exceed hand-tuned native code without sacrificing mathematical honesty.

== Why Wombat4 Gives LLVM Unusually Strong Optimization Leverage

1. *Guaranteed Purity (`=>>`, `<=>>`, `<<=>>`):*
   Pure Wombat procedures cannot alias mutable memory, read global state, or trigger external I/O. To LLVM, this unlocks unrestricted common-subexpression elimination, loop-invariant code motion, fusion (deforestation), auto-vectorization (SIMD), safe memoization, and automatic multi-core or GPU parallelization without pointer-aliasing hazards (`noalias` everywhere by construction).
2. *Representation Freedom via Rigidity (`∃!%`):*
   Because every rigid `NewType` specification characterizes its type up to *unique* isomorphism (`Unique%(StructureIso(s1, s2))`), the compiler is mathematically permitted to select *different* concrete layouts at different call sites — and to migrate between them with zero semantic drift:
   - `Nat` lowers to unboxed machine `i64` (`Nat64`) in bounded loops, automatically widening to big-integer limbs only when range narrowing cannot prove a 64-bit bound.
   - `List(T)` specializes to a contiguous unboxed array (SIMD-friendly), an intrusive linked list, or a balanced rope depending on the profiled/inferred frequency of indexing vs. concatenation.
   - Small `Structure`s (`Complex`, `Point`, `Interval`) scalarize completely into CPU/SIMD registers (SROA).
3. *Zero-Cost Erasure of Physics, Units, and Refinements:*
   - Dimensional SI units (`Quantity`), affine torsor wrappers (`Point` vs. `Disp`, `TempC`, `Epoch`), and tensor index variances (`up`/`down`) are verified statically and erased completely before code generation — zero runtime tag overhead.
   - Subset refinements (`Fin(n)`, `Nat // { : $ > 0 }`) discharge array bounds checks and division-by-zero checks at compile time; unreachable `Empty` branches are deleted outright.
   - Sparse Geometric Algebra (`Cl(p, q, r)`) products and rotors unroll into straight-line register arithmetic (matching dedicated GA code generators such as GAALOP), while `Float64` repeating chains (`+'`/`×'`) lower directly to FMA/SIMD or Shewchuk compensated loops only where requested.
4. *Explicit Memory Ownership & Four-Tier Lifetimes (`static`, `local`, `withRegion`, `new`/`delete`):*
   Pure immutable values fit cleanly with *Perceus-style reuse/reference counting* (as in Lean 4 and Koka), enabling in-place destructive updates of uniquely owned pure values without a stop-the-world garbage collector. For explicit mutable references, Wombat4's four-tier lifetime system (already enforced in `src/wengine.py`) maps directly onto zero-cost native memory layout without a borrow checker: `static` lowers to `.data`/`.bss` globals, non-escaping `local` lowers directly to CPU stack slots (`alloca` / registers), `withRegion` lowers to fast bump-allocated arenas freed in $O(1)$ at block exit, and manual heap `new`/`delete` lowers to Vale-style generational references (a single integer generation comparison per dereference, hoisted out of loops by LLVM).

== The Key Compiler Challenge: Compiling Away the Propagator Runtime

The main obstacle to native speed is eliminating dynamic propagator cells and forked child scopes whenever execution is statically deterministic. Here Wombat4 directly follows *Mercury*'s proven compiler architecture:

#table(
  columns: (auto, 1fr, 1fr),
  inset: 5pt,
  [*Analysis Pass*], [*What It Infers*], [*LLVM / Native Lowering*],
  [*1. Mode Analysis*],
  [Dataflow direction (`in` vs. `out`) at every call site, including backwards calls `f⁻¹` / `<=>>`],
  [Generates specialized directional LLVM functions (`f_fwd`, `f_bwd`) passing unboxed values in registers instead of dynamic cells],
  [*2. Determinism Analysis*],
  [Classifies each expression as `det` (exact 1 result), `semidet` (0 or 1, may fail), or `nondet` / `concurrent`],
  [`det` compiles to direct calls; `semidet` lowers to a register value + 1-bit fail flag (`cmp`/`jcc`), eliminating child-scope heap allocation!],
  [*3. Switch & Guard Indexing*],
  [Detects disjoint guards across `+` / `~` branches (e.g. `$ = 0` vs. `$ = n + 1`)],
  [Lowers parallel combine (`+`) and fallback (`~`) into O(1) jump tables or conditional branches — zero speculative threading],
  [*4. Partial Evaluation & Monomorphization*],
  [Specializes polymorphic `Structure`s, `Monoid`s, `Cl(p,q,r)` blades, and `Torsor`s at known types],
  [Eliminates indirect dictionary lookups and virtual dispatch in hot loops],
  [*5. Actor Fallback*],
  [Identifies genuinely concurrent or runtime-unconstrained dataflow graphs],
  [Emits lightweight work-stealing coroutines / actors *only* where static mode analysis leaves true runtime concurrency],
)

== Target Native Compilation Pipeline (Milestones C1--C4)

1. *Milestone C1 — Typed Core IR & Partial Evaluator:*
   Lower the post-narrowing AST into an explicit SSA-style Core IR with resolved `isa` coercions, erased `Prop` proofs (ghost-erased after `--strict-proofs`), erased units/torsor tags, and specialized `NewType` implementations.
2. *Milestone C2 — Mercury-Style Mode & Determinism Checker:*
   Infer `det`/`semidet`/`nondet` determinism and per-argument `in`/`out` modes; synthesize dedicated backward procedures for `<=>>` embeddings and turn disjoint `+`/`~` branches into direct decision trees.
3. *Milestone C3 — LLVM IR Backend (Pure + `sciw` Kernels First):*
   Emit LLVM IR (via `llvmlite` or MLIR) for deterministic pure procedures, unboxed `Nat64`/`Float64` loops, contiguous `Tensor` kernels, and unrolled `Cl(p,q,r)` Geometric Algebra expressions; benchmark against C/Julia on numerical and GA workloads.
4. *Milestone C4 — Perceus Reuse, `Action` Lowering & Hybrid Actor Runtime:*
   Add reference-counting with in-place reuse for pure algebraic data (`List`, `Rope`), direct pointer loads/stores for `Assignable`/`Pointer` actions, and a minimal work-stealing actor runtime solely for non-mode-resolved concurrent subgraphs.

= Optimizations: Proof-Checking Speed, Runtime Elimination, and Lessons from Rattle / AnTT

Anthropic's open-source research preview *Rattle* (with its custom cubical proof assistant *AnTT* and executable *x86-model*) demonstrates a complementary family of optimizations — not only for making compiled code fast, but for making *formal verification and incremental compilation* fast enough for both humans and autonomous AI agents. Many of these ideas fit Wombat4's Topos, rigid `NewType` (`∃!%`), and bidirectional architecture directly.

== Verification-Time Optimizations (Fast, Parallel, Incremental Checking)

1. *Opaque-by-Default Declarations & Controlled Unfolding (from AnTT):*
   - Every definition and `.wi` module export should be *opaque by default* during type- and proof-checking: callers see only the `Structure` / `Prop` specification unless an explicit `unfold` is requested.
   - Because downstream proofs depend only on the abstract interface (reinforcing Wombat4's rigid `NewType` / `∃!%` contract), changing an internal implementation invalidates *zero* downstream proofs or build caches.
2. *Declaration-Level Parallelism & Content-Addressed Caching:*
   - Track exact per-declaration dependencies (including which callees were actually unfolded) and cache verified proofs and narrowed signatures by content hash.
   - Independent declarations in a module graph check in parallel across CPU cores, targeting sub-100ms incremental rebuilds even on large libraries.
3. *Stateless Bidirectional Tactics & Built-in `omega` Linear Arithmetic:*
   - Rather than an imperative mutable proof-goal stack, run proof tactics (`rw`, `simp`, `omega`) inside Wombat4's existing outer-inward bidirectional checker.
   - A fast built-in `omega` solver for linear `Nat`/`Int` inequalities (`0 <=% i <% xs.length`, loop-variant decrease) discharges routine refinement (`//`) and stream-totality obligations in microseconds without shelling out to an external SMT solver.
4. *Structured Proof-Obligation Emission for AI-Assisted Loops (`--check-proofs --obligations`):*
   - Emit machine-readable goals (target `Prop`, hypotheses in scope, source span) for every `$TBS` hole, `🕱` evil override, and unproven refinement/totality obligation so humans or AI agents (using `.agents/skills/wombat4/`) can discharge and re-verify obligations incrementally.

== Code-Generation & Runtime Optimizations

1. *Proof-Carrying Bounds-Check & Safety-Check Elimination:*
   - Following Rattle's zero-overhead `Vec::at`, accept a statically proven index `i : Fin(xs.length)` (discharged automatically by `omega` in standard loops or hoisted to a single entry check) so native backends drop per-element bounds checks completely.
   - Apply the same principle to division-by-zero (`NonZero`), stream totality (eliminating error-tag branches inside inner `for` loops), and generational-reference liveness checks (hoisting `slot_gen` checks out of hot loops via LLVM LICM when no `delete`/`close_owner` can alias inside the loop).
2. *Stream Fusion (Deforestation) for `{' ... }` and `for`:*
   - Because pure `{' ... }` streams are referentially transparent and total (cannot fail), pipelines such as `take(n, squares(gtTwo(natsFrom(0))))` fuse completely into a single allocation-free tight loop — eliminating intermediate continuation frames, tuples, and list allocations.
3. *Translation Validation for Aggressive Backends:*
   - Rather than blocking native optimization on a full CompCert-style proof of LLVM/Cranelift, validate *each compiled kernel* by checking that the emitted IR/machine code refines the source Core IR (`ImplSpec Implies% AbstractSpec` in Wombat4's refinement framework). This lets the backend apply aggressive SIMD, SROA, GA blade unrolling, and representation switching while keeping the trusted computing base tiny.

== Deliberate Non-Borrowings (Where Wombat4 Takes a Different Path)

- *No Rust/Polonius Borrow Checker:* Wombat4 retains its four-tier borrow-checker-free memory model (`static`, `local`, `withRegion`, generational `new`/`delete`), relying on lexical escape analysis + LLVM loop-invariant generation hoisting rather than lifetime-annotation plumbing.
- *No Custom Hardware Emulator From Scratch:* Instead of re-implementing a full x86-64/Linux CPU model, Wombat4 targets LLVM/Cranelift with optional translation validation (and can treat external FFI/hardware semantics as closed `TlaSpec` protocols).

= Future Chapters _(Placeholder)_

Additional long-term architectural chapters — such as separate compilation & binary `.wi` interfaces, adaptive runtime representation migration guided by `∃!%` proofs, and interactive proof-assistant LSP support — will be appended here as the project evolves.
