#set document(title: "Wombat4 Optimization Architecture: Well-Grounded Optimizations Without Ad-Hoc UB")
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
  #text(size: 18pt, weight: "bold")[Wombat4 Optimization Architecture]
  #v(0.3em)
  #text(size: 10.5pt, style: "italic", fill: luma(80))[
    Well-Grounded, Semantically Justified Optimizations vs. Ad-Hoc Compiler Guesswork
  ]
]
#v(0.6em)

= Why Ad-Hoc Compiler Optimizations Fail

Linus Torvalds and systems programmers have repeatedly criticized modern C and C++ compilers for *ad-hoc, Undefined-Behavior (UB)-driven optimizations*: fragile sequences of local rewrites that infer "this branch can never execute because a later pointer dereference would be UB," silently delete security checks, reorder memory accesses across subtle aliasing assumptions, or produce deeply mysterious miscompilations that only appear at `-O2`.

The root cause is structural, not merely sloppy compiler engineering:
1. *Weak source semantics:* C/C++ gives the compiler almost no mathematical guarantees about purity, totality, aliasing, or representation independence, so compilers hunt for "clever" loopholes via Undefined Behavior.
2. *Unchecked pass composition:* Dozens of imperative IR passes interact in non-obvious ways, and no pass is required to emit a semantic justification or refinement check.
3. *Conflation of specification with memory layout:* Because data types expose raw bit patterns and pointer arithmetic, changing data layout or fusing loops requires brittle alias analysis instead of algebra.

== Wombat4's Three Laws of Well-Grounded Optimization

Wombat4 takes the opposite approach. Every optimization in Wombat4 must obey three strict laws:

1. *Zero Undefined Behavior:* Wombat4 has *no UB*. Every operation either succeeds with a mathematically specified value or fails deterministically (e.g., `use-after-free`, `double-delete`, `escape error`, narrowing to `Empty`). No optimization may ever assume "this failure cannot happen" without a *proof* (from the type lattice, `omega`, or `Prop`).
2. *Explicit Semantic Justification:* Every optimization belongs to a named, mathematically sound transformation class (representation rigidity `∃!%`, effect encapsulation, total stream fusion, mode/determinism lowering, or proven safety-check erasure) whose soundness theorem holds unconditionally inside the Topos / `TimeOrder` semantics.
3. *Refinement & Translation Validation:* Every optimized lowering must refine the unoptimized semantics (`ImplSpec Implies% AbstractSpec` up to stuttering equivalence `[Next]_v`). For critical code or `--validate-opt`, the compiler validates that the emitted native IR preserves source semantics rather than asking the user to blindly trust an optimizer.

= Seven Classes of Well-Grounded Wombat4 Optimizations

#table(
  columns: (auto, 1fr, 1fr, auto),
  inset: 5pt,
  [*Class*], [*Transformation*], [*Mathematical Justification*], [*Risk of Miscompile*],
  [*1. Rigidity (`∃!%`)*],
  [Swap concrete `NewType` reps (`Nat64` vs bigint, array vs rope, Cartesian vs Polar)],
  [`Unique%(StructureIso(s1, s2))` + pure code cannot observe internal rep],
  [Zero (proven iso)],
  [*2. Effect Encapsulation*],
  [Promote locally stateful `~>>` / `~>` (`local` / `withRegion` only) to pure `=>>` / `=>`],
  [Lexical non-escape + zero external refs/I/O $arrow.double$ empty external `TimeOrder` footprint],
  [Zero (checked statically + `FrameExit`)],
  [*3. Mode & Determinism*],
  [Compile propagator cells & `+`/`~` scopes into direct register calls, flags, and jump tables],
  [Mercury-style static mode (`in`/`out`), determinism (`det`/`semidet`), and disjoint-guard analysis],
  [Zero (semantics-preserving lowering)],
  [*4. Stream Fusion*],
  [Fuse pure #raw("{' ... }") + `for` pipelines into allocation-free scalar loops],
  [Pure `{'` is referentially transparent *and* statically total (cannot fail)],
  [Zero (no error-truncation hazard)],
  [*5. Proof-Carried Erasure*],
  [Eliminate bounds checks (`Fin(n)`), div-by-zero, ghost `Prop`, and loop-invariant `slot_gen` checks],
  [Discharged by `omega` / `Prop` proof or lexical non-aliasing (no `delete` in loop)],
  [Zero (only erased when proven)],
  [*6. Domain Specialization*],
  [Erase SI units/`Torsor` tags; unroll sparse `Cl(p,q,r)` GA blades & `Tensor` contractions into SIMD/FMA],
  [Algebraic identities (Clifford/multilinear laws) + phantom dimensional types],
  [Zero (exact algebra; `Float64` `+'` explicit)],
  [*7. Verification Speed*],
  [Opaque-by-default `.wi` modules, parallel declaration checking, content-addressed caching],
  [AnTT/Rattle controlled unfolding + rigid interface abstraction],
  [Zero (sound caching)],
)

== Class 1: Representation Independence & Swapping (`∃!%`)

In C or Rust, changing a linked list to a contiguous array or switching arbitrary-precision integers to machine `i64` requires rewriting user code. In Wombat4, every rigid `NewType` (`Nat`, `List(X)`, `Complex`, `FinSet(X)`) is defined by a `Structure` whose model category is contractible (`Unique%(StructureIso(s1, s2))`).

- *Static representation selection:* Using call-site operation histograms (or explicit pragmas `{% useImpl ... %}`), the compiler picks the optimal concrete representation per region or dataflow island:
  - `Nat` $arrow$ unboxed machine `u64` (`Nat64`) whenever range narrowing or `omega` proves a bound, widening cleanly to limbs only when needed.
  - `List(T)` $arrow$ contiguous unboxed array (SIMD-friendly), rope (for heavy concatenation), or persistent cons-list (for shared structural tails).
  - Small `Structure`s (`Complex`, `Point`, `Interval`, `WittPair`) $arrow$ full scalar replacement of aggregates (SROA) into CPU/SIMD registers.
- *Amortized adaptive migration:* Inside `Assignable(T)` / `Pointer(T)`, stored pure values may migrate transparently between representations (preserving handle identity and `TimeOrder` via stuttering-invariant steps) using a competitive ski-rental bound so conversion never thrashes.

== Class 2: Local Effect Encapsulation (`~>>` $arrow$ `=>>`, `~>` $arrow$ `=>`)

Consider the imperative list sum:
```wombat
`sum = { List(Nat)`l ~>> Nat :
  `s = local Nat 0;
  for `i in l do s +:= i od;
  s
};
```
Although `sum` performs time-ordered mutation internally (`s +:= i`), it satisfies four checkable conditions:
1. Its domain and codomain carry no external mutable capabilities (`Assignable`, `Pointer`, `Region`, `ActionStream`).
2. It allocates *only* lexically scoped `local` / `withRegion` slots (no global `new`, `static`, `delete`, or external I/O).
3. It never reads or writes any captured outer mutable reference or calls any un-encapsulated external `Action`.
4. `FrameExitProp` enforces lexical non-escape and frees all local slots on return.

Consequently, `sum`'s internal `TimeOrder` is completely invisible outside the call — exactly like Haskell's `runST` or Koka's local heap effect, with zero monad syntax. Wombat4 therefore *promotes `sum` automatically from `~>>` to pure `=>>`* (and `~>` to `=>`), isolating its internal `action_trace`.

*Optimization payoff:* Once promoted to `=>>`, `sum` unlocks every pure optimization — CSE, memoization, auto-parallelization across CPU/GPU threads, safe use inside pure `{' ... }` streams, and `noalias` LLVM lowering — while keeping the fast, zero-allocation imperative accumulator loop inside!

== Class 3: Compiling Away the Propagator Engine (Mode, Determinism & Switch Indexing)

Wombat4's prototype engine executes every expression as a general bidirectional actor network with copy-on-write child scopes. For 95%+ of real code (including the self-hosting compiler!), static analysis eliminates that overhead completely, following Mercury's proven pipeline:

1. *Mode analysis (`in` vs. `out`):* Infers dataflow direction at each call site (including reversed `<=>>` / `⁻¹` calls) and generates direct directional functions passing unboxed values in registers.
2. *Determinism classification (`det`, `semidet`, `nondet`):*
   - `det` (exact 1 result, cannot fail): compiles to a direct native function call with zero error-handling overhead.
   - `semidet` (0 or 1 result, may fail): compiles to a value plus a 1-bit status flag (`cmp`/`jcc`) — eliminating forked heap scopes completely!
   - `nondet` / true runtime concurrency: uses lightweight work-stealing coroutines *only* where static mode analysis leaves unresolved concurrent dataflow.
3. *Disjoint-guard switch indexing:* Detects disjoint patterns across `+` and `~` branches (e.g., `DisjointUnion` tags, `Nat 0` vs. `Nat(n+1)`, literal matches) and lowers them to $O(1)$ jump tables or binary search trees.
4. *Transactional rollback minimization:* For `~` partial actions, copy-on-write undo logs are emitted *only* for the exact mutable slots actually written inside the speculative left branch (zero overhead for read-only or pure branches).

== Class 4: Stream Fusion (Deforestation) for `{' ... }` and `for`

Traditional lazy generators in Python or JavaScript allocate heap frame objects and yield boxed values on every step. In Wombat4, pure `{' ... }` streams are *both* referentially transparent *and* statically proven total (unable to fail):
```wombat
take(n, squares(gtTwo(natsFrom(0))))
```
Because no intermediate stage can fail or observe external `TimeOrder`, the compiler safely fuses `natsFrom` $arrow$ `gtTwo` $arrow$ `squares` $arrow$ `take` into a single tight, zero-allocation state-machine loop:
- Zero heap continuation frames (`_GenState`, `_ForFrame`).
- Zero intermediate lists or `(item, nextStream)` tuple boxing.
- Direct scalar register loop equivalent to hand-written C.

== Class 5: Proof-Carrying Safety-Check Elimination & Generational Hoisting

Inspired by Anthropic's *Rattle*, Wombat4 never deletes safety checks by guessing about UB — it deletes them *only when mathematically discharged*:

1. *Bounds checks (`Fin(n)`):* Indexing `xs.at(i)` with `i : Nat // { : $ < xs.length }` (discharged automatically by a built-in `omega` linear-arithmetic solver in `for` / counter loops) emits raw unchecked loads with proven memory safety.
2. *Division-by-zero & numeric narrowing:* Proving `d ≠% 0` eliminates runtime zero-checks; narrowing `Nat` to `0 <=% x <% 2^64` eliminates overflow promotion checks.
3. *Generational reference hoisting (Vale/LLVM LICM):* A heap `new`/`delete` slot carries an integer generation counter. Inside any loop whose effect footprint contains no `delete` (or no `delete` of matching type/region), the single generation check hoists cleanly *outside* the loop — giving raw-pointer inner-loop speed with 100% use-after-free safety.
4. *Stack & arena lowering:* Non-escaping `local` lowers to CPU stack registers (`alloca` + mem2reg); `withRegion` lowers to a fast bump pointer freed by resetting a single register at block exit ($O(1)$ bulk deallocation, zero GC pauses).
5. *Total ghost erasure:* All `Prop` proof terms, `$TBS`-free certificates, and `∀%`/`∃!%` witnesses erase completely after `--strict-proofs` — zero runtime bytes and zero runtime cycles.

== Class 6: Domain Specialization (Scientific Wombat, Units, Torsors, GA, Tensors)

1. *Zero-cost physics tags:* SI `Quantity` dimensions (`m`, `kg`, `s`, `N`, `J`), `Torsor` affine wrappers (`Point` vs. `Disp`, `TempC`, `Epoch`), and `Tensor` index variances (`up`/`down`) are erased completely after type checking — identical assembly to raw `double`.
2. *Geometric Algebra blade unrolling (`Cl(p, q, r)`):* Sparse multivector products (`a * b`, `R * v * ~R`, `a ^ b`) specialize at compile time to the active grade blades (matching GAALOP), turning dictionary loops into straight-line SIMD/FMA register sequences.
3. *Explicit floating-point honesty:* Exact arithmetic never silently reassociates `Float64`. Non-associative `+'` / `×'` repeating chains lower to either fast hardware FMA (when user selects fast approximate mode) or Shewchuk/compensated summation (when exact-rounding mode is selected) — *never* silently rewriting precision behind the programmer's back.

== Class 7: Verification & Build-Time Optimizations (Lessons from AnTT / Rattle)

Making *the compiler and proof checker itself* fast is equally essential for human and AI workflows:
1. *Opaque-by-default `.wi` modules:* Definitions do not unfold across module boundaries unless explicitly requested, preventing cascading cache invalidation when implementations change.
2. *Declaration-level parallel & content-addressed caching:* Each top-level binding caches its narrowed type, mode/determinism summary, encapsulation status, and proof certificate keyed by content hash of its body and unfolded dependencies — targeting sub-100ms incremental rebuilds.
3. *Stateless bidirectional tactics & built-in `omega`:* Linear arithmetic and congruence closure run directly inside the bidirectional checker without mutable goal stacks or slow external process calls.
4. *Perceus-style selective RC & pure reuse (BendRT / Lean 4):* Per-datatype static "hotness" analysis identifies which pure types can ever be duplicated; only hot types carry a compact 24-bit reference count in a thread-local slab header, while affine single-use values are freed immediately or reused in-place (`rc == 1`) on destructuring/update — giving pure `List`, `Map`, `Structure`, and `sciw` GA/tensor pipelines imperative memory bandwidth without a tracing GC and without requiring explicit `+` cloning syntax from the programmer.
5. *Structured contention-free fork-join parallelism:* Once `=>>` totality (structural descent) and thread-local slabs are in place, pure `=>>` and auto-promoted `~>>` $arrow$ `=>>` functions lower safely via structured binary fork-join (`parMap`, `parFold`, `parBoth`) to multi-core CPU threads (and optional CUDA/Metal kernels) directly from the single C99 translation unit with zero data-race risk.

= Trust Architecture, Optimization Flags, and Translation Validation

To permanently prevent Torvalds-style "mystery miscompilations," Wombat4 exposes optimization provenance explicitly:

- *`-O0` (Reference Semantics):* Direct lowering with zero transformations; serves as the executable oracle for differential testing.
- *`-O1` (Local & Structural):* Ghost erasure, mode/determinism lowering, local stack/`withRegion` arena allocation, and local effect encapsulation (`~>>` $arrow$ `=>>`).
- *`-O2` (Algebraic & Proof-Driven):* Adds stream fusion, `omega`-discharged bounds/liveness hoisting, `Nat64` unboxing, GA blade unrolling, and Perceus in-place reuse.
- *`-O3` (Representation Swapping & SIMD):* Adds cross-module `NewType` representation selection (`∃!%`), tensor/SIMD vectorization, and profile-guided adaptive migration.
- *`--validate-opt` (Translation Validation):* For any selected function or critical kernel, checks that the optimized Core/LLVM IR refines the `-O0` Core IR (via SMT equivalence on pure kernels or `TlaSpec` stutter-refinement on actions), turning any compiler bug into an immediate compile-time error instead of a silent runtime corruption!

= Optimization Roadmap (Milestones O1--O6)

1. *Milestone O1 — Local Effect Encapsulation (`~>>` $arrow$ `=>>`):* _(Implemented in `src/wengine.py`!)_ Automatic purity promotion for `local`/`withRegion`-confined closures with private `TimeOrder` isolation.
2. *Milestone O2 — Typed Core IR & Mode/Determinism Lowering:* Lower Wombat4 to an explicit SSA Core IR with `det`/`semidet` flags, disjoint switch tables, and ghost `Prop`/unit erasure (foundation for the Stage-0 C/LLVM backend in the self-hosting compiler!).
3. *Milestone O3 — Built-in `omega` Solver & Opaque `.wi` Cache:* Fast linear-arithmetic discharge for `Fin(n)` bounds and stream totality, plus content-addressed declaration caching.
4. *Milestone O4 — Pure Stream Fusion & Perceus Reuse:* Fuse `{' ... }` + `for` pipelines into zero-allocation loops and add ref-count-1 in-place reuse for pure `List`/`Map`/`Structure` values.
5. *Milestone O5 — Generational LICM & `NewType` Representation Selection:* Hoist `slot_gen` checks out of `delete`-free loops and automatically select `Nat64` / contiguous `List` / unrolled `Cl(p,q,r)` representations.
6. *Milestone O6 — `--validate-opt` Translation Validation:* SMT/refinement checker verifying optimized kernels against `-O0` Core IR.

= Implemented Principled Optimizations (Current Status)

The first wave of mathematically grounded optimizations across Classes 1–4 is live in both `runtime/wombat_rt.{h,c}` and the twin code generators (`src/wcodegen.py` & `compiler_w/codegen_c.wh`), preserving bit-for-bit Stage 0 $arrow$ 3 parity under `-Wall -Wextra -Werror`:

- *Class 1 (Rigid Specification Representation Switching):*
  - Persistent 32-way Hash-Array Mapped Trie (HAMT) backing `Map` and `FinSet` ($O(1)$ lookup, $O(log_32 n)$ persistent update, deterministic FNV-1a/SplitMix64 hashing).
  - Persistent $O(1)$-amortized frontier-sharing `WListBuf` with zero-copy `slice` and `uncons`.
  - Lazy cached FNV-1a string hashes, zero-allocation static 256-byte `charAt` intern table, zero-copy tail `strSlice`, and a 4 MB bump-arena allocator for immutable runtime values.
  - 1-bit `has_ref` summary flag on composite values + intrusive child lists on `WOwner` + transaction owner-watermark undo filtering, making lexical non-escape checks and block exit $O(1)$ amortized.
- *Class 2 (Algebraic Beta-Reduction & Direct Dispatch):*
  - Inline compilation of immediately-invoked closures and `~` fallback chains (`(C1 ~ ... ~ Ck)(arg)` / `arg | (C1 ~ ... ~ Ck)`) with final-branch transaction elision.
  - Native C `for` loop specialization for statement-position `for` over `List`s.
  - Direct runtime calls for `.at`, `.charAt`, `.has`, `.get`, `.put`, `.getOr`, and `.add` without allocating bound-method closure thunks.
- *Class 3 (Local Effect Encapsulation):*
  - Self-hosted static pass (`compiler_w/typecheck.wh`) automatically proves and promotes pure-internal `~>>` closures using only `local` / `withRegion` slots to pure `=>>` (51 functions promoted inside `compiler_w/` itself).
- *Class 4 (Tail-Call Elimination):*
  - Self tail-call elimination (`_w_tco:` jump) compiles tail-recursive loops into constant-$O(1)$ C stack space (verified at 200,000 iterations in `tests/test_codegen_c.py`).
- *Measured End-to-End Speedup (Native Stage 2 `emit-c` including lex + parse + static check + 43,740-line C99 codegen):*
  - `compiler_w/parse_cli.w`: 4,833 ms $arrow$ *1,384 ms* (*3.49× faster*).
  - `compiler_w/wombat_c.w`: 12,466 ms $arrow$ *3,771 ms* (*3.31× faster*).
