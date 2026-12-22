# Topos `Prop` Proofs, Size Stratification, `Action`s & TLA+ Model Checking

## 1. Topos `Prop`, `Class`, and Hidden `mugen` Stratification

- `Type` is a `Class` (`Type isa Class`), blocking Russell's paradox without
  universe-level clutter.
- `Prop` is the small subobject classifier $\Omega$, with `⊤` (`$Top`) and `⊥` (`$Bottom`).
- Propositions & combinators: `And%`, `Or%`, `Not%`, `Implies%`, `Iff%`, `Eq%`,
  `Neq%`, `∀%{ ... }`, `∃%{ ... }`, `∃!%{ ... }`, `Unique%{ ... }`.
- Proof holes: write `$TBS` ("to be supplied") for unfinished sub-proofs.
  - `--check-proofs` checks all completed proofs and reports `$TBS` holes.
  - `--strict-proofs` fails if any `$TBS` hole remains.
- Size check: `--check-sizes` runs `src/wuniverse.py`'s `mugen` displacement solver
  and rejects circular size paradoxes (`U : U`).

## 2. Rigid `Structure`s & Multi-Implementation `NewType`s

- **Small `Structure`** (all fields in `Type`) is directly a rigid `Type`:
  ```wombat
  `Complex = < : `re : Real; `im : Real; >;
  `i = @<Complex : re = 0; im = 1;>;
  ```
- **Large `Structure`** (has `Type`/`Class` fields, e.g. `Monoid`, `NatSpec`, `Category`)
  defines a theory/sketch. When its model category is contractible (`∃!%` isomorphism),
  `NewType` packages it as a small `Type` supporting multiple swappable implementations
  (`implementedBy`, `fastOverride`, `fastConvert`) with `🕱`-marked fast paths carrying
  proof obligations.
- See `examples/nat_impls.w`, `examples/complex_impls.w`, `examples/list_impls.w`,
  and `tests/big/natUniqueIso.w`.

## 3. `Action`s, `Assignable` / `Pointer`, and `TimeOrder`

- Pure procedures (`=>>`, `=>`, `<=>>`, `<<=>>`) cannot perform mutation or I/O.
- Impure `Action`s (`~>>`, `~>`) execute in `TimeOrder` with transactional rollback
  on failure:
  ```wombat
  `c = new(Nat, 0);        # Assignable(Nat) -- auto-derefs to Nat
  c := 5;
  c +:= 3;                 # Atomic read-modify-write -> 8
  `p = c.asPointer;        # Pointer(Nat) -- does NOT auto-deref
  p.set(10);
  p.get                    # -> 10
  ```

## 4. Executable TLA+ Specifications & Mini-TLC (`--check-tla`)

Include `wlib/spec/temporal.wh` (or `wombat.wh` + `builtin.wh`) for TLA+ operators:
- Temporal operators: `□%` (`Always%`), `◇%` (`Eventually%`), `◇□%`
  (`EventuallyAlways%`), `□◇%` (`AlwaysEventually%`), `↝%` (`LeadsTo%`),
  `WF%`, `SF%`, `Enabled%`, `StepStutter`, `StepStrict`.
- Standard pattern (see `examples/tla_counter_and_mutex.w`):
  1. Define a finite state space, `Init`, `Next`, and fairness clauses inside a `TlaSpec`.
  2. State safety (`Spec Implies% □% Inv`) and liveness (`Spec Implies% (P ↝% Q)`).
  3. Run:
     ```bash
     ./build/wombat_c check wlib path/to/spec.w
     ./build/wombat_c lint wlib path/to/spec.w
     ./build/wombat_c check-tla wlib path/to/spec.w
     ```
     Mini-TLC explores the finite state graph and prints concrete stem + lasso
     counterexamples if any safety or liveness property fails.

## 5. Approximate Numbers in Core `wombat.wh`

In strict `wombat.wh`:
- `Float64` does **not** have exact `+` or `×`; use repeating choice chains
  `a +' b -' c` (Shewchuk single rounding) and `a ×' b /' c` (single final rounding).
- `Interval.of(lo, hi)` uses outward rounding (`Interval.contains`).
- `Dist` rejects bare `+'`/`×'` (marginals omit correlation); use
  `Dist.pushforward(mu, rv)` on random variables `RV(Ω, T) = Ω =>> T`, or
  explicit independent `Dist.convolveAdd(d1, d2)`.
