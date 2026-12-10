# Wombat4

**Wombat4** is a general-purpose programming language designed to unify practical software engineering with formal mathematical statements and proofs.

## Key Ideas

- **Execution as type narrowing:** Every expression lives in a bounded distributive type lattice (`isa`, `Union`, `Intersection`, `Empty`, `Any`). Compilation (execution before time `0`) and runtime both narrow types downward — a singleton subset `T // { : $ =% v }` is a value, and `Empty` is failure ("look elsewhere").
- **Rigid, multi-implementation `NewType`s:** Types are specified by rigid structures unique up to *unique* isomorphism (`∃!%`). A single abstract type (such as `Nat` or `List(X)`) can have multiple concrete implementations (`ConsList`, `ArrayList`, `RopeList`) switched via pragmas, static cost-model specialization, or adaptive runtime migration — with automatic diamond commutation and `🕱`-discharged fast overrides.
- **Proof-irrelevant `Prop` & stratified universes:** Propositions (`Prop↑ℓ isa Type↑ℓ`) occupy 0 bits at runtime. Universe levels use `mugen`-style displacement algebras with automatic typical-ambiguity defaulting and uniform explicit suffixes (`↑`, ASCII `^^`, or superscripts `⁰¹²`) attachable to any identifier or operator.
- **Bidirectional embeddings & combinators:** Embeddings (`<=>>`) and isomorphisms (`<<=>>`) run both forward and backward. Branching replaces `if`/`case` with commutative combine (`+`, requiring branch agreement on overlap) and ordered fallback (`~`).
- **Pure computation vs. time-ordered `Action`s:** Pure functions (`=>>`, `=>`) execute outside time; side effects and mutable `Assignable` cells are isolated in `Action`s (`~>>`, `~>`) ordered by `TimeOrder`.
- **Mixfix user-defined operators:** Almost all syntax is declared as mixfix/repeating library operators mapping directly to procedure calls.

## Repository Layout

```text
docs/
  techSpec.typ          Unified Wombat4 technical specification (Typst source)
                        including Appendices A (Rigidity & Multi-Implementations),
                        B (mugen Universe System), and C (Separate Compilation & Runtime)
src/
  lexer.py              Configurable token lexer (with uniform universe-suffix parsing)
  woperator.py          Mixfix & repeating operator table
  wast.py               AST definitions
  compiler.py           Operator-precedence parser & MCT directive handler
  wbuiltin.py           Bootstrap builtin types & minimal evaluator
  utility.py            Error reporting & helpers
wlib/
  wombat.wh             Core lexical rules & AST operators (wombat.core)
  builtin.wh            Standard operators, stratified universes, logic & algebraic structures
  spec/
    rigidity.wh         Generic categorical theorems (initialUniqueIso, initialAlgebraUniqueIso)
    nat.wh              Predicative rigid Nat spec, arithmetic via isEqual, Nat64/Fin subsets
    list.wh             Predicative rigid List(X) spec, derived ops, covariant isa lift
examples/
  universes.w           mugen defaulting, cumulativity, explicit ↑/^^/⁰¹ syntax, paradox check
  nat_impls.w           NatUnary & canonical NatBinary, O(log n) 🕱-discharged add, fast converter
  list_impls.w          ConsList, ArrayList, and quotient RopeList with fast overrides & pragmas
  vect_rigidity.w       Baez Stuff/Structure/Property: coordinate-free Vect vs rigid CoordVect
  rational_and_set.w    Quotient vs reduced Rational; FinSet(X) and order-independence
  nat_monoid_clean.w    Proof that (Nat, addNat, zero) is a Monoid against wlib/spec/nat.wh
tests/
  test_pipeline.py      Parser, lexer, universe-suffix, and evaluator test suite
  a/                    Minimal runnable programs (strings, closures, structures)
  big/natUniqueIso.w    Full Dedekind uniqueness theorem proof for NatSpec
```

## Quick Start

### Run the test suite
```bash
python3 -m unittest tests/test_pipeline.py
```

### Build the technical specification PDF
Requires [Typst](https://typst.app/):
```bash
typst compile docs/techSpec.typ docs/techSpec.pdf
```

## Current Status & Roadmap

Wombat4 is in active design and early prototype implementation:
- **Working now:** Configurable lexer (including uniform `↑` / `^^` / superscript universe suffixes), mixfix/repeating operator parser, canonical standard library headers (`wlib/`), full technical specification (`docs/techSpec.typ`), and minimal string/closure evaluator.
- **Next milestones:**
  1. `mugen` difference-constraint universe solver (`src/wuniverse.py`) with cycle detection and ground-0 defaulting,
  2. Type lattice narrowing engine (`isa`, `Union`, `Intersection`, `//`, `convertsTo` diamond checking),
  3. Proof-obligation engine & `🕱` evil-override verification,
  4. Separate compilation (`.wh` → `.wi`, `.w` → `.wo`) and multi-implementation runtime dispatch.
