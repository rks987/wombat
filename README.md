# Wombat4

**Wombat4** is a general-purpose programming language unifying practical software engineering with formal mathematics. Its pure core is the internal language (Mitchell–Bénabou language) of an **Elementary Topos** with adhesive subtyping and a Kelly/Lawvere hierarchy of **Types**, **Propositions**, **Classes**, and **Structures** — while hiding all of that foundational machinery from ordinary programmers.

## Key Ideas

- **Elementary Topos pure core (`Type` & `Prop` = $\Omega$):** Ordinary programs live in small `Type`s and extensional truth values `Prop` (with `⊤` = `$Top`, `⊥` = `$Bottom`, `Bool isa Prop`, and `T // P` as subobject pullbacks). Because `Prop` is the small subobject classifier $\Omega$, Dedekind's classic 4-axiom `Nat` works directly in every topos, and pure Wombat has both a computable model in Hyland's *Effective Topos* ($\mathbf{Eff}$) and a classical model in $\mathbf{Set}$.
- **Adhesive type lattice & narrowing execution:** Subtyping (`isa` via monomorphisms `<=>>`), unions (`UnionType` = pushouts along monos), intersections (`IntersectionType` = pullbacks), subsets (`Nat//[42]`), and failure (`Total(Y)` = partial-map classifier) form a unified distributive lattice. Compilation (before time `0`) and runtime both narrow types downward.
- **Unified `Structure`s & rigid multi-implementation `NewType`s:**
  - *Small `Structure`s* (all fields in `Type`, e.g. `` `Complex = < : `re:Real; `im:Real; > ``) are finite limits in the topos — directly usable as rigid `Type`s with zero ceremony.
  - *Large `Structure`s* (with `Type`/`Class` fields, e.g. `Monoid`, `Vect(F)`, `Category`) define categorical theories/sketches and their categories of models $\mathbf{Mod}(S)$.
  - Whenever $\mathbf{Mod}(S)$ is *contractible* (`Unique%(StructureIso(s1, s2))`), `NewType` packages it as a small `Type` whose implementations (`ConsList`, `ArrayList`, `RopeList`) can be swapped freely via pragmas, compiler specialization, or adaptive runtime migration, with `🕱`-discharged fast overrides.
- **`Class`es with hidden floating size (`mugen`):** `Type` is a `Class` (blocking Russell's paradox without universe-number clutter). Under the hood, a `mugen` displacement solver lets `Class` float smoothly so higher category theory (`Category`, `CAT`, functor categories) never hits a 2-level NBG wall.
- **Bidirectional embeddings & time-ordered `Action`s:** Embeddings (`<=>>`) run forward and backward; `+` (commutative combine) and `~` (fallback) replace `if`/`case`; impure `Action`s (`~>>`) and mutable `Assignable`s live outside the pure topos ordered by `TimeOrder`.
- **Honest Approximate Numbers (`Float64`, `Interval`, `Dist`/`RV`):** Machine floats (`Float64`), outward-rounded `Interval`s, and marginal probability distributions (`Dist`) do *not* falsely claim exact associative `+`/`×`. Instead, `FiniteFloat64 isa Rational` (pullback of `Float64` and `Real`), repeating non-associative `+'` and `×'` pass all flat operands at once (enabling single-rounding Shewchuk summation while preserving explicit nested rounding `(a +' b) +' c`), and correlated uncertainty is modeled cleanly via Markov-category random variables `RV(Ω, T) = Ω =>> T` with `Dist.pushforward` vs explicit independent `Dist.convolveAdd`.

## Repository Layout

```text
docs/
  techSpec.typ            Unified Wombat4 Technical Specification (Typst)
                          including TLA+ temporal logic, Appendices A (Rigidity &
                          Multi-Implementations), B (Types, Classes & Hidden mugen
                          Stratification), and C (Separate Compilation, Compiler & Runtime)
  techSpec.pdf            Compiled PDF specification ready to read on GitHub
  sciw.typ                Scientific Wombat (`sciw`) design: Matrices, Tensors,
                          Geometric Algebra Cl(p,q,r), Torsors, and Units (Typst)
  sciw.pdf                Compiled PDF of Scientific Wombat design
  futurePlans.typ         Long-term architecture & verification roadmap (Typst)
  futurePlans.pdf         Compiled PDF of Future Plans
.agents/skills/wombat4/   Cross-agent AI programming skill (`SKILL.md` + `references/`)
src/
  lexer.py                Configurable lexer (with optional uniform size suffixes)
  woperator.py            Mixfix & repeating operator table
  wast.py                 AST definitions
  compiler.py             Operator-precedence parser & MCT directives
  wuniverse.py            mugen size-stratification solver (Type / Class / paradox detection)
  wtype.py                Adhesive `isa` type lattice (Union/Intersection, subsets, Assignable)
  wengine.py              Outer-inwards actor/propagator engine, TimeOrder store & rollback
  wga.py                  Pure-Python Geometric Algebra Cl(p,q,r) & exact Q[i] ClC/Lie engine
  wsym.py                 Exact symbolic 26D BosonicString oscillator & Virasoro engine
  woct_e7.py              Exact STA-Octonion (Lasenby) & E7 3-generation (Baez) engine
  wlit.py                 Literate Wombat (`#%` LaTeX comments + `@eval`/`@verify`/`@table` -> PDF)
  wops.py                 Bidirectional arithmetic, comparisons, NewType/Assignable/sciw ops
  wproof.py               Mitchell-Bénabou `Prop` & TLA+ formal proof checker
  wimpl.py                Multi-implementation registry, fastOverride/fastConvert & adaptive migration
  wtla.py                 Executable TLA+ trace monitor & Mini-TLC finite-state model checker
  wlint.py                Precedence, bracketing & layout linter (W001..W006 + Quick Fixes)
  wlsp.py                 Zero-dependency pure-Python JSON-RPC LSP server (stdio)
  wombat.py               CLI (`--lint`, `--check-sizes`, `--check-proofs`, `--check-tla`, `--call`, `--rev`)
  wbuiltin.py             Bootstrap builtins & minimal evaluator
  utility.py              Error reporting & helpers
editors/
  vscode/                 VS Code extension (TextMate grammar, auto-closing brackets, LSP client)
wlib/
  wombat.wh               Core lexical rules & AST operators (wombat.core)
  builtin.wh              Topos builtins (`Type`, `Prop`, `⊤`, `⊥`, `Class`, `Assignable`, TLA+ ops)
  sciw.wh                 Scientific Wombat (`sciw`): Julia/Fortran operators, linalg, tensors, GA, torsors, SI units
  spec/
    rigidity.wh           `SmallCategory`, locally small `Category`, `initialUniqueIso`
    nat.wh                Dedekind's 4-axiom `NatSpec`, arithmetic via `isEqual`, `Nat64`/`Fin`
    list.wh               Rigid `List(X)` spec, derived ops, covariant `isa` lift
    temporal.wh           TLA+ temporal specification structures & proof combinators
    approx.wh             Approximate number specs (`ApproxListOp`, `ApproxArith`, `ProbSpace`)
    linalg.wh             Vectors, Matrices, and variance-tracked rank-(p,q) Tensors
    ga.wh                 Geometric Algebra `Cl(p,q,r)` and Matrix/Tensor <-> GA bridge
    torsor.wh             Formal `Torsor(G)`, affine `Point`/`Disp`, `TempC`, `Epoch`
    units.wh              Multiplicative R_{>0}-torsor SI dimensional analysis
examples/
  topos_and_classes.w     Small Topos (`Complex`, `⊤`/`⊥`, `Nat//[42]`) vs `Class`, `TypeCat`, `CAT`
  complex_impls.w         `Complex` both as small rigid `Structure` and Cartesian/Polar `NewType`
  nat_impls.w             `NatUnary` & canonical `NatBinary`, O(log n) `🕱` add, fast converter
  list_impls.w            `ConsList`, `ArrayList`, and quotient `RopeList` with pragmas
  vect_rigidity.w         Baez Stuff/Structure/Property: coordinate-free `Vect` vs rigid `CoordVect`
  rational_and_set.w      Quotient vs reduced `Rational`; `FinSet(X)` order-independence
  nat_monoid_clean.w      Monoid proof for `(Nat, addNat, zero)` against `wlib/spec/nat.wh`
  tla_counter_and_mutex.w Executable TLA+ Bounded Counter & Peterson's 2-process Mutex (`--check-tla`)
  approx_numbers.w        `Float64` repeating `+'`/`×'`, outward-rounded `Interval`, `Dist` & `RV`
  sciw_ga_tensor_units.w  Scientific Wombat showcase: `A \ b`, `Tensor`, `VGA3`/`PGA3`, `Torsor`, SI units
tests/
  test_pipeline.py        Parser, lexer, and evaluator tests
  test_topos_sizes.py     Topos/Class size stratification, `natUniqueIso.w`, and paradox rejection tests
  a/                      Minimal runnable programs
  big/natUniqueIso.w      Complete Dedekind uniqueness proof for `NatSpec`
```

## Quick Start

```bash
# Run the full test suite
python3 -m unittest discover -s tests -v

# Run TLA+ model checking & precedence linter on Bounded Counter & Peterson's Mutex
python3 src/wombat.py --lint --check-sizes --check-tla examples/tla_counter_and_mutex.w

# Build the specification PDF (requires Typst)
typst compile docs/techSpec.typ docs/techSpec.pdf
```

## Editor / LSP Setup

`src/wlsp.py` is a zero-dependency pure-Python LSP server (stdio JSON-RPC 2.0) providing live syntax/lint/size/proof/TLA+ diagnostics, hover parse previews (`Parsed as: (...)`), ghost-parens inlay hints, go-to-definition, quick fixes, and `\box`/`\evil` Unicode snippets:

- **VS Code:** See [editors/vscode/README.md](editors/vscode/README.md) (`cd editors/vscode && npm install`).
- **Neovim (`nvim-lspconfig` / native `vim.lsp.start`):**
  ```lua
  vim.api.nvim_create_autocmd("FileType", {
    pattern = "wombat",
    callback = function()
      vim.lsp.start({ name = "wombat4", cmd = { "python3", "src/wlsp.py" } })
    end,
  })
  ```
- **Helix (`~/.config/helix/languages.toml`):**
  ```toml
  [[language]]
  name = "wombat"
  file-types = ["w", "wh"]
  language-servers = ["wombat4-lsp"]

  [language-server.wombat4-lsp]
  command = "python3"
  args = ["src/wlsp.py"]
  ```

## AI Assistant Skill (`wombat4`)

This repository includes a cross-agent [Agent Skill](.agents/skills/wombat4/SKILL.md) (`.agents/skills/wombat4/`) teaching AI coding assistants Wombat4's exact syntax, constraint-narrowing semantics, Topos/TLA+ proofs, Scientific Wombat (`sciw.wh`), Literate PDFs (`--literate`), and common pitfalls:

- **Automatic in this repo:** Antigravity, Codex, Cursor, and Claude Code automatically discover `.agents/skills/wombat4/SKILL.md` when working inside a clone of this repository.
- **Install into another project / globally:** Copy `.agents/skills/wombat4/` into your target workspace's `.agents/skills/` (or `~/.agents/skills/` / `~/.gemini/config/skills/`), or install directly from GitHub with `npx skills add <owner>/wombat --skill wombat4`.

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
