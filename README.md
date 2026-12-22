# Wombat4

**Wombat4** is a general-purpose programming language unifying practical software engineering with formal mathematics. Its pure core is the internal language (Mitchell–Bénabou language) of an **Elementary Topos** with adhesive subtyping and a Kelly/Lawvere hierarchy of **Types**, **Propositions**, **Classes**, and **Structures** — while hiding all of that foundational machinery from ordinary programmers.

> **Read the PDFs directly on GitHub:**
> [Technical Specification (`techSpec.pdf`)](docs/techSpec.pdf) ·
> [Scientific Wombat (`sciw.pdf`)](docs/sciw.pdf) ·
> [Principled Optimizations (`optimizations.pdf`)](docs/optimizations.pdf) ·
> [Future Plans (`futurePlans.pdf`)](docs/futurePlans.pdf)

## Key Ideas

- **Elementary Topos pure core (`Type` & `Prop` = $\Omega$):** Ordinary programs live in small `Type`s and extensional truth values `Prop` (with `⊤` = `$Top`, `⊥` = `$Bottom`, `Bool isa Prop`, and `T // P` as subobject pullbacks). Because `Prop` is the small subobject classifier $\Omega$, Dedekind's classic 4-axiom `Nat` works directly in every topos, and pure Wombat has both a computable model in Hyland's *Effective Topos* ($\mathbf{Eff}$) and a classical model in $\mathbf{Set}$.
- **Adhesive type lattice & narrowing execution:** Subtyping (`isa` via monomorphisms `<=>>`), unions (`UnionType` = pushouts along monos), intersections (`IntersectionType` = pullbacks), subsets (`Nat//[42]`), and failure (`Total(Y)` = partial-map classifier) form a unified distributive lattice. Compilation (before time `0`) and runtime both narrow types downward.
- **Unified `Structure`s & rigid multi-implementation `NewType`s:**
  - *Small `Structure`s* (all fields in `Type`, e.g. `` `Complex = < : `re:Real; `im:Real; > ``) are finite limits in the topos — directly usable as rigid `Type`s with zero ceremony.
  - *Large `Structure`s* (with `Type`/`Class` fields, e.g. `Monoid`, `Vect(F)`, `Category`) define categorical theories/sketches and their categories of models $\mathbf{Mod}(S)$.
  - Whenever $\mathbf{Mod}(S)$ is *contractible* (`Unique%(StructureIso(s1, s2))`), `NewType` packages it as a small `Type` whose implementations (`ConsList`, `ArrayList`, `RopeList`) can be swapped freely via pragmas, compiler specialization, or adaptive runtime migration, with `🕱`-discharged fast overrides.
- **`Class`es with hidden floating size (`mugen`):** `Type` is a `Class` (blocking Russell's paradox without universe-number clutter). Under the hood, a `mugen` displacement solver lets `Class` float smoothly so higher category theory (`Category`, `CAT`, functor categories) never hits a 2-level NBG wall.
- **Bidirectional embeddings, `Action`s & local effect encapsulation (`~>>` $\to$ `=>>`):** Embeddings (`<=>>`) run forward and backward; `+` (commutative combine) and `~` (fallback) replace `if`/`case`; impure `Action`s (`~>>`) live outside the pure topos ordered by `TimeOrder`. When an action only mutates fresh `local` cells and never touches caller state or I/O, the compiler automatically promotes `~>>` to pure `=>>`.
- **Four-tier memory safety without a borrow checker:** Mutable cells use `Assignable(X)` (auto-deref `isa X`) or `Pointer(X)` (explicit dereference, preventing accidental pointer chasing), with `Assignable(Assignable(X))` statically banned. Four lifetimes cover every use case — `new`/`delete` (generational heap handles), `local` (lexical scope), `static` (program lifetime), and `withRegion` (safe cyclic/aliased arenas) — with automatic `TimeOrder` rollback across `~` fallback branches.
- **Lazy pure & action streams (`{'` / `{~'`, `yield`, `yieldFrom`, `for`):** Pure lazy streams `Stream(X)` are authored with `{' X : ... yield(x) ... }` and statically checked for purity and totality (ending only by clean exit, never by failure); side-effectful streams use `{~' X : ... }`; both are consumed ergonomically with `for `x in s do ... od`.
- **Executable TLA+ temporal logic (`□%`, `◇%`, `◇□%`, `□◇%`, `↝%`):** Temporal properties over `TimeOrder` histories are first-class `Prop`s checked both symbolically (`--check-proofs`) and against concrete state spaces via a built-in Mini-TLC finite-state model checker (`--check-tla`).
- **Honest approximate numbers (`Float64`, `Interval`, `Dist`/`RV`):** Machine floats (`Float64`), outward-rounded `Interval`s, and marginal probability distributions (`Dist`) do *not* falsely claim exact associative `+`/`×`. Instead, `FiniteFloat64 isa Rational` (pullback of `Float64` and `Real`), repeating non-associative `+'` and `×'` pass all flat operands at once (enabling single-rounding Shewchuk summation while preserving explicit nested rounding `(a +' b) +' c`), and correlated uncertainty is modeled via Markov-category random variables `RV(Ω, T) = Ω =>> T` with `Dist.pushforward` vs explicit independent `Dist.convolveAdd`.
- **Scientific Wombat (`sciw.wh`) & Literate Wombat PDFs (`--literate`):** Including `wlib/sciw.wh` installs a Julia/Fortran-friendly operator environment with Matrices (`A \ b`), variance-tracked rank-$(p,q)$ Tensors, Geometric Algebra `Cl(p,q,r)`, Torsors & SI Units, plus exact algebraic physics libraries (`ClC`/`Cl(11,1)` spinors, 26D BosonicString/Virasoro oscillators, Lasenby STA-Octonions, and Baez $E_7$ three-generation structure). Literate `#%` LaTeX comments with live `@eval`/`@verify`/`@table` tags compile directly into publication-ready, execution-verified PDFs.
- **Self-hosted native C99 toolchain (`compiler_w/` + `wlib/sciw/` + `runtime/`):** Wombat4 compiles itself — including the lexer, dynamic mixfix parser, static checker (mugen universes, memory safety, streams, local effect encapsulation), precedence/bracketing linter (`lint`), Mitchell–Bénabou & TLA+ formal proof checker (`check-proofs`/`strict-proofs`), Mini-TLC finite-state TLA+ model checker (`check-tla`), JSON-RPC 2.0 Language Server (`lsp`), Literate Wombat PDF generator (`tex`/`literate`), full pure-Wombat4 scientific engines (`wlib/sciw/`: exact $\mathbb{Q}[i]$ Clifford algebras `ClC`, real `Cl(p,q,r)`, linear algebra/tensors, torsors/SI units, 26D BosonicString/Virasoro, Lasenby STA-Octonions, Baez $E_7$), and C99 codegen (`emit-c`/`build-c`) — into a single portable `-Wall -Wextra -Werror`-clean C99 binary (`build/wombat_c`) bootstrapped directly from `bootstrap/wombat_c.c` with **zero Python required**, achieving a verified **Stage 2 == Stage 3 bit-for-bit fixed point** backed by principled Class 1–4 optimizations (persistent 32-way HAMT `Map`/`FinSet`, bump-arena allocator, inline `~` fallback beta-reduction, inline statement `for` loops, direct method calls, dead-code elimination, and self tail-call elimination — yielding a 3.3×–3.5× native speedup).

## Repository Layout

```text
docs/
  techSpec.typ / .pdf     Unified Wombat4 Technical Specification (Topos core, TLA+,
                          Streams, Four-Tier Memory Safety, Appendices A–C)
  sciw.typ / .pdf         Scientific Wombat (`sciw`): Matrices, Tensors, GA Cl(p,q,r), Torsors, SI Units
  optimizations.typ/.pdf  Principled, sound compiler & runtime optimization architecture (Class 1–4)
  futurePlans.typ / .pdf  Long-term architecture, formal specification & self-hosting roadmap
compiler_w/               Self-hosted Wombat4 native toolchain (Stage 2 == Stage 3 fixed point, zero Python)
  ast.wh                  Algebraic AST (`DisjointUnion` + `Structure`), source spans & universe-aware printer
  lexer.wh                Self-hosted Wombat4 lexer (`%/include`, `%^import`, dynamic operators, in-memory buffers)
  operator.wh             Dynamic mixfix/repeating/choice operator table (`%^operator`, `%^overrideOperator`)
  parser.wh               Self-hosted dynamic mixfix operator-precedence parser (100% AST parity + span tracking)
  typecheck.wh            Self-hosted static checker (mugen universes, memory safety, streams, effect promotion)
  lint.wh                 Self-hosted precedence, bracketing & layout linter (W001..W006 + Quick Fixes)
  proof_core.wh           Self-hosted Mitchell–Bénabou term/formula normalization, substitution & alpha/eta equality
  proof.wh                Self-hosted formal `Prop` & TLA+ proof checker (`$TBS` hole tracking, strict mode)
  tla.wh                  Self-hosted Mini-TLC finite-state TLA+ model checker (BFS, Tarjan SCC, WF%/SF% fairness)
  lsp.wh                  Self-hosted JSON-RPC 2.0 Language Server Protocol (stdio: diagnostics, hover, goto-def, inlay hints)
  lit.wh                  Self-hosted Literate Wombat (`#%` LaTeX + live `@eval`/`@verify`/`@table` -> `.tex` & `.pdf`)
  codegen_c.wh            Self-hosted Wombat4 -> C99 codegen (inline `~`/`for`, direct methods, TCO, sciw DCE)
  wombat_c.w              All-in-one native CLI (`check`, `lint`, `check-proofs`, `strict-proofs`, `check-tla`, `lsp`, `tex`, `literate`, `emit-c`, `build-c`)
  lex_cli.w / parse_cli.w Standalone native lexer & parser CLIs
bootstrap/
  wombat_c.c              Checked-in portable C99 bootstrap seed (compile with `cc`, zero Python!)
Makefile                  `make bootstrap` (zero-Python C99 seed build), `make update-seed`, `make test`
runtime/
  wombat_rt.h / .c        Zero-UB C99 runtime (32-way HAMT `Map`/`FinSet`, persistent `WListBuf`,
                          4 MB bump arena, generational refs, `TimeOrder` undo log, lazy streams, thin OS I/O)
.agents/skills/wombat4/   Cross-agent AI programming skill (`SKILL.md` + `references/`)
src/                      Stage-0 Python reference compiler, interpreter, provers, scientific engines & LSP
  lexer.py                Configurable lexer (with optional uniform size suffixes)
  woperator.py            Mixfix, choice & repeating operator table
  wast.py                 AST definitions
  compiler.py             Operator-precedence parser & MCT directives
  wuniverse.py            mugen size-stratification solver (Type / Class / paradox detection)
  wtype.py                Adhesive `isa` type lattice (Union/Intersection, subsets, Assignable/Pointer)
  wengine.py              Outer-inwards actor/propagator engine, TimeOrder store, regions, streams & rollback
  wga.py                  Pure-Python Geometric Algebra Cl(p,q,r) & exact Q[i] ClC / Lie engine
  wsym.py                 Exact symbolic 26D BosonicString oscillator & Virasoro engine
  woct_e7.py              Exact STA-Octonion (Lasenby) & E7 3-generation (Baez) engine
  wlit.py                 Literate Wombat (`#%` LaTeX comments + `@eval`/`@verify`/`@table` -> PDF)
  wops.py                 Bidirectional arithmetic, comparisons, NewType/Assignable/Pointer/sciw ops
  wproof.py               Mitchell-Bénabou `Prop` & TLA+ formal proof checker
  wimpl.py                Multi-implementation registry, fastOverride/fastConvert & adaptive migration
  wtla.py                 Executable TLA+ trace monitor & Mini-TLC finite-state model checker
  wlint.py                Precedence, bracketing & layout linter (W001..W006 + Quick Fixes)
  wlsp.py                 Zero-dependency pure-Python JSON-RPC LSP server (stdio)
  wcodegen.py             Stage-0 Python -> C99 bootstrap codegen (bit-identical to `compiler_w/codegen_c.wh`)
  wombat.py               CLI (`--lint`, `--check-sizes`, `--check-proofs`, `--strict-proofs`, `--check-tla`,
                               `--literate`, `--tex`, `--emit-c`, `--build-c`, `--call`, `--rev`, `--trace`)
  wbuiltin.py / utility.py Bootstrap builtins, minimal evaluator & error reporting
editors/
  vscode/                 VS Code extension (TextMate grammar, auto-closing brackets, LSP client)
wlib/
  wombat.wh               Core lexical rules & AST operators (`wombat.core`)
  builtin.wh              Topos builtins (`Type`, `Prop`, `⊤`, `⊥`, `Class`, `Assignable`, `Pointer`, streams, TLA+)
  sciw.wh                 Scientific Wombat (`sciw`): Julia/Fortran operators, linalg, tensors, GA, torsors, SI units
  std/                    Self-hosting standard library
    string.wh             Strings & POSIX regex utilities (`wombat.std.string`)
    list.wh               Higher-order & persistent list operations (`wombat.std.list`)
    map.wh                Persistent `Map` & `FinSet` backed by 32-way HAMT (`wombat.std.map`)
    io.wh                 Thin OS/file/path/process/stdio `Action` boundary (`wombat.std.io`)
    math.wh               Pure `<math.h>`, bitwise, and runtime introspection primitives (`wombat.std.math`)
    json.wh               Pure Wombat4 RFC 8259 JSON parser & encoder (`wombat.std.json`)
  sciw/                   Pure-Wombat4 scientific engines (compiled natively to C99!)
    rat.wh                Exact Gaussian rationals Q[i] (`CFrac`)
    linalg.wh             Vectors, Matrices, variance-tracked Tensors, `A \ b`, `det`, `inv`
    ga.wh                 Real `Cl(p,q,r)` & exact Q[i] `ClC(p,q,r)` (`Cl11_1`, `STAC`, Witt spinors)
    torsor.wh             Affine `Point`/`Disp`, `TempC`/`Epoch`, multiplicative SI `Quantity`
    sym.wh                Exact 26D `BosonicString` oscillators, `Virasoro(c)` PBW/Verma, `A_n` roots
    oct_e7.wh             Lasenby STA-Octonions (`G2`/`SU(3)` RREF) & Baez `E7` 3-generations
    dispatch.wh / latex.wh / all.wh  Polymorphic sciw operators & live value -> LaTeX renderer
  spec/                   Formal mathematical & physics specifications (14 libraries)
    rigidity.wh           `SmallCategory`, locally small `Category`, `initialUniqueIso`
    nat.wh                Dedekind's 4-axiom `NatSpec`, arithmetic via `isEqual`, `Nat64`/`Fin`
    list.wh               Rigid `List(X)` spec, derived ops, covariant `isa` lift
    temporal.wh           TLA+ temporal specification structures & proof combinators
    approx.wh             Approximate number specs (`ApproxListOp`, `ApproxArith`, `ProbSpace`)
    linalg.wh             Vectors, Matrices, and variance-tracked rank-(p,q) Tensors
    ga.wh                 Geometric Algebra `Cl(p,q,r)` and Matrix/Tensor <-> GA bridge
    torsor.wh             Formal `Torsor(G)`, affine `Point`/`Disp`, `TempC`, `Epoch`
    units.wh              Multiplicative R_{>0}-torsor SI dimensional analysis
    lie.wh                Complexified Clifford algebras `ClC`, Lie algebras & Spin(11,1) / `Cl(11,1)`
    sm.wh                 Standard Model / Hamilton `Cl(11,1)` particle charges & Witt spinors
    symbolic.wh           26D BosonicString oscillator algebra & Virasoro L_m commutators
    octonion.wh           Lasenby STA-Octonions & `Cl(1,3)` embeddings
    e7.wh                 Baez E7 three-generation algebraic structure
examples/                 Runnable programs & live-verified Literate Wombat PDFs
  topos_and_classes.w     Small Topos (`Complex`, `⊤`/`⊥`, `Nat//[42]`) vs `Class`, `TypeCat`, `CAT`
  complex_impls.w         `Complex` as small rigid `Structure` and Cartesian/Polar `NewType`
  nat_impls.w             `NatUnary` & canonical `NatBinary`, O(log n) `🕱` add, fast converter
  list_impls.w            `ConsList`, `ArrayList`, and quotient `RopeList` with pragmas
  vect_rigidity.w         Baez Stuff/Structure/Property: coordinate-free `Vect` vs rigid `CoordVect`
  rational_and_set.w      Quotient vs reduced `Rational`; `FinSet(X)` order-independence
  nat_monoid_clean.w      Monoid proof for `(Nat, addNat, zero)` against `wlib/spec/nat.wh`
  tla_counter_and_mutex.w Executable TLA+ Bounded Counter & Peterson's 2-process Mutex (`--check-tla`)
  approx_numbers.w        `Float64` repeating `+'`/`×'`, outward-rounded `Interval`, `Dist` & `RV`
  sciw_ga_tensor_units.w  Scientific Wombat showcase: `A \ b`, `Tensor`, `VGA3`/`PGA3`, `Torsor`, SI units
  clifford11_1_witt_demo.w / .pdf   Literate demo: Witt basis & Cl(11,1) spinor charges
  clifford11_1_geometry.w / .pdf    Literate verification: Hamilton Cl(11,1) geometry & Standard Model
  clifford11_1_strings.w / .pdf     Literate verification: Hamilton 26D BosonicString & Virasoro algebra
  lasenby_sta_octonions.w / .pdf    Literate verification: Lasenby STA-Octonions in Cl(1,3)
  baez_e7_three_generations.w/.pdf  Literate verification: Baez E7 three-generation structure
  unified_sta_e7_clifford11_1.w/.pdf Literate synthesis bridging Lasenby, Baez & Hamilton
tests/                    25 unittest suites (184 tests, zero external Python dependencies)
  test_selfhost_*.py      Zero-Python C99-seed bootstrap, Stage 0->3 fixed point, frontend parity, native tools, LSP, sciw & literate PDFs
  test_codegen_c.py       C99 codegen, runtime, HAMT, TCO & optimization correctness
  test_pipeline.py / test_engine.py / test_topos_sizes.py / test_doc_snippets.py
  test_proofs.py / test_tla_checker.py / test_tla_proofs.py / test_multi_impl.py
  test_actions.py / test_memory_safety.py / test_streams.py / test_std_selfhost.py
  test_approx.py / test_sciw.py / test_lie_and_lit.py / test_clifford11_1_*.py / test_lasenby_baez_unified.py
  test_lint.py / test_lsp.py
  a/                      Minimal runnable programs
  big/natUniqueIso.w      Complete Dedekind uniqueness proof for `NatSpec`
```

## Quick Start

**Prerequisites:** A C99 compiler (`cc`) is all you need to bootstrap and run the entire native Wombat4 toolchain — compiler, static checker, linter, formal proof checker, Mini-TLC TLA+ model checker, LSP server, scientific engines, and Literate Wombat `.tex`/`.pdf` builder — with **zero Python**! Optional: `pandoc` + `typst` (or `pdflatex`) for `.pdf` output.

```bash
# Bootstrap the all-in-one native Wombat4 toolchain directly from the C99 seed (ZERO Python!)
make bootstrap
# Or manually:
#   cc -std=c99 -O2 -Iruntime bootstrap/wombat_c.c runtime/wombat_rt.c -lm -o build/wombat_seed
#   ./build/wombat_seed build-c wlib runtime compiler_w/wombat_c.w build/wombat_c
#   ./build/wombat_c emit-c wlib compiler_w/wombat_c.w build/wombat_stage3.c
#   cmp build/wombat_c.c build/wombat_stage3.c   # 0 bytes diff (bit-for-bit fixed point!)

# Use the pure native toolchain (ZERO Python!) for compilation, linting, proofs, TLA+, LSP & literate PDFs
./build/wombat_c check         wlib examples/topos_and_classes.w
./build/wombat_c lint          wlib examples/tla_counter_and_mutex.w
./build/wombat_c check-proofs  wlib examples/nat_monoid_clean.w
./build/wombat_c strict-proofs wlib wlib/spec/rigidity.wh
./build/wombat_c check-tla     wlib examples/tla_counter_and_mutex.w
./build/wombat_c lsp           wlib
./build/wombat_c literate      wlib runtime examples/clifford11_1_geometry.w /tmp/geom.pdf
./build/wombat_c build-c       wlib runtime examples/sciw_ga_tensor_units.w /tmp/sciw_demo

# Run the full test suite (184 tests, including zero-Python bootstrap, native LSP & native literate PDFs)
make test

# Refresh bootstrap/wombat_c.c at milestones after verifying the fixed point
make update-seed

# Build all specification & architecture PDFs (requires Typst)
typst compile docs/techSpec.typ docs/techSpec.pdf
typst compile docs/sciw.typ docs/sciw.pdf
typst compile docs/optimizations.typ docs/optimizations.pdf
typst compile docs/futurePlans.typ docs/futurePlans.pdf
```

## Editor / LSP Setup

`./build/wombat_c lsp wlib` is a pure-native, zero-Python LSP server (stdio JSON-RPC 2.0) providing live syntax/lint/size/proof/TLA+ diagnostics, hover parse previews (`Parsed as: (...)`), ghost-parens inlay hints, go-to-definition, quick fixes, and `\box`/`\evil` Unicode snippets (run `make bootstrap` first):

- **VS Code:** See [editors/vscode/README.md](editors/vscode/README.md) (`cd editors/vscode && npm install`). Automatically launches `build/wombat_c lsp wlib` when built.
- **Neovim (`nvim-lspconfig` / native `vim.lsp.start`):**
  ```lua
  vim.api.nvim_create_autocmd("FileType", {
    pattern = "wombat",
    callback = function()
      vim.lsp.start({ name = "wombat4", cmd = { "build/wombat_c", "lsp", "wlib" } })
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
  command = "build/wombat_c"
  args = ["lsp", "wlib"]
  ```

## AI Assistant Skill (`wombat4`)

This repository includes a cross-agent [Agent Skill](.agents/skills/wombat4/SKILL.md) (`.agents/skills/wombat4/`) teaching AI coding assistants Wombat4's exact syntax, constraint-narrowing semantics, Topos/TLA+ proofs, Scientific Wombat (`sciw.wh`), Literate PDFs (`--literate`), and common pitfalls:

- **Automatic in this repo:** Antigravity, Codex, Cursor, and Claude Code automatically discover `.agents/skills/wombat4/SKILL.md` when working inside a clone of this repository.
- **Install into another project / globally:** Copy `.agents/skills/wombat4/` into your target workspace's `.agents/skills/` (or `~/.agents/skills/` / `~/.gemini/config/skills/`), or install directly from GitHub with `npx skills add <owner>/wombat --skill wombat4`.

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
