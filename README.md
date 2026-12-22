# Wombat4

**Wombat4** is a general-purpose programming language unifying practical software engineering with formal mathematics. Its pure core is the internal language (Mitchell–Bénabou language) of an **Elementary Topos** with adhesive subtyping and a Kelly/Lawvere hierarchy of **Types**, **Propositions**, **Classes**, and **Structures** — while hiding all of that foundational machinery from ordinary programmers.

> **Read the PDFs directly on GitHub:**
> [Technical Specification (`techSpec.pdf`)](docs/techSpec.pdf) ·
> [Principled Optimizations (`optimizations.pdf`)](docs/optimizations.pdf) ·
> [Future Plans (`futurePlans.pdf`)](docs/futurePlans.pdf)
>
> *Scientific Wombat (`sciw`, Geometric Algebra, Tensors, Torsors/SI Units, and the 6 live-verified physics papers) lives in the companion repository `wombat-sciw` (linked via `-I ../wombat-sciw/wlib`).*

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
- **Self-hosted native C99 toolchain (`compiler_w/` + `runtime/`):** Wombat4 compiles itself — including the lexer (with `-I <dir>` external library search paths), dynamic mixfix parser, static checker (mugen universes, memory safety, streams, local effect encapsulation, mechanical structural-descent `=>>` totality, and parallel purity), precedence/bracketing linter (`lint`), Mitchell–Bénabou & TLA+ formal proof checker (`check-proofs`/`strict-proofs`), Mini-TLC finite-state TLA+ model checker (`check-tla`), law-guarded contract verifier (`verify-laws` for `LAWS.wh`/`PROOF.w`), JSON-RPC 2.0 Language Server (`lsp`), Literate Wombat PDF generator (`tex`/`literate`), and C99 codegen (`emit-c`/`build-c`) — into a single portable `-Wall -Wextra -Werror`-clean C99 binary (`build/wombat_c`) bootstrapped directly from `bootstrap/wombat_c.c` with **zero Python required**, achieving a verified **Stage 2 == Stage 3 bit-for-bit fixed point** backed by thread-local 9-class slabs with 24-bit RC headers, Perceus in-place reuse, and structured binary fork-join parallelism (`parMap`, `parFold`, `parBoth`, `parRangeMap`).

## Repository Layout

```text
docs/
  techSpec.typ / .pdf     Unified Wombat4 Technical Specification (Topos core, TLA+,
                          Streams, Four-Tier Memory Safety, Nat partial subtraction)
  optimizations.typ/.pdf  Principled, sound compiler & runtime optimization architecture
  futurePlans.typ / .pdf  Long-term architecture, verification & post-self-hosting roadmap
compiler_w/               Self-hosted Wombat4 native toolchain (Stage 2 == Stage 3 fixed point, zero Python)
  ast.wh                  Algebraic AST (`DisjointUnion` + `Structure`), source spans & universe-aware printer
  lexer.wh                Self-hosted Wombat4 lexer (`%/include`, `%^import`, `-I` search paths, dynamic operators)
  operator.wh             Dynamic mixfix/repeating/choice operator table (`%^operator`, `%^overrideOperator`)
  parser.wh               Self-hosted dynamic mixfix operator-precedence parser (100% AST parity + span tracking)
  totality.wh             Mechanical structural-descent totality checker for `=>>` (single/lex/mutual/Euclidean)
  typecheck.wh            Self-hosted static checker (mugen universes, memory, streams, effect promotion, parallel purity)
  lint.wh                 Self-hosted precedence, bracketing & layout linter (W001..W006 + Quick Fixes)
  proof_core.wh           Self-hosted Mitchell–Bénabou term/formula normalization, substitution & alpha/eta equality
  proof.wh                Self-hosted formal `Prop` & TLA+ proof checker (`$TBS` hole tracking, strict mode)
  tla.wh                  Self-hosted Mini-TLC finite-state TLA+ model checker (BFS, Tarjan SCC, WF%/SF% fairness)
  laws.wh                 Law-guarded contract verifier (`verify-laws` for `LAWS.wh` / `PROOF.w`)
  lsp.wh                  Self-hosted JSON-RPC 2.0 Language Server Protocol (stdio: diagnostics, hover, goto-def, inlay hints)
  lit.wh                  Self-hosted Literate Wombat (`#%` LaTeX + live `@eval`/`@verify`/`@table` -> `.tex` & `.pdf`)
  codegen_c.wh            Self-hosted Wombat4 -> C99 codegen (Perceus `*_uniq` reuse, inline `~`/`for`, direct methods, TCO)
  wombat_c.w              All-in-one native CLI (`check`, `lint`, `check-proofs`, `strict-proofs`, `check-tla`, `verify-laws`, `lsp`, `tex`, `literate`, `emit-c`, `build-c`)
  lex_cli.w / parse_cli.w Standalone native lexer & parser CLIs
bootstrap/
  wombat_c.c              Checked-in portable C99 bootstrap seed (compile with `cc`, zero Python!)
Makefile                  `make bootstrap`, `make update-seed`, `make test`, `make test-quick`
runtime/
  wombat_rt.h / .c        Zero-UB C99 runtime (9-class TLS slabs + 24-bit RC, Perceus in-place reuse,
                          32-way HAMT `Map`/`FinSet`, binary fork-join `parMap`/`parFold`/`parBoth`,
                          TLS generational refs & `TimeOrder` undo log, lazy streams, thin OS I/O)
.agents/skills/wombat4/   Cross-agent AI programming skill (`SKILL.md` + `references/`)
editors/
  vscode/                 VS Code extension (TextMate grammar, auto-closing brackets, native `wombat_c lsp` client)
wlib/
  wombat.wh               Core lexical rules & AST operators (`wombat.core`)
  builtin.wh              Topos builtins (`Type`, `Prop`, `⊤`, `⊥`, `Class`, `subNat`, `Assignable`, `Pointer`, streams, TLA+)
  std/                    Self-hosting standard library (`string`, `list` + `par*`, `map`, `io`, `math`, `json`)
  spec/                   Core formal specifications (`rigidity`, `nat`, `list`, `temporal`, `approx`)
examples/                 Runnable core programs, `laws_demo/` contract example & `literate_demo.w`
tests/                    Pure zero-Python native test suite (`make test` / `make test-quick`)
  run_tests.sh            End-to-end native runner (11 sections)
  native/test_slab_rc.c   C99 runtime verification (TLS slabs, 24-bit RC, Perceus reuse, 4-thread isolation)
  native/test_runtime.w   Native Wombat4 runtime/TCO/memory/streams/HAMT/Perceus/fork-join/Nat-sub checks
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

# Run the full zero-Python native test suite (bootstrap, runtime, check, lint, proofs, TLA+, LSP, sciw & all 6 literate PDFs)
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
