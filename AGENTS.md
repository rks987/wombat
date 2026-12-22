# Wombat4 Core Repository — Agent Handoff & Context

This repository (`/home/rks/sw/wombat`) contains the **core Wombat4 programming language, self-hosted native C99 compiler, C99 runtime, verification toolchain, and standard library** — 100% zero-Python.

> **Companion repository:** Scientific Wombat (`wlib/sciw/`, matrices/tensors/GA/torsors/SI units, and the 6 live-verified Clifford(11,1)/Lasenby/Baez/unified physics papers) lives in `/home/rks/sw/wombat-sciw` and compiles against this repo using `./build/wombat_c -I ../wombat-sciw/wlib ...`.
>
> **Historical archive:** The final working legacy Python implementation is archived outside git at `/home/rks/sw/pywombat`.

---

## Current Architecture & Status

### Build, Bootstrap & Tests (Zero Python)
- `make bootstrap` compiles `bootstrap/wombat_c.c` + `runtime/wombat_rt.c` (`-std=c99 -O2 -Wall -Wextra -Werror -pthread`) → `build/wombat_seed` → `build/wombat_c` → Stage 3 fixed-point check (`Stage 2 == Stage 3` bit-for-bit).
- `make update-seed` refreshes `bootstrap/wombat_c.c` after modifying `compiler_w/` (always verify a 3-stage fixed point when changing `compiler_w/`!).
- `make test` runs all 11 sections of `tests/run_tests.sh` (**58/58 checks**, ~66s).
- `make test-quick` skips PDF generation (~60s; useful on machines without `pdflatex`, e.g., macOS).
- Verified clean under both **Linux GCC** and **Clang / macOS ARM64 (M1)** (`_DARWIN_C_SOURCE`, `(void)g_var;`, 8 MB worker pthread stacks, top-level & codomain self-TCO passing under `ulimit -s 512`).

### Self-Hosted Compiler (`compiler_w/`)
- `ast.wh`, `lexer.wh` (supports repeatable `-I <dir>` include/import paths), `operator.wh`, `parser.wh`
- `totality.wh` (**Stage B2**): mechanical structural-descent totality checker for `=>>` (single-arg, 2-arg lexicographic e.g. Ackermann, constructor/field/list descent, Euclidean `intMod`, bounded upward induction, direct mutual recursion cycles; general recursion uses `=>`).
- `typecheck.wh`: mugen Topos/Class universe solver, 4-tier memory safety (`Assignable(Assignable)` ban, local escape), pure/action stream checks, local effect encapsulation (`~>>` → `=>>`), parallel purity checks (`parMap`/`parFold`/`parBoth`/`parRangeMap`).
- `lint.wh`: precedence/bracketing/layout linter (`W001..W006`) + quick fixes.
- `proof_core.wh`, `proof.wh`: Mitchell–Bénabou `Prop` + TLA+ proof checker (`$TBS` hole tracking, strict mode).
- `tla.wh`: Mini-TLC finite-state TLA+ model checker (BFS, Tarjan SCC, `WF%`/`SF%` fairness, stem+lasso counterexamples).
- `laws.wh` (**Stage B1**): `LAWS.wh` / `PROOF.w` contract gate (`verify-laws`) — parses `LAWS.wh` independently to block missing/weakened `Prop` & TLA+ laws and user `$TBS` holes.
- `lsp.wh`: native stdio JSON-RPC 2.0 LSP server (`editors/vscode/` launches `build/wombat_c lsp wlib`).
- `lit.wh`: Literate Wombat (`#%` LaTeX + live `@eval`/`@verify`/`@table` → `.tex`/`.pdf`); standalone on core files and auto-detects `sciw/latex.wh` when `-I` provides `wombat-sciw/wlib`.
- `codegen_c.wh`: Wombat4 → C99 emitter with selective hotness / confined-local Perceus `*_uniq` in-place reuse (**Stage B4**, 99 sites inside `bootstrap/wombat_c.c` itself), top-level + codomain self-TCO (`goto _w_tco;`), `Nat` boundary guards (`w_assert_nat`), inline `~` & `for`, direct methods, and sciw DCE.
- `wombat_c.w`: unified native CLI.

### Zero-UB C99 Runtime (`runtime/wombat_rt.{h,c}`)
- **Stage B3:** 9-class thread-local 64 KB slab + O(1) freelist allocator with 64-bit packed `WObjHdr` (24-bit RC, `HOT`/`SLAB`/`FREED`/`PINNED`/`BORROWED_DATA` flags, size class, `WObjKind`, 16-bit `owner_tid`), pinned static singletons, exact HAMT/`WListBuf` RC sharing.
- **Stage B4:** Perceus in-place reuse fast paths (`w_list_append_uniq`, `w_list_set_at_uniq`, `w_map_put_uniq`, `w_map_remove_uniq`, `w_finset_add_uniq`, `w_finset_remove_uniq`, `w_variant_new_reuse`) guarded by `g_tx_depth == 0 && w_val_is_unique(...)`.
- **Stage B5:** `W_TLS` per-thread owner/slot/undo frame state + atomic cross-thread RC + structured contention-free binary fork-join (`w_par_map`, `w_par_fold`, `w_par_both`, `w_par_range_map`, 8 MB worker stacks, `WOMBAT_THREADS` env override).
- Partial `Nat` subtraction (`subNat` / `w_sub_nat`) combining with `Int`'s `-` so `3 - 5` yields `-2 : Int` and fails cleanly in any `Nat` context via `w_assert_nat`.

### Key Docs & Skill
- `docs/techSpec.{typ,pdf}`, `docs/optimizations.{typ,pdf}`, `docs/futurePlans.{typ,pdf}` (recompile PDFs via `typst compile` whenever editing `.typ`).
- `.agents/skills/wombat4/SKILL.md` — always follow its Wombat4 syntax conventions (e.g., `==`/`<?`/`>?` for `Bool` vs failing `=`/`<`/`>`, `local(Type, compoundInit)` parentheses, `bitShr(n, 1)` for integer halving).

### Natural Next Directions for Core Wombat4
- Separate compilation & binary `.wi` module interfaces (avoiding recompiling all 150K lines of `wombat_c.c` on every edit, and removing the remaining `SCIW_GLOBAL_ALIASES` table from `codegen_c.wh`).
- GPU / CUDA / Metal backend target for Stage B5 fork-join numeric kernels (`parMap`/`parRangeMap` over flat arrays; user has cloud GPU access for testing).
- Built-in linear arithmetic (`omega`) / SMT discharge for `Prop` & bounds erasure, and full compiler-emitted `w_rc_dec` for non-confined pure values.
- Publishing `wombat` (v0.2+) and sharing with CSIRO / external contributors.
