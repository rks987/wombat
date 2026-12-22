---
name: wombat4
description: >-
  Write, debug, verify, and compile Wombat4 (.w and .wh) programs, proofs, TLA+
  specs, Scientific Wombat (sciw) calculations, and Literate Wombat PDFs. Use
  whenever authoring, editing, explaining, or reviewing Wombat4 code, custom
  operator environments, or Topos/Prop/TLA+ specifications, to avoid syntax and
  semantic misconceptions from Haskell, Rust, Python, or ML.
---

# Wombat4 Programming Skill

Wombat4 is a declarative, constraint-narrowing programming language whose pure
core is the internal (Mitchell--Bénabou) language of an **Elementary Topos**
with adhesive subtyping, bidirectional embeddings, explicit time-ordered
`Action`s, and user-defined mixfix/repeating operators.

## 1. Choose the Right Header First

Every `.w` file **must** begin with an include (except `#%` literate comment
lines, which may appear before `%/include`):

- **Strict mathematical core** (exact arithmetic, proofs, Topos/Class, TLA+):
  ```wombat
  %/include wlib/wombat.wh
  ```
  (Use the relative path from the `.w` file, e.g. `%/include ../wlib/wombat.wh`
  from `examples/`.)
- **Scientific Wombat** (Julia/Fortran ergonomics, `Float64` `+`/`*`, Matrices,
  Tensors, Geometric Algebra `Cl(p,q,r)`, Torsors, SI Units, exact `ClC`/`Cl11_1`,
  `BosonicString`/`Virasoro`, STA-Octonions, $E_7$):
  ```wombat
  %/include wlib/sciw.wh
  ```

## 2. Core Syntax & Mental Model

1. **Declarations use backticks:**
   - `` `x = expr; `` binds a new identifier `x` in the current scope.
   - `` ``x `` introduces a free/pattern variable (e.g. type parameter `` `Torsor(``G:Group) ``).
   - No `let`, `var`, `def`, or `fn` keywords.
2. **Everything is a declarative constraint / type-lattice narrowing:**
   - Writing `` `x = 5; `` or `x = 5` narrows `x` to `Nat//[5]`. Re-binding the
     same identifier in the same scope *intersects* its constraints (failing if
     incompatible!).
   - Statements are separated by `;`; the last expression in a block or file is
     its result value.
3. **Closures & implicit `$`:**
   - `{ : body }` is a closure taking implicit parameter `$` (`$in` / `$out`).
   - Typed closure: `` { Nat`n =>> Nat : ... } `` or `{ Nat =>> Nat : ... }`.
   - Tuple destructuring inside a closure: `` { : (`a, `b) = $; a + b } ``.
   - Calling a procedure uses juxtaposition/space `f(x)` or `f x` — they are
     the **same** operator `[" "]` (`2+3` and `2 + 3` are identical).
4. **No `if`/`else` — use guarded combine (`+`) and fallback (`~`):**
   - `=` is **fail-or-left** unification/equality (`(x = 0)` succeeds and returns
     `0` if `x` unifies with `0`, otherwise fails the branch!).
   - Combine (`+`) and fallback (`~`) combine **closures/procedures** (`{ : ... } + { : ... }`),
     *not* bare parenthesized expressions! Each branch runs in its own forked scope:
     with `+`, if one branch fails, the surviving branch wins (and if both succeed,
     their outputs must agree); with `~`, the right closure runs only if the left fails.
   ```wombat
   `fact =
     { Nat =>> Nat : $ = 0; 1 } ~
     { Nat =>> Nat : `n = $; n × fact(n - 1) };
   ```
   Or with commutative combine (`+`) over disjoint guards:
   ```wombat
   `signName =
     { : `v = $; v = 1; "pos" } +
     { : `v = $; v = 0; "zero" };
   ```
5. **Three distinct comparison operator families:**
   - **Fail-or-left** (control flow / guards): `=`, `≠`, `<`, `<=`, `>`, `>=`
   - **Boolean (`Bool`)**: `==`, `=?`, `≠?`, `<?`, `<=?`, `>?`, `>=?`
   - **Proposition (`Prop`)**: `=%`, `≠%`, `<%`, `<=%`, `>%`, `>=%`
   - Note: Wombat has **no** `&`/`&&`/`||` Boolean operators — use `allTrue([c1, c2])`
     (in `sciw.wh`) or `And%`/`Or%` (in `Prop`).

## 3. Arrow Kinds, Types, Structures & References

- **Arrow kinds (never write `->` for function types! `->` is `namedValue`):**
  - `=>` partial procedure | `=>>` total procedure
  - `<=>>` bidirectional embedding (invertible via `.rev` or `⁻¹`) | `<<=>>` isomorphism
  - `~>` partial `Action` | `~>>` total `Action` (time-ordered, may use `:=` / `new`)
  - `🕱=>`, `🕱=>>`, `🕱~>`, `🕱~>>` unchecked ("evil") fast overrides requiring a proof obligation
- **Subtyping & refinements:**
  - `Nat isa Int isa Rational isa Real`; `Empty` is bottom, `Any` is top.
  - Subtypes/refinements: `Nat // { : $ > 0 }` or singleton `Nat//[42]`.
  - Tuple type product: `A * B` (preserved even in `sciw.wh` when operands are types!).
- **Structures & instances:**
  - Definition: `` `Complex = < : `re : Real; `im : Real; >; ``
  - Value instantiation: `` `i = @<Complex : re = 0; im = 1;>; ``
  - Anonymous record value: `` `rec = @< : `a = 1; `b = 2; >; ``
- **Mutable references (`Assignable` vs `Pointer`) & 4 lifetimes:**
  - `Assignable(X)` **convertsTo** `X` (auto-dereferences in value position; Algol-68 style). `Assignable(Assignable(X))` is **forbidden**; use `Assignable(Pointer(X))` or `Pointer(Pointer(X))`.
  - `Pointer(X)` does **not** auto-dereference — use `.get` / `.set(v)` / `.asAssignable` / `.asPointer` / `.isAlive` / `.lifetime`.
  - Four lifetimes (no borrow checker):
    - `new(T, init)` / `new T init` + `delete(p)` + `isAlive(p)` (generational heap handles; safe UAF/double-delete failure; transactional rollback on `~`).
    - `local(T, init)` / `local T init` (lexical block-scoped; non-escaping; auto-freed at block exit).
    - `static(T, init)` / `static T init` (program lifetime; cannot be deleted).
    - `` withRegion { `r : `a = r.new(Pointer(Nat), 1); ... } `` (scoped arena allowing cyclic/aliased `Pointer` graphs inside `r`, non-escaping, bulk-freed at exit).
  - **Local effect encapsulation (`~>>` $\to$ `=>>`):** A closure whose only stateful operations use fresh `local` / `withRegion` slots (touching zero outer mutable refs, `static`, `new`, `delete`, or external actions) automatically promotes `~>>` to pure `=>>` (and `~>` to `=>`) with an isolated private `TimeOrder`!
- **Lists & Lazy Streams (`Stream` / `ActionStream`, `yield`, `for`):**
  - Lists: `[1, 2, 3]`, cons `[h | t]` (works backwards too!), `.length`, `.at(i)`.
  - Pure lazy streams (`Stream(X) = Unit => X * Stream(X)`): `` `s = {' Nat : yield(1); yield(2) }; `` (must be **pure** and **total / unable to fail**; use `yieldFrom(s2)` for tail-optimized delegation, `take(n, s)` / `takeStream(n, s)` for infinite streams, `.next` / `s()` / `.isEmpty` / `.toList`).
  - Side-effectful streams (`ActionStream(X)`, with `Stream(X) isa ActionStream(X)`): start with `{~'` instead of `{'`, e.g. `` `ticks = {~' Nat : c +:= 1; yield(c.get) }; `` (still must be **unable to fail**; clean exit ends the stream, whereas runtime errors propagate!).
  - Consuming streams or lists: `` for `x in s do ... od `` (lazy inside `{'`/`{~'`, `TimeOrder`-sequenced for actions, returns `List` of results).
  - In `sciw.wh`: `map(f, xs)`, `filter(pred, xs)`, `sum(xs)`, `allTrue(xs)`,
    `range(n)`, `concat(a, b)`.

## 4. Top 10 AI Misconceptions (Don't vs. Do)

| Mistake | Why It Fails | Write Instead |
|---|---|---|
| `let x = 5` / `x = 5` (first use) | Missing backtick declaration | `` `x = 5; `` |
| `Nat -> Nat` | `->` is `namedValue`, not function arrow | `Nat =>> Nat` |
| `if x == 0 then 1 else 2` | No `if/then/else`; `+`/`~` combine closures | `` ({ : `v = $; v = 0; 1 } ~ { : 2 })(x) `` |
| `a == 1 & b == 2` | `&` is not a token | `allTrue([a == 1, b == 2])` (or `And%` in `Prop`) |
| `0.1 + 0.2` in `wombat.wh` | `Float64` is non-associative, has no exact `+` | `0.1 +' 0.2` in `wombat.wh`, or use `sciw.wh` |
| `` `e1 = ... `` / `` `s = ... `` in `sciw.wh` | `sciw.wh` binds `e1..e3`, `m`, `kg`, `s`, `Hz` | Use distinct names (`g1..g12`, `dp`, `H_z`) |
| `a * b` in `wombat.wh` | `*` is tuple type product in `wombat.wh` | `a × b` in `wombat.wh`, or `a * b` in `sciw.wh` |
| `Point([1,2]) + Point([3,4])` | Points are an affine `Torsor`, not vectors | `P2 - P1` (`Disp`), `P1 + d` (`Point`), `lerp` |
| `a < b && b < c` | Comparisons are repeating chains natively | `a < b < c` (fail) or `a <? b <? c` (`Bool`) |
| Writing code without running CLI | Parser precedence / narrowing bugs go unseen | Always run `./build/wombat_c check wlib ...`! |
| Putting `@⊥` in a non-final `~` branch | `@⊥` fails the branch and silently falls through to the next branch! | Put `@⊥` only in the **final** branch of `~`, or return a `Bool` and guard after `~` |
| `local List(T) fn(x)` | Space/juxtaposition is left-associative (`(List(T) fn)(x)`) | Always write `local(List(T), fn(x))` when initializing with a call or `.field` |
| Calling `emptyMap(unit)` / `m.keys()` | `emptyMap`, `emptyFinSet`, and `m.keys` are **values/properties**, not functions | Write `emptyMap`, `emptyFinSet`, and `m.keys` |
| Non-descending recursion in `=>>` | `=>>` is mechanically checked for structural descent (`totality.wh`) | Descend structurally on a parameter (or lexicographic pair), or use partial arrow `=>` |
| `3 - 5` in a `Nat` context | `Nat` has partial `subNat` combining with `Int`'s `-` (`-2 : Int`) | Use `Int` when negative values are expected; in `Nat` contexts `3 - 5` fails cleanly |
| Impure action inside `parMap`/`parFold` | Fork-join combinators statically forbid un-encapsulated `~>>` / I/O | Pass pure `=>>` or locally-encapsulated `~>>` (only touching private `local` slots) |

## 5. Mandatory Verification Workflow

Always validate any Wombat4 file you create or edit before presenting it (if `build/wombat_c` is not built yet, run `make bootstrap` — pure C99 seed, zero Python). Pass `-I <ext_wlib>` for external packages such as `../wombat-sciw/wlib`:

```bash
# 0. Bootstrap the native self-hosted compiler (zero Python; C99 seed -> Stage 2)
make bootstrap

# 1. Static check (types, Topos/Class sizes, memory, streams, totality, parallel purity, effect promotion)
./build/wombat_c check wlib path/to/file.w

# 2. Run precedence/bracketing linter (W001..W006)
./build/wombat_c lint wlib path/to/file.w

# 3. Check Prop proofs (use strict-proofs to forbid $TBS holes)
./build/wombat_c check-proofs wlib path/to/file.w
./build/wombat_c strict-proofs wlib path/to/file.w

# 4. Run Mini-TLC TLA+ temporal model checker (for TlaSpec files)
./build/wombat_c check-tla wlib path/to/file.w

# 5. Verify LAWS.wh / PROOF.w contracts (anti-weakening, zero user $TBS holes, Mini-TLC)
./build/wombat_c verify-laws wlib path/to/laws_dir

# 6. Compile to a native C99 executable and run it
./build/wombat_c build-c wlib runtime path/to/file.w /tmp/prog && /tmp/prog

# 7. Build a live-verified Literate Wombat PDF (pass -I ../wombat-sciw/wlib for sciw papers)
./build/wombat_c literate wlib runtime path/to/file.w path/to/file.pdf

# 8. Start the native stdio JSON-RPC 2.0 LSP server
./build/wombat_c lsp wlib
```

## 6. Deeper References (Load Only When Needed)

- **Scientific Wombat, Tensors, Geometric Algebra, Exact `ClC`/Lie/Spinors,
  `BosonicString`/`Virasoro`, STA-Octonions, $E_7$, and Literate `--literate`:**
  see [references/sciw_and_physics.md](./references/sciw_and_physics.md)
- **Topos `Prop` Proofs, `$TBS`, `Action`/`TimeOrder`, and TLA+ Model Checking:**
  see [references/proofs_and_tla.md](./references/proofs_and_tla.md)
- **User-Defined Mixfix/Repeating Operators & Custom `.wh` Environments:**
  see [references/operators_and_envs.md](./references/operators_and_envs.md)
