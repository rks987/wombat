# Wombat4 Incompatibilities, Omissions, and Open Items

Audit of inconsistencies and missing definitions across the docs (`docs/wombat.typ`, `docs/techSpec.typ`, `docs/notes*.txt`, `docs/conversion.txt`, `docs/proofs.txt`), headers (`wlib/wombat.wh`, `wlib/builtin.wh`), parser (`src/`), and tests (`tests/big/*.w`), compared against the canonical Wombat4 design in [wombat-ai-guide.md](file:///home/rks/sw/wombat/docs/wombat-ai-guide.md).

---

## 1. Document-to-Document Incompatibilities

| Topic | Canonical Decision | Conflicting / Stale Locations |
| :--- | :--- | :--- |
| Special `$` identifiers vs dunders & `` `$ `` | Use `$in` (or `$`), `$out`, `$self`, `$base`, `$spec`, `$TypeOf`, `$builtin.*` (from `docs/notes6.txt`). Retire `` `$ `` and `__dunder__`. | `wombat.typ` L98 (`` `$ ``); `techSpec.typ` L108, L133 (`__self__`), L150 (`__specification__`); `builtin.wh` L228, L263 (`__base__`), L165 (`$TypeOf`), L266/L277 (`Typeof`); `notes3.txt` L33 (`TypeOf`); `wombat.wh` L33 (`` `$ ``). |
| New type definitions & specs | `NewType < : ... >` with `$self` and `T.$spec`, plus `T implementedBy ...` (spec instance or quotient tuple). Retire `definedBy` and prefix `^T`. | `techSpec.typ` L138 (`ImplementedBy` capitalised), L195–210 (unclosed code block using `` `Nat:Type definedBy < ... > ``); `builtin.wh` L206, L242 (`definedBy` / `DefinedBy`), L223 (`^Nat`). |
| Interfaces / Traits | `Behaviour` / `conformsTo` are retired. Use pure Structure types with `$base = `T:Type` attached via `NewType < T.$spec : ... >` + `isEqual` (e.g. `.addMonoid`, `.mulMonoid`). | `wombat.typ` L335–338, L391, L572, L598–600 (still uses `Behaviour` / `conformsTo`); `builtin.wh` L242, L264–285 (uses `NatWithAdd:Type DefinedBy = <Nat:...>` and `ConformsToMonoid.add`); `notes5.txt` L94 (puts non-structure `Nat` directly inside `< Nat : ... >`). |
| Branching / Pattern matching | Use `x | (f + g)` (order-independent combine) and `x | (f ~ g)` (ordered fallback). Retire `case` / `firstCase` / `totalCase` and `if ... then ... else ... fi`. | `wombat.typ` L9, L407, L419, L530 (`if ... then ... else ... fi`); `builtin.wh` L60–63, L71–77, L215, L244 (`case`, `firstCase`, `totalCase`, marked `FIXME`); `NatMonoid.w` L58 (`if ... then ... else`). |
| Success-targeting operator | Prefix `|` (low precedence, up to `;`). Retire older prefix `^` and infix `^=`. | Previous `todo.md` (referenced `^` and `^=` from old notes); `wombat.typ` L43 has prefix `|`, but no declaration exists in `wlib/`. |
| `convertsTo` casing, symmetry typo & intersection rule | Lowercase `convertsTo` (`ConvertsTo%` Prop); reflexive and transitive (**not** symmetric); unified conversion rule from `conversion.txt`; allowed whenever diamonds agree (`proofs.txt`). | `wombat.typ` L432, L439 (`ConvertsTo` capitalised), L446 erroneously says *"symmetric and transitive, forming a partial order"*; `wombat.typ` L293–295 & L425–430 only describe `Intersection(X,Y)` rather than `conversion.txt`'s `Intersection(X, ConvertsToY)`; `builtin.wh` L195 enforces empty-intersection restriction `Not%(_:% Intersection[X,Y])`. |
| Multiplication `*` vs `×` | `*` is the repeating, non-associative tuple-type product on types (library may overload `*` on lists of operands without assuming associativity for types); `×` is binary algebraic multiplication via `.mulMonoid.op`. | `techSpec.typ` L141 (`x.n * y.d =% y.n * x.d`) and `wombat.typ` L405 (`n*factorial(m)`) use `*` for integer/nat multiplication. |
| Spelling / casing of core names | `Int`, `MultiSet`, `Decidable`, `implementedBy`. | `techSpec.typ` L134–145 (`Integer`), L138 (`ImplementedBy`), L203 (`Decideable`); `wombat.typ` L437 (`Multiset`); `builtin.wh` L67, L90, L214 (`Decideable`), L222 (`IsDistinguihable` typo); `notes3.txt` L16 (`Decideable`). |
| `Rel% : X*Y <=>> Prop` vs direct Prop equality | Indexed types/Props know their indices (`<=>>`). | `techSpec.typ` L141 equates `Rel%(x,y) = (x.n * y.d =% y.n * x.d)` directly to an equality `Prop` on `Int` whose indices `(x.n*y.d, y.n*x.d)` differ from `(x,y)` — needs clarification/mechanism for defining a new indexed `Prop` whose truth matches an expression without losing its `(x,y)` indices. |
| Identifier `%`/`?` vs `'` ordering | `%`/`?` comes **before** trailing primes `'` (`Eq%'`). | `techSpec.typ` L41–42 matches canonical, but `wombat.wh` L11–13 puts `'` before `%`/`?` (`Eq'%`). |
| `techSpec.typ` trailing formatting bug | Clean Typst markup. | `techSpec.typ` L189–211 has an unclosed `` ``` `` code fence containing a copy-pasted `Nat` `definedBy` block from `builtin.wh`. |

---

## 2. Header (`wlib/`) Bugs & Structural Mismatches

### `wlib/wombat.wh`
- **Lexing `$`-prefixed specials** (L9): Only `\$builtin` is lexed as an `Identifier`; general `$`-identifiers (`$in`, `$out`, `$self`, `$base`, `$spec`, `$TypeOf`) are not matched.
- **Identifier regex order** (L11–13): `'*[%?]?` puts primes before `%`/`?` (should be `[%?]? '*`).
- **`NewFreeIdentifier` regex** (L13): Omits `_` and allows starting with digits `[a-zA-Z0-9...]`, inconsistent with `Identifier` and `NewIdentifier`.
- **`ClosureResult`** (L33): Still bound to `` "`$" `` instead of `$out` (and `$in` is not an alias for `ClosureArg`).
- **`Closure` arrows** (L35): Missing evil arrows (`🕱=>`, `🕱=>>`, `🕱~>`, `🕱~>>`).
- **`StructureType`** (L39): Declared as `["<"] () [">"]` without the mandatory `:` suboperator (should support `< : body >` and `< parent : body >`).
- **Prefix `|` (success targeting)** not declared.

### `wlib/builtin.wh`
- **Duplicate `:%` operator with conflicting precedences**: L24 `(18) [":%"] (9)` vs L143 `(90) [":%"] (9)` (canonical: `(18, 9)` matching `:` and `:?`).
- **Colon-less structure**: L67 (`< `decideWitness ... >`) omits the leading `:`; L90 (`<Decideable(...):`) is unclosed (`>` missing!).
- **Extra `:` typo inside closure**: L218 (`{:$=(succ`xx,succ`yy): decideBool(xx,yy)}`) uses `:` instead of `;`.
- **Syntax typos in L242–285**:
  - L222: `IsDistinguihable` typo (missing `s`).
  - L242: `` `NatWithAdd:Type DefinedBy = <Nat: `` (extra `=`, capitalised `DefinedBy`, non-structure parent `Nat`).
  - L248–252: references undefined `op` (L249) and `twoSidedUnitAddNat` (L252; defined as `twoSidedUnit` on L250).
  - L272, L275: period instead of comma in `add(mul(x,y).mul(x,z))`.
  - L277: period instead of comma in `(``x.``y)`, and uses `Typeof` instead of `$TypeOf`.
- **Obsolete constructs**: L60–63 (`case`, `firstCase`, `totalCase`, marked `FIXME`), L71–77 & L174 (`firstCase`/`case` instead of `|` + `+`/`~`), L195 (`convertsTo` empty-intersection restriction), L206–253 (`definedBy` / `^Nat` / `ConformsToMonoid`).
- **Comment typos**: L221 `; creates a ...` missing `#` comment marker!

---

## 3. Omissions in `wlib/` (Undefined Operators, Types, Methods)

### Missing Operators
| Operator | Kind | Role |
| :--- | :--- | :--- |
| `~` | Infix | Ordered fallback procedure combine (`x | (f ~ g)`) |
| `|` | Prefix | Force success targeting (low precedence, up to `;`) |
| `~>`, `~>>` | Infix (type) | Partial / total Action type constructors (in `wombat.wh` closures, missing in `builtin.wh` L27–30) |
| `🕱=>`, `🕱=>>`, `🕱~>`, `🕱~>>` | Infix (type & closure) | Evil procedure / action arrows |
| `⁻¹` | Postfix | Embedding reverse (`f⁻¹`, equivalent to `f.rev`) |
| `==` | Infix | Alias for `=?` |
| `≠`, `≠?`, `≠%`, `@≠%` | Infix | Inequality 4-way family |
| `@:%` | Infix | Type-membership `Prop` witness |
| `in`, `in?`, `in%`, `@in%` | Infix | Set membership 4-way family (`in%` is already used in `builtin.wh` L189!) |
| `∪`, `∩`, `⋃`, `⋂`, `∅` | Infix / Prefix / Value | Lattice `Union` / `Intersection` / empty set symbols |
| `NewType`, `implementedBy`, `isEqual` | Prefix / Infix | Canonical type creation, model attachment, and type isomorphism |
| `∃!%` | Prefix | Unique existential quantifier |
| `/`, `^` | Infix | Division (to `Rational`), exponentiation |
| `@∀%`, `@∃%`, `@∃!%` | Prefix (or `@` + prefix) | Confirm parser allows `@` applied directly to `∀%`/`∃%` without parens |

### Missing Core Types
- `Bool` (`Bool.true`, `Bool.false`) — used in `builtin.wh` L25, L69, L72, L216 without declaration!
- `Nat` (canonical `NewType` version), `Int`, `Rational`, `Real`, `String`
- `MultiSet`, `Vector`
- `TimeOrder`, `Assignable`
- `StructureType` (used in `notes5.txt` L15)

### Missing Standard Functions, Methods & Proof Combinators
- **Proof API**: `toForAll%` (isomorphism `(X`x=>>P(x)) <<=>> ∀% P`), `.at(...)` (on `∀%` witnesses), `toExists%`, `.pickOne` (on `∃%`), `∃!%` (derived definition) + `.pickIt`, symmetric `toOr` (both disjuncts) + `.elim(f, g)` (on `Or%` into `Prop`), `contradict : (P * Not% P) =>> Empty`, `.given(...)` (on `Implies%`), `.left` / `.right` (on `And%` / `Iff%`), `assert` (used in `NatMonoid.w`).
- **Subset type properties (`S = T // P`)**: `S.witness : S`x =>> P(x)`, `S.from : (T`x * P(x)) =>> S`.
- **Equality witness combinators (`Eq%(T)(x, y)`)**: `.sym`, `.trans(...)`, `.bothSides(...)`, `.subst(P, px)`.
- **Embedding properties**: `.to`, `.rev`, `.injective` on `<=>>` / `<<=>>`.
- **Procedure monoid**: `combine` / `.addMonoid` instance for procedures (and `.addMonoid` / `.mulMonoid` interface definitions replacing `ConformsToMonoid`).
- **Standard library helpers**: `map`, `.len`, `debug.log`.

---

## 4. Parser / Compiler (`src/`) Issues & FIXMEs

- **Stray `breakpoint()` calls**: `src/lexer.py` L78, `src/wast.py` L119, `src/compiler.py` L669.
- **Unimplemented directives**: `import`, `package`, `export` in `src/compiler.py` L67–72 raise `Exception`.
- **`Pragma` tokens discarded**: `src/compiler.py` L125 & L283 silently drop `{% ... %}` pragmas instead of attaching them to AST nodes.
- **AI-introduced parser hacks flagged by author (`FIXME`)**:
  - `src/compiler.py` L88–98 (`opFunAst` special-casing `Semicolon`),
  - `src/compiler.py` L168 (`ScopeTracker` design),
  - `src/compiler.py` L211–246 (commented-out `.rstrip("'")` slop; note `getMatchingOpInfos` L132 and `getSubops` L428, L458 still call `.rstrip("'")`!),
  - `src/compiler.py` L253–280 (`is_in_structure_type`, `is_id_param_slot` hacks),
  - `src/compiler.py` L291–296 (comma-splitting hack on `OperatorOnly`),
  - `src/compiler.py` L615–619 (AST construction needs cleanup to coordinate cleanly with `wombat.wh` and `wast.py`).
- **`AstEqual` unimplemented**: `src/wast.py` L305–306 is `pass`, yet `AstClosure.__init__` (L122) instantiates `AstEqual(AstTuple(...))`.
- **`AstNewFreeIdentifier.__str__`** (`src/wast.py` L253) prints `` `_name `` instead of `` ``name ``.

---

## 5. Stale Usages in Test Files (`tests/big/`)

- `tests/big/NatMonoid.w`:
  - Uses `.instance(...)` (canonical: `.at(...)`), `if ... then { ... } else { ... }` (canonical: `|` + `+`/`~`, and bare `{ ... }` without `:` is invalid), `==%` typo (L31, L43, L51, L53–56), `==>` typo (L30), `'Nat` stray quote (L39, L49), `assert`.
- `tests/big/yoneda.w`:
  - L228 omits `:` in `@ < ... >`; L198 uses `.given(a,o)` on a `∀%` (canonical: `.at(...)`; `.given` is for `Implies%`); L234/L242 misspells `NatTran` as `Natran`; L255 misspells `rTran` as `rtran`; L202 uses `` ``:PresIo o `` (unclear anonymous witness syntax); L276 uses `unit` as a placeholder `Prop`.
- `tests/big/leinster.w`:
  - L45 uses `toForall%` (canonical: `toForAll%`); L51 has `-%` typo for `=%`; L61 has syntax `{(9)×(9)}` (missing brackets/quotes around `"×"`).
- `tests/big/exponeniation.w`:
  - Filename typo (`exponeniation.w`); uses `__base__`, `ConformsToMonoid`, `Typeof`, and `.` instead of `,` in `(``x.``y)` and `add(mul(x,y).mul(x,z))`.

---

## 6. Open / Unresolved Design Items

1. **Universe level system**: Currently `Type : Type` allows Russell's paradox (`wombat.typ` L233–238, `builtin.wh` L17). Planned direction: mugen-style universe levels (as in Narya).
2. **Optional `< T : ... >` shorthand**: Currently structures stay pure (`Parent` must be a `StructureType`, and extending a `NewType` uses `NewType < T.$spec : ... >` + `isEqual`). Revisit later if syntactic sugar `< Nat : ... >` for extending `Nat.$spec` is desired.
3. **Formal typed effects**: Actions currently model time via `TimeOrder` (`wombat.typ` L503–512); richer typed effect tracking is deferred.
4. **Infinite chains & non-computable types**: Rules for infinite upward/downward `isa` chains (`wombat.typ` L283–291) and `$Virtual` / `$virtual` markers (`builtin.wh` L92–95) need formal specification.
5. **Pragma & proof-tactic vocabulary**: Standardize the exact grammar and semantics of `{% ... %}` hints (`apply`, `reverseApply`, `axiom`, etc.).
6. **Complete operator precedence table**: Reconcile all core and standard-library operator precedences once `builtin.wh` is updated (e.g., `+`, `~`, `×`, `*`, `|`, prefix `|`, `=`, `:%`, `//`, `isa`, `convertsTo`, `implementedBy`, `isEqual`).
7. **Reorganizing `docs/wombat.typ` vs `docs/techSpec.typ`**: Move detailed formal definitions out of `wombat.typ` into `techSpec.typ` and bring both into alignment with [wombat-ai-guide.md](file:///home/rks/sw/wombat/docs/wombat-ai-guide.md). Target audience goal for user-facing documentation: comfortable for readers with a **mathematics** background rather than computer science (assessing practicality as docs evolve).
