# User-Defined Mixfix Operators & Custom `.wh` Environments

Nearly all Wombat4 syntax is defined in user-editable `.wh` header files rather
than hardcoded in the parser. (See Appendix D of `docs/techSpec.typ` for the full
walkthrough.)

## 1. Defining New Operators

Operators are declared by binding a backticked operator template to a procedure:
```wombat
# Binary infix operator at precedence 75 (left-associative: left=75, right=75)
`{(75)["⊕"](75)} = myXorProc;

# Prefix unary operator at precedence 82
`{["-"](82)} = myNegProc;

# Postfix unary operator at precedence 95
`{(95)["ᵀ"]} = $builtin.transpose;

# Repeating associative chain (passes all flat operands at once!)
`{(78)["∧" repeating1 prepend](78)} = $builtin.gaWedge;

# Repeating choice-of-suboperator chain (passes (ops_tuple, vals_tuple)!)
`{(75)["+"|"-" repeating1 prepend](75)} = $builtin.sciwAddSub;
```
- **Precedence numbers:** Higher binds tighter (`ProcedureCall` `[" "]` is 100/101,
  postfix `ᵀ`/`†` is 95, `^` is 85/84, `*`/`/` is 80, `+`/`-` is 75, comparisons
  are 50, `;` is low).
- **Right-associative:** make the right precedence 1 lower than the left, e.g.
  `(85)["^"](84)`.
- **Juxtaposition & space:** There is a single implicit space/juxtaposition
  operator `[" "]` — `f(x)` and `f x` parse identically, as do `2+3` and `2 + 3`.

## 2. Overriding Existing Operators Safely (`%^overrideOperator`)

To build a custom domain environment (like `wlib/sciw.wh`) on top of `wombat.wh`
without colliding with core operator definitions:

```wombat
%/include wombat.wh
%^package my.domain

%^overrideOperator "+" "-" "*" "/" "^"

`{(75)["+"|"-" repeating1 prepend](75)} = myAddSub;
`{(80)["*"|"/" repeating1 prepend](80)} = myMulDiv;
# ... domain constants, types, and procedures ...

%^export all
```

**Important preservation rule:** If your environment overrides `*`, preserve
`Type * Type -> TupleType` when all operands are `TypeValueType`s (as `sciw.wh`
does), so standard Wombat function signatures like `Real * Real =>> Real` keep
working verbatim.

## 3. Precedence & Bracketing Linter (`lint`)

Because custom mixfix operators can create subtle precedence surprises, always run:
```bash
./build/wombat_c lint wlib path/to/file.w
```
This checks rules `W001..W006` (ambiguous precedence, indentation/layout mismatch,
missing brackets) and works live inside the native Wombat4 LSP (`./build/wombat_c lsp wlib`).
