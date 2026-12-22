# Scientific Wombat (`sciw.wh`), Exact Physics Algebras & Literate PDFs

Include `%/include wlib/sciw.wh` (using the relative path from your `.w` file)
to enable Julia/Fortran-style operators (`+`, `-`, `*`, `/`, `\`, `^`, unary `-`)
with single-rounding repeating chains while preserving `Type * Type`.

> **Name collision tip:** `sciw.wh` binds `e1, e2, e3, I3` (`VGA3`), `pi`, `e`,
> and lowercase SI units `m, kg, s, Hz, ...` (while single-capital SI symbols
> live in `SI.N, SI.J, SI.K, SI.A, SI.V`). Avoid re-declaring `` `e1 `` or
> `` `Hz `` in the same top-level scope — use `g1..g12`, `H_z`, etc.

## 1. Vectors, Matrices & Variance-Tracked Tensors

```wombat
`A = mat([[3.0, 1.0], [1.0, 2.0]]);
`b = vec([9.0, 8.0]);
`x = A \ b;                 # Linear solve A * x = b
`d = det(A);
`Ainv = inv(A);
`AT = Aᵀ;                   # Transpose (postfix)
`u = covec([1.0, 2.0]);
`dp = u * b;                # Natural dual pairing (down * up -> scalar)
`T = A ⊗ b;                 # Outer/tensor product
`c = einsum("ij,j->i", A, b);
```
- `vec` has `"up"` (contravariant) variance; `covec` has `"down"` (covariant).
- `raiseIdx(gInv, T, ax)`, `lowerIdx(g, T, ax)`, `contract(T, ax1, ax2)` enforce
  metric variance honesty; `SymTensor` / `AltTensor` check symmetry.

## 2. Real Geometric Algebra `Cl(p, q, r)` & Matrix/Tensor Bridge

- Named algebras: `VGA2`, `VGA3`, `STA`, `PGA2`, `PGA3`, `CGA3`, or custom `Cl(p, q, r)`.
- Operators: `*` geometric product, `∧` wedge, `∨` regressive/vee, `·` inner,
  `⌋`/`⌊` left/right contraction, `>>>` versor sandwich ($R x R^{-1}$), `†` reverse.
- Bivector exponentiation: `` `R = exp(-0.5 * theta * (e1 ∧ e2)); R >>> e1 ``
- Bridge: `toVec`, `fromVec`, `outermorphism(A, M)`, `toMatrix(R)`, `fromMatrix(Q)`,
  `toLeftMatrix(M)`, `multivectorToTensor(M, k)`, `tensorToMultivector(T, alg)`.

## 3. Torsors & Dimensional SI Units

- Affine points: `P = Point([1.0, 2.0, 3.0])`, `d = Disp([0.5, 0.0, 0.0])`.
  `P2 - P1` yields `Disp`; `P1 + d` yields `Point`; `P1 + P2` fails cleanly!
  `PGA3` motors act directly on 3D `Point`s via `M >>> P`.
- Affine scalars: `TempC(20.0)` (`toKelvin`), `Epoch(100.0)`.
- Dimensional quantities: `` `v = 10.0 * m / s; `KE = 0.5 * (2.0 * kg) * (v ^ 2); valueIn(KE, SI.J) ``

## 4. Exact $\mathbb{Q}[i]$ Clifford, Lie & Witt Spinor Algebra (`wlib/spec/lie.wh`, `sm.wh`)

- `im` is the exact imaginary unit (`im * im == -1`); `conj(z)` conjugates.
- `ClC(p, q, r)` builds exact $\mathbb{Q}[i]$ Clifford algebras up to dimension **26**
  (e.g. `Cl11_1 = ClC(11, 1, 0)`, `ClC(25, 1, 0)`).
  Access basis vectors via `Cl11_1.e1` .. `Cl11_1.e12`, `.vec(k)`, or `.blade([1, 12])`.
- Lie & spinor ops:
  - `comm(A, B)` ($AB - BA$), `anticomm(A, B)` ($AB + BA$), `conj(M)` (signature-aware
    Hermitian adjoint $e_k^\dagger = \epsilon_k e_k$), `isZero(M)`, `allCommute(As, Bs)`.
  - `wittPair(eA, eB)` returns `{.plus, .minus, .H, .v0}` with exact CAR `anticomm(p.plus, p.minus) == 1`.
  - `spinorBasis([p1, ..., pm])` generates all $2^m$ minimal-left-ideal spinor eigenstates.
  - `eigenval(Op, state)` returns exact $\lambda \in \mathbb{Q}[i]$ (fails if not an eigenstate).
  - `brauerWeylOuter(psi, phi)` computes $\psi \phi^\dagger$.
  - `gradeBladesSub(vecs, k)` enumerates all $\binom{n}{k}$ grade-$k$ blades.
- `wlib/spec/sm.wh` pre-builds the 6 Witt pairs `(pt, py, pz, pr, pg, pb)`, `spinors64`,
  `Gamma10`, `lorentzGens`, `su3Gens`, `su2LGens`, `T3L`, `Y_op`, `Q_op`, `BL_op`, `weyl16L`.

## 5. Exact Symbolic String Oscillators, Virasoro, STA-Octonions & $E_7$

- `wlib/spec/symbolic.wh`:
  - `S26 = BosonicString(25, 1)`: `.alpha(mu, n)`, `.L(m, cutoff)`, `vev(op)`, `applyVac(op, state)`.
  - `V26 = Virasoro(26)`: `.L(m)`, `applyHW(op, state, h)`.
  - `aCartan(n)`, `aRoots(n)` for $A_n = \mathfrak{su}(n+1)$.
- `wlib/spec/octonion.wh`: `STAC`, `staOctBasis`, `octMul`, `octConj`, `diracJ0`,
  `octAssoc`, `octFanoTriples`, `octG2Derivations` (14), `octSU3Derivations` (8).
- `wlib/spec/e7.wh`: `e7Roots(0)` (126), `e7Cartan(0)` ($\det = 2$), `e7BranchSU8(0)`,
  `e7Branch3Gen(0)` ($133 = 37 + 3 \times 32$).

## 6. Literate Wombat4 (`--literate`)

Prefix LaTeX prose/directives with `#%` (valid anywhere in a `.w` file, even before `%/include`):
- `#% @title ...`, `#% @author ...`, `#% @date ...`
- `#% @hide` / `#% @show` — hide boilerplate code blocks while still executing them
- `#% @eval <LaTeX label> = <var>` — insert live-computed display equation
- `#% @verify <LaTeX claim> : <bool_var>` — **aborts build if `<bool_var>` is not `true`!**
- `#% @table Col1 | Col2 | ... : <list_var>` — render live Wombat `List` of tuples/records
- Inline `@{var}` inside `#%` prose lines interpolates live LaTeX values.

Compile to PDF (or standalone `.tex`):
```bash
./build/wombat_c literate wlib runtime path/to/paper.w path/to/paper.pdf
./build/wombat_c tex      wlib runtime path/to/paper.w path/to/paper.tex
```
