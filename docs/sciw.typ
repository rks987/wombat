#set document(title: "Scientific Wombat (sciw): Matrices, Tensors, Geometric Algebra, Torsors, and Units")
#set page(margin: (x: 2.2cm, y: 2.2cm), numbering: "1")
#set text(
  font: ("Libertinus Serif", "STIX Two Text", "Symbola", "Noto Sans Symbols 2", "Noto Sans Math"),
  size: 10.5pt,
)
#show raw: set text(
  font: ("DejaVu Sans Mono", "Noto Sans Mono", "Symbola", "Noto Sans Symbols 2", "Noto Sans Math"),
)
#set heading(numbering: "1.1")

= Scientific Wombat (`sciw`): Matrices, Tensors, Geometric Algebra, Torsors, and Units

Core Wombat4 (`wlib/wombat.wh`) keeps its mathematical foundation strictly honest: exact types (`Nat isa Int isa Rational isa Real`) satisfy `CommutativeMonoid` axioms under `+` and `×`, whereas floating-point numbers (`Float64`), outward-rounded `Interval`s, and marginal probability distributions (`Dist`) do *not* hijack exact `+` or `×`.

Yet because nearly all Wombat4 syntax is built from user-defined mixfix and repeating operators, nothing forces a physicist, engineer, or numerical analyst to give up ergonomic mathematical notation. By including a single environment header — `%/include wlib/sciw.wh` — a user enters *Scientific Wombat* (`sciw`): a Julia/Fortran-style numerical environment where `+`, `-`, `*`, `/`, `\`, `^` work naturally on approximate scalars, vectors, matrices, tensors, and *Geometric Algebra (Real Clifford Algebra)* multivectors, while *Torsors* and *Dimensional Units* preserve physical safety statically and at runtime.

_(See Appendix D of `docs/techSpec.typ` — "How to Create Your Own Environment" — for the general guide to building custom `.wh` domain environments using `wlib/sciw.wh` as the worked blueprint.)_

= The `sciw.wh` Operator Environment

== Scoped Operator Overrides Without Breaking Core Types

`sciw.wh` builds directly on `wombat.wh` and overrides only the arithmetic operators (`+`, `-`, `*`, `/`) via scoped operator rebinding (`%^overrideOperator`), keeping Wombat4's entire core type system, closures, structures, `isa` lattice, and `Action`/TLA+ machinery intact:

- *Preserving Wombat type signatures (`Type * Type`):* In core Wombat4, `*` constructs tuple types (`Float64 * Float64`). In `sciw.wh`, `*` dispatches by operand kind: `Type * Type` still yields `TupleType` (so #raw("{ Float64`x * Float64`y =>> Float64 : ... }") works verbatim), while value operands dispatch to scalar, matrix, tensor, or Geometric Algebra multiplication.
- *Single-rounding repeating chains:* `+`/`-` (`["+"|"-" repeating1 prepend]`) and `*`/`/` (`["*"|"/" repeating1 prepend]`) use Wombat4's choice-of-suboperator repeating chains:
  - Flat floating-point sums `a + b - c + d` accumulate via Shewchuk exact summation (`math.fsum`) with a *single* final rounding; explicit parentheses `(a + b) - c` mark intermediate rounding boundaries.
  - Flat products/quotients `a * b / c` accumulate exact products/quotients with one final rounding.
- *Julia-style numeric promotion:* Integer literals stay exact (`2 + 3 = 5 : Nat`), decimal literals default to `Float64` inside `sciw.wh` arithmetic, and mixed `Int`/`Rational` + `Float64` promote cleanly to `Float64` (`2 + 1.5 = 3.5`). Validated `Interval`s and Markov-category `Dist`/`RV` remain available whenever rigorous error bounds or correlated uncertainty are needed.

== Summary of `sciw.wh` Operators and Math Primitives

#table(
  columns: (auto, auto, 1fr),
  inset: 5pt,
  [*Operator / Name*], [*Precedence*], [*Meaning in `sciw.wh`*],
  [`a + b - c`], [75 (chain)], [Approximate `Float64` (Shewchuk), `Interval`, `Vec`/`Matrix`/`Tensor`, `Multivector`, `Torsor` (`Point + Disp`, `Point - Point`), plus exact fallback],
  [`a * b / c`], [80 (chain)], [`Type * Type` (tuple type); `Float64`/`Interval`; scalar/matrix/vector product; GA *geometric product* & versor inverse `a * inv(b)`],
  [`A \ b`], [80], [Julia-style left linear solve $A x = b$ (partial pivoting; exact rational or `Float64`)],
  [`a ^ k`], [85], [Scalar, matrix, or multivector exponentiation],
  [`a ∧ b`], [78 (chain)], [GA outer (wedge) product — antisymmetrized tensor product],
  [`a ∨ b`], [78 (chain)], [GA regressive (vee) product (join/meet in PGA)],
  [`a · b`], [79], [Symmetric inner (dot) product on vectors, tensors, and multivectors],
  [`a ⌋ b`, `a ⌊ b`], [79], [Dorst left and right contractions in Geometric Algebra],
  [`A ⊗ B`], [80 (chain)], [Tensor (Kronecker/outer) product of vectors, matrices, or tensors],
  [`R >>> x`], [82], [Versor / rotor / motor sandwich action $R x R^(-1)$ (acts uniformly on blades, vectors, and PGA points)],
  [`M†`, `Aᵀ`], [95 (postfix)], [GA reverse $tilde(M)$ (`reverse(M)`); matrix transpose / adjoint (`transpose(A)`)],
  [`sqrt`, `sin`, `cos`, `tan`, `atan2`, `exp`, `log`, `abs`, `pi`, `e`], [functions / constants], [Standard elementary functions on `Float64` (`exp` also exponentiates GA bivectors directly to unit rotors/motors)],
)

= Vectors, Matrices, and Tensors

== Shape-Safe Arrays and Multilinear Tensors

Scientific computing needs both fast numerical linear algebra and honest index variance:

- *Vectors and Matrices:* `Vec(n, S)` and `Matrix(m, n, S)` (with scalar field `S` defaulting to `Float64`, or exact `Rational` / `Interval` / dimensional quantity) carry their dimensions in the type. Dimension mismatches (`Matrix(2, 3) * Matrix(2, 2)`) fail cleanly rather than silently broadcasting garbage.
  - Builders & ops: `vec([...])`, `mat([[...], ...])`, `eye(n)`, `zeros(m, n)`, `A + B`, `A - B`, `A * B`, `A * v`, `s * A`, `Aᵀ` (`transpose`), `trace(A)`, `det(A)`, `inv(A)`, `A \ b`, `dot(u, v)`, `norm(v)`, `A.at(i, j)`, `A.rows`, `A.cols`.
  - Indexing uses 0-based `Fin(n)` consistent with Wombat's `Nat` (with 1-based slice helpers available if desired).
- *General Rank-$(p, q)$ Tensors (`Tensor(V, p, q)`):*
  - A tensor $T in V^(times.o p) times.o (V^*)^(times.o q)$ tracks both its *shape* and the *variance* (contravariant upper vs. covariant lower) of every index, preventing silent metric errors in continuum mechanics and relativity.
  - *Tensor product (`⊗`):* Combines a $(p_1, q_1)$-tensor and a $(p_2, q_2)$-tensor into a $(p_1 + p_2, q_1 + q_2)$-tensor.
  - *Contraction & Einstein summation:* `contract(T, upperIdx, lowerIdx)` contracts a contravariant index with a covariant index (invariant without needing a metric!). Metric-dependent contraction (`raise(g, T, idx)`, `lower(g, T, idx)`) explicitly names the metric tensor `g`. `einsum("ij,jk->ik", A, B)` provides compact multi-index contraction for ergonomics.
  - *Symmetry subtypes:* `SymTensor(V, k)` (e.g., metric $g_(i j)$, stress $sigma_(i j)$, inertia $I$) and `AltTensor(V, k)` (alternating $k$-forms / $k$-vectors) sit naturally in Wombat's `isa` lattice — and `AltTensor` is *canonically isomorphic* to grade-$k$ Geometric Algebra!

== Multi-Implementation Payoff (Wombat4 `NewType`)

Because `Matrix(m, n)` and `Tensor` are rigid specifications (`NewType`s with fixed basis / `CoordVect`), Wombat4's multi-implementation runtime can transparently back them with dense row-major arrays, Fortran/BLAS column-major buffers, sparse CSR/COO tables, diagonal/triangular packed layouts, or GPU buffers without changing client equations.

= Geometric Algebra (Real Clifford Algebra $C l(p, q, r)$)

== Signature and Standard Algebras

A Real Clifford Algebra `Cl(p, q, r)` is generated by $n = p + q + r$ orthogonal basis vectors $e_1, dots, e_n$ with:
- $p$ basis vectors satisfying $e_i^2 = +1$,
- $q$ basis vectors satisfying $e_i^2 = -1$,
- $r$ degenerate (null) basis vectors satisfying $e_i^2 = 0$,
and anticommuting $e_i e_j = -e_j e_i$ for $i != j$.

`wlib/spec/ga.wh` provides the standard physics and geometry algebras out of the box:
- `VGA2 = Cl(2, 0, 0)` (2D Euclidean GA; even subalgebra $tilde.equiv CC$),
- `VGA3 = Cl(3, 0, 0)` (3D Euclidean GA; even subalgebra $tilde.equiv HH$, unit rotors = 3D rotations),
- `STA  = Cl(1, 3, 0)` (Hestenes Spacetime Algebra for relativistic electrodynamics & Dirac theory),
- `PGA2 = Cl(2, 0, 1)` & `PGA3 = Cl(3, 0, 1)` (*Plane-based Projective Geometric Algebra* — $e_0^2 = 0$, planes = vectors, lines = bivectors, points = trivectors, rigid-body *Motors* = unit even multivectors),
- `CGA3 = Cl(4, 1, 0)` (*Conformal Geometric Algebra* — spheres, circles, point pairs, conformal transformations).

== Core Operations and Lattice Grade Subtypes

- *Products:* Geometric product `a * b` (the fundamental invertible product unifying inner and outer products: $a b = a dot.op b + a and b$ for vectors), outer/wedge `a ∧ b`, regressive/vee `a ∨ b`, symmetric inner `a · b`, and Dorst contractions `a ⌋ b`, `a ⌊ b`.
- *Involutions & grade projection:* `reverse(M)` (`M†`), `involute(M)`, `cliffordConj(M)`, `grade(M, k)` (extracting the grade-$k$ part $chevron.l M chevron.r_k$), `scalar(M)` ($chevron.l M chevron.r_0$).
- *Degenerate-safe duality:* For non-degenerate algebras ($r = 0$), `dual(M) = M * inv(I)`. For degenerate algebras like `PGA3` ($r > 0$, where $I^2 = 0$), `dual(M)` uses the *Poincaré complement* (right/left complement mapping every basis blade $e_A$ to $plus.minus e_(A^c)$ so $e_A and "dual"(e_A) = I$), which is always an exact linear isomorphism and never divides by zero.
- *Versor inverse, sandwich action, and bivector exponential:*
  - For any invertible versor/blade $M$ with $M M^dagger in RR without {0}$, `inv(M) = reverse(M) / scalar(M * reverse(M))`.
  - `R >>> x` computes the grade-preserving sandwich action $R x R^(-1)$ (or $R x R^dagger$ for unit rotors/motors), rotating/translating vectors, bivectors, planes, lines, and points identically.
  - `exp(B)` maps any bivector $B$ to a unit rotor/motor: in `VGA3`, $exp(-frac(theta, 2) hat(B)) = cos(theta/2) - hat(B) sin(theta/2)$; in `PGA3`, $exp(-frac(theta, 2) ell_1 - frac(d, 2) e_0 ell_2)$ yields an exact *Chasles screw motor* (rotation + translation in closed form!).
- *Adhesive lattice subtypes:*
  - `Scalar(A) isa Multivector(A)`, `Vector(A) isa Multivector(A)`, `Bivector(A) isa Multivector(A)`, `Even(A) isa Multivector(A)`,
  - `Rotor(A) = Even(A) // { : $ * reverse($) =% 1 }` (and `Motor(PGA3)` for rigid motions).

= Unifying Matrices, Tensors, and Geometric Algebra

Rather than treating Matrices, Tensors, and Geometric Algebra as three disconnected libraries, `sciw` connects them through their exact mathematical relationships:

1. *Clifford Algebra as a Quotient of the Tensor Algebra:*
   $C l(V, g) = T(V) \/ chevron.l v times.o v - g(v, v) chevron.r$.
   A grade-$k$ multivector (`k-vector`) is canonically isomorphic to an *antisymmetric (alternating) rank-$k$ tensor* $Lambda^k V$:
   - `multivectorToTensor(M, k)` maps a $k$-vector to its antisymmetric rank-$k$ `Tensor`,
   - `tensorToMultivector(T, alg)` projects any tensor into `Cl(p, q, r)` by replacing `⊗` with the geometric product `*` (for antisymmetric tensors, this is exact and lossless!).
2. *Linear Maps / Matrices (`(1, 1)`-Tensors) $->$ Outermorphisms on ALL Grades:*
   Every square matrix $A : V -> V$ lifts uniquely to an *outermorphism* $underline(A) : C l(V) -> C l(V)$ preserving outer products:
   $ underline(A)(u_1 and u_2 and dots.c and u_k) = (A u_1) and (A u_2) and dots.c and (A u_k). $
   In `sciw`, `outermorphism(A, M)` automatically:
   - agrees with standard matrix-vector multiplication on grade 1 ($underline(A)(v) = A v$),
   - transforms surface-area bivectors and volume trivectors without manual cofactor/adjugate formulas,
   - recovers the determinant directly on the pseudoscalar $I$: $underline(A)(I) = det(A) thin I$,
   - pairs with its transpose adjoint $overline(A) = underline(A^T)$ via $a dot.op underline(A)(b) = overline(A)(a) dot.op b$.
3. *Symmetric 2-Tensors Acting Directly on GA Blades:*
   Physics tensors pair naturally with multivectors:
   - The *metric tensor* $g$ defines the algebra `Cl(p, q, r)` and lowers/raises indices between vectors and 1-forms.
   - A rigid body's *inertia tensor* $cal(I)$ is a symmetric linear operator on `Bivector(VGA3)` mapping angular velocity bivector $Omega$ directly to angular momentum bivector $L = cal(I)(Omega)$ (no axial-vector / cross-product sign hacks!).
   - A *Cauchy stress tensor* $sigma$ maps an oriented surface-normal vector to a traction vector (or area bivector to force bivector).
4. *Exact Round-Trip Conversions:*
   - `toVec(v)` / `fromVec(alg, v)`: grade-1 GA vector $arrow.l.r.double$ column `Vec(n)`.
   - `toMatrix(R)`: extracts the exact $n times n$ orthogonal matrix $Q in S O(n)$ of a rotor $R$ (via $e_j |-> R e_j R^dagger$), or the $4 times 4$ homogeneous matrix in $S E(3)$ of a `PGA3` motor $M$.
   - `fromMatrix(Q)`: converts an orthogonal $S O(3)$ matrix $Q$ back to its unit `Rotor` (up to the $"Spin"(3) -> S O(3)$ double-cover sign $plus.minus R$).
   - `toLeftMatrix(M)`: builds the exact $2^n times 2^n$ left-multiplication matrix representation of any multivector $M$, connecting GA directly to standard linear solvers (`\`) and eigensolvers.

= Torsors, Affine Geometry, and Physical Units

== Torsors: Relative Quantities Without an Arbitrary Origin

As John Baez emphasizes (*"Torsors Made Easy"*), many physical quantities have meaningful *differences* or *ratios* but no canonical zero/origin: spatial points, calendar timestamps, Celsius/Fahrenheit temperatures, phases/angles, 3D orientations, and gauge potentials. Formally, a *$G$-Torsor* is a non-empty set $X$ equipped with a free, transitive action of a group $G$:

```
`Torsor(``G:Group) = < :
  $base = `X : Type;
  `act  : G.T * X =>> X;
  `diff : X * X =>> G.T;
  `actDiff% : ∀%{ X`x * X`y =>> Prop : act(diff(y, x), x) =% y };
  `diffAct% : ∀%{ G.T`g * X`x =>> Prop : diff(act(g, x), x) =% g };
>;
```

Choosing an arbitrary reference point $o in X$ ("picking an origin") trivializes the torsor to $X tilde.equiv G$, which is extra *structure* in Baez's Stuff/Structure/Property sense. Keeping `Point` as an `AffineSpace(V)` (= $V$-torsor) enforces physical sanity automatically:
- *Allowed:* `Q - P : Disp` (displacement vector in $V$), `P + v : Point`, `P - v : Point`, `lerp(P, Q, t) = P + t * (Q - P)`, and barycentric `affineComb([(w1, P1), ...])` (verifying $sum w_i = 1$).
- *Rejected:* `P + Q` (origin-dependent!) and bare linear `A * P` (linear maps act on displacements `A * v`; moving a `Point` requires an *affine transform* or a *`PGA3` Motor*!).

== Torsors Meet Plane-Based `PGA3`

In plane-based `PGA3 = Cl(3, 0, 1)`, a normalized 3D point is the unit-weight trivector:
$ P(x, y, z) = e_(123) + x e_(032) + y e_(013) + z e_(021) $
and a free displacement vector is the weight-$0$ (ideal) trivector $v = d x thin e_(032) + d y thin e_(013) + d z thin e_(021)$. The torsor laws fall out of Clifford addition *automatically*:
- `Q - P` has weight $1 - 1 = 0$ $->$ an exact displacement vector!
- `P + v` has weight $1 + 0 = 1$ $->$ an exact normalized point!
- `P + Q` has weight $2$ $->$ *not* a normalized `Point` (it is $2 dot.op "midpoint"(P, Q)$, rejected if typed as `Point`)!
- A rigid-body *Motor* $M in "Motor"("PGA3")$ acts uniformly via `M >>> P` on points, displacements, lines, and planes!

== Torsors as the Foundation of Physical Units and Dimensions

A rigorous system of physical units rests on *two* kinds of torsors:

1. *Additive Torsors (Affine Scales):*
   - `TimePoint` is a `Duration`-torsor (`t2 - t1 : Duration`, `t1 + dt : TimePoint`; `t1 + t2` is a type error).
   - `TempCelsius` is a `TempDiff` (`Kelvin`)-torsor (`25°C - 20°C = 5 K`, `20°C + 5 K = 25°C`; `20°C + 20°C` is a type error!).
   - `Orientation` is a `Rotor(VGA3)`-torsor (composing relative rotations vs. adding absolute orientations).
2. *Multiplicative $RR_(>0)$-Torsors (Dimensional Analysis):*
   - Each base physical dimension (`Length`, `Time`, `Mass`, `Current`, `Temperature`, `Amount`, `Luminosity`) is a 1-dimensional real vector space whose positive ray is an $RR_(>0)$-torsor: *picking a unit* (`m`, `ft`, `s`, `kg`) is picking a basis vector (a trivialization) of that 1D space!
   - Derived dimensions form the free abelian group $ZZ^7$ under tensor product and dual:
     $"Velocity" = "Length" \/ "Time"$, $"Force" = "Mass" dot.op "Length" \/ "Time"^2$, $"Energy" = "Force" dot.op "Length"$.
   - Values carry a dimension signature `Qty(dim, S)`:
     - `a + b` requires identical dimension `dim` (adding `m + s` fails!).
     - `a * b` adds dimension exponents (`dim1 + dim2`); `a / b` subtracts them (`dim1 - dim2`).
     - Ratios of like quantities (`(10 * m) / (2 * m)`) collapse to a dimensionless scalar (`5.0`), so `sin`, `cos`, `exp`, `log` accept *only* dimensionless arguments!
   - *Composition with Matrices, Tensors, and GA:* Dimensions lift cleanly over geometric types — e.g., a velocity vector `Vec(3, m/s)`, a torque bivector `Bivector(VGA3, N*m)`, an angular-velocity bivector `Bivector(VGA3, 1/s)`, and an inertia tensor `Matrix(3, 3, kg*m^2)` — ensuring dimensional consistency across every matrix, tensor, and Clifford equation!

= Illustrative `sciw.wh` Program (Target Ergonomics)

```
%/include wlib/sciw.wh

# 1. Linear algebra & Julia-style solve
`A = mat([[3.0, 1.0], [1.0, 2.0]]);
`b = vec([9.0, 8.0]);
`x = A \ b;                                  # [2.0, 3.0]

# 2. Geometric Algebra (VGA3) + Matrix Outermorphism determinant check
`R = exp(-0.5 * (pi / 2.0) * (e1 ∧ e2));     # 90° rotation in the e1∧e2 plane
`vRot = R >>> e1;                            # ≈ e2
`Q = toMatrix(R);                            # exact 3x3 SO(3) matrix
`vol = outermorphism(Q, e1 ∧ e2 ∧ e3);       # det(Q) * (e1∧e2∧e3) = +1 * e123

# 3. Torsor-safe affine geometry unified with PGA3 motors
`P = Point([1.0, 0.0, 0.0]);
`Qpt = Point([1.0, 2.0, 0.0]);
`d = Qpt - P;                  # Disp([0, 2, 0])  (P + Qpt is a type error!)
`M = PGA3.translator(0.0, 0.0, 5.0) * PGA3.rotor(pi / 2.0, PGA3.e12);
`Pmoved = M >>> P;             # Point([0.0, 1.0, 5.0])

# 4. Dimensional Units (Torsor-backed; single-letter SI symbols live in `SI.*`)
`dist  = 100.0 * m;
`dt    = 9.58 * s;
`speed = dist / dt;            # Qty(m/s, ≈10.4384)  (dist + dt fails!)
`torque = ((2.0 * e1) * m) ∧ ((3.0 * e2) * SI.N);  # 6*e12 [kg·m^2·s^-2]
`dTemp = TempC(25.0) - TempC(20.0);                # 5.0 [K]
```

= Implementation Status

All five chunks are implemented and verified by `tests/test_sciw.py` and the runnable showcase `examples/sciw_ga_tensor_units.w`:

1. *Chunk 1 (Done) — Scoped Operator Override & `sciw.wh` Core:*
   `%^overrideOperator` in `src/woperator.py` / `src/compiler.py`; `wlib/sciw.wh` with `+`/`-` and `*`/`/` choice chains (preserving `Type * Type`, Shewchuk float rounding, `Int`+`Float64` promotion), prefix `-`, `^`, and elementary math (`sqrt`, `sin`, `cos`, `tan`, `atan2`, `exp`, `log`, `abs`, `pi`, `e`).
2. *Chunk 2 (Done) — Vectors, Matrices, and Tensors (`wlib/spec/linalg.wh`):*
   Unified variance-tracked `TensorValueType` (`vec`, `covec`, `mat`, `eye`, `zeros`, `tensor`, `+`/`-`/`*`/`^`, `A \ b`, `Aᵀ`, `trace`, `det`, `inv`, `dot`/`·`, `norm`, `⊗`, `contract`, `raiseIdx`/`lowerIdx`, `einsum`, `SymTensor`, `AltTensor`).
3. *Chunk 3 (Done) — Geometric Algebra `Cl(p, q, r)` & Tensor/Matrix $arrow.l.r$ GA Bridge (`src/wga.py`, `wlib/spec/ga.wh`):*
   Sparse blade engine for arbitrary `(p, q, r)` (`VGA2/3`, `STA`, `PGA2/3`, `CGA3`), `∧`, `∨`, `·`, `⌋`, `⌊`, `>>>`, `†`, Poincaré dual, `inv`, bivector `exp`, and `outermorphism`, `toMatrix`, `fromMatrix`, `toLeftMatrix`, `tensorToMultivector`, `multivectorToTensor`.
4. *Chunk 4 (Done) — Torsors, PGA3 Unification & Physical Units (`wlib/spec/torsor.wh`, `wlib/spec/units.wh`):*
   Formal `Torsor(G)`, affine `Point`/`Disp` (`affineComb`, `lerp`, `toPGA`/`fromPGA`, `Motor >>> Point`), additive scalar torsors `TempC`/`Epoch`, and multiplicative SI units (`Quantity`, `valueIn`, `SI.*`) composing over scalars, tensors, and multivectors, plus `examples/sciw_ga_tensor_units.w`.
5. *Chunk 5 (Done) — Core Spec Appendix D ("How to Create Your Own Environment"):*
   Added Appendix D to `docs/techSpec.typ` documenting how any user can package custom operators, overrides, and domain types into their own `.wh` environment.
