%/include ../wlib/sciw.wh
# examples/sciw_ga_tensor_units.w -- Scientific Wombat (`sciw`) Showcase
#
# Demonstrates all four pillars working seamlessly together in one program:
#   1. Linear algebra & Julia-style solve (`A \ b`, `det`, `inv`)
#   2. Geometric Algebra (`VGA3` rotor, `SO(3)` outermorphism det, `AltTensor` round-trip)
#   3. Torsor-safe affine geometry (`Point`, `Disp`, `affineComb`, `lerp`) unified with
#      plane-based `PGA3` rigid-body Motors (`M >>> P`)
#   4. Torsor-backed physical units (`SI` dimensions composing with scalars, `Vec`, and GA
#      multivectors, plus Celsius/Epoch additive torsors)

# --- 1. Linear algebra & Julia-style left linear solve ---
`A = mat([[3.0, 1.0], [1.0, 2.0]]);
`b = vec([9.0, 8.0]);
`xSol = A \ b;                                # Vec[2.0, 3.0]
`solveErr = norm(A * xSol - b);

# --- 2. Geometric Algebra (VGA3) + Matrix Outermorphism + AltTensor round-trip ---
`R : Rotor = exp(-0.5 * (pi / 2.0) * (e1 ∧ e2));
`vRot = R >>> e1;                             # ≈ e2
`Q = toMatrix(R);                             # exact 3x3 SO(3) rotation matrix
`vol = outermorphism(Q, e1 ∧ e2 ∧ e3);        # det(Q) * I3 = +1 * e123
`biv = 2.0 * (e1 ∧ e2) - 3.0 * (e2 ∧ e3);
`bivAlt : AltTensor = multivectorToTensor(biv, 2);
`bivBack = tensorToMultivector(bivAlt, VGA3);

# --- 3. Torsor-safe affine geometry unified with PGA3 rigid-body Motors ---
`P = Point([1.0, 0.0, 0.0]);
`Qpt = Point([1.0, 2.0, 0.0]);
`dispPQ = Qpt - P;                            # Disp([0, 2, 0])  (`P + Qpt` is rejected!)
`midPQ = lerp(P, Qpt, 0.5);                   # Point([1.0, 1.0, 0.0])
`bary = affineComb([(0.25, P), (0.75, Qpt)]); # Point([1.0, 1.5, 0.0])
`M = PGA3.translator(0.0, 0.0, 5.0) * PGA3.rotor(pi / 2.0, PGA3.e12);
`Pmoved = M >>> P;                            # Point([0.0, 1.0, 5.0])!

# --- 4. Torsor-backed SI Dimensional Units (scalars, vectors, GA bivectors & TempC) ---
`dist  = 100.0 * m;
`dt    = 9.58 * s;
`speed = dist / dt;                           # ≈ 10.4384 [m·s^-1]
`speedVal = valueIn(speed, m / s);

# Dimensional GA torque bivector: τ = r ∧ F in [N·m] = [kg·m^2·s^-2]
`rArm = (2.0 * e1) * m;
`force = (3.0 * e2) * SI.N;
`torque = rArm ∧ force;                       # 6 * e12 [kg·m^2·s^-2]
`torqueNm = valueIn(norm(torque), SI.J);      # 6.0

# Additive temperature torsor: 25°C - 20°C = 5 K; 20°C + 5 K = 25°C
`tRoom = TempC(20.0);
`tWarm = TempC(25.0);
`dTemp = tWarm - tRoom;                       # 5.0 [K]
`tBack = tRoom + dTemp;                       # TempC(25.0)
`tAbsK = toKelvin(tRoom);                     # 293.15 [K]

torqueNm
