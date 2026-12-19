import os
import sys
import unittest
from fractions import Fraction

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src"))

import wtype as T
import wengine as E
import wops as O


class TestAdhesiveTypeLattice(unittest.TestCase):
    def test_numeric_and_logic_towers(self) -> None:
        self.assertTrue(T.is_subtype(T.NAT, T.INT))
        self.assertTrue(T.is_subtype(T.INT, T.RATIONAL))
        self.assertTrue(T.is_subtype(T.RATIONAL, T.REAL))
        self.assertTrue(T.is_subtype(T.NAT, T.REAL))
        self.assertFalse(T.is_subtype(T.REAL, T.NAT))

        self.assertTrue(T.is_subtype(T.BOOL, T.PROP))
        self.assertTrue(T.is_subtype(T.TOP_PROP, T.PROP))
        self.assertTrue(T.is_subtype(T.BOTTOM_PROP, T.PROP))
        self.assertTrue(T.is_subtype(T.PROP, T.TYPE))
        self.assertTrue(T.is_subtype(T.TYPE, T.CLASS))

    def test_constant_claiming_via_meet(self) -> None:
        self.assertEqual(T.meet(T.STRING, T.ConstantType('"hello"')), T.SingletonType(T.STRING, "hello"))
        self.assertIs(T.meet(T.STRING, T.ConstantType("42")), T.EMPTY)
        self.assertEqual(T.meet(T.NAT, T.ConstantType("42")), T.SingletonType(T.NAT, 42))
        self.assertIs(T.meet(T.NAT, T.ConstantType("-1")), T.EMPTY)
        self.assertEqual(T.meet(T.INT, T.ConstantType("-1")), T.SingletonType(T.INT, -1))
        self.assertEqual(T.meet(T.REAL, T.ConstantType("3.5")), T.SingletonType(T.RATIONAL, Fraction(7, 2)))

    def test_finite_sets_and_distributivity(self) -> None:
        s0 = T.make_number_singleton(0)
        s1 = T.make_number_singleton(1)
        s2 = T.make_number_singleton(2)
        b01 = T.join(s0, s1)
        b12 = T.join(s1, s2)
        self.assertIsInstance(b01, T.FiniteSetType)
        self.assertEqual(T.meet(b01, b12), s1)
        self.assertIs(T.meet(b01, s2), T.EMPTY)

        # Distributive law: meet(Union(String, Nat), Int) == Nat
        u = T.join(T.STRING, T.NAT)
        self.assertEqual(T.meet(u, T.INT), T.NAT)
        self.assertIs(T.meet(T.STRING, T.NAT), T.EMPTY)


class TestPropagatorEngineExamples(unittest.TestCase):
    def test_minimal_files_t1_t2_t3(self) -> None:
        r1 = O.compile_and_run_file(os.path.join(ROOT, "tests", "a", "t1.w"))
        self.assertFalse(r1.failed, r1.scope.fail_reason)
        self.assertEqual(r1.result_type, T.SingletonType(T.STRING, "hello world"))

        r2 = O.compile_and_run_file(os.path.join(ROOT, "tests", "a", "t2_closures.w"))
        self.assertFalse(r2.failed, r2.scope.fail_reason)
        self.assertEqual(r2.result_type, T.SingletonType(T.STRING, "beta"))

        # Check all branches & compile-time abstract call on `label`
        _, out_abs, fail_abs, _ = O.invoke_proc(r2, "label", in_type=T.STRING)
        self.assertFalse(fail_abs)
        self.assertEqual(out_abs, T.STRING)

        _, out_a, fail_a, _ = O.invoke_proc(r2, "label", in_type=T.SingletonType(T.STRING, "a"))
        self.assertFalse(fail_a)
        self.assertEqual(out_a, T.SingletonType(T.STRING, "alpha"))

        _, out_z, fail_z, _ = O.invoke_proc(r2, "label", in_type=T.SingletonType(T.STRING, "zzz"))
        self.assertFalse(fail_z)
        self.assertEqual(out_z, T.SingletonType(T.STRING, "other"))

        r3 = O.compile_and_run_file(os.path.join(ROOT, "tests", "a", "t3_structures.w"))
        self.assertFalse(r3.failed, r3.scope.fail_reason)
        val = r3.get("val")
        self.assertIsInstance(val, T.StructureValueType)
        assert isinstance(val, T.StructureValueType)
        self.assertEqual(val.get_field("first"), T.SingletonType(T.STRING, "zero"))
        self.assertEqual(val.get_field("second"), T.SingletonType(T.NAT, 0))

    def test_success_target_rejects_false_comparison(self) -> None:
        r = O.compile_and_run_source(
            '`Pair = < : `first : String; `second : Nat; >;\n'
            '`NamedZero = < Pair : first = "zero"; second = 0; >;\n'
            '`val = @NamedZero;\n'
            '| (val.first == "wrong");\n'
        )
        self.assertTrue(r.failed)

    def test_complex_impls_arithmetic_and_bidirectional_embed(self) -> None:
        r = O.compile_and_run_file(os.path.join(ROOT, "examples", "complex_impls.w"))
        self.assertFalse(r.failed, r.scope.fail_reason)

        i_val = r.get("i")
        one_val = r.get("oneC")
        self.assertIsInstance(i_val, T.StructureValueType)

        # i * i == -1 + 0i
        _, i_sq, fail, _ = O.invoke_proc(r, "mulC", in_type=T.make_tuple_type((i_val, i_val)))
        self.assertFalse(fail)
        assert isinstance(i_sq, T.StructureValueType)
        self.assertEqual(i_sq.get_field("re"), T.SingletonType(T.INT, -1))
        self.assertEqual(i_sq.get_field("im"), T.SingletonType(T.NAT, 0))

        # 1 + i == 1 + 1i
        _, one_plus_i, fail2, _ = O.invoke_proc(r, "addC", in_type=T.make_tuple_type((one_val, i_val)))
        self.assertFalse(fail2)
        assert isinstance(one_plus_i, T.StructureValueType)
        self.assertEqual(one_plus_i.get_field("re"), T.SingletonType(T.NAT, 1))
        self.assertEqual(one_plus_i.get_field("im"), T.SingletonType(T.NAT, 1))

        # Verbatim CartesianComplex.embedReal forward and backward!
        cc = r.get("CartesianComplex")
        assert isinstance(cc, T.StructureValueType)
        embed_real = cc.get_field("embedReal")
        assert embed_real is not None

        _, z5, fail_f, _ = O.invoke_proc(r, embed_real, in_type=T.make_number_singleton(5))
        self.assertFalse(fail_f)
        assert isinstance(z5, T.StructureValueType)
        self.assertEqual(z5.get_field("re"), T.SingletonType(T.NAT, 5))
        self.assertEqual(z5.get_field("im"), T.SingletonType(T.NAT, 0))

        # Backward: embedReal⁻¹(5 + 0i) -> 5
        in_b, _, fail_b, _ = O.invoke_proc(r, embed_real, in_type=T.REAL, out_type=z5)
        self.assertFalse(fail_b)
        self.assertEqual(in_b, T.SingletonType(T.NAT, 5))

        # Backward via reversed_dir=True (same as .rev / ⁻¹)
        _, out_rev, fail_rev, _ = O.invoke_proc(r, embed_real, in_type=z5, out_type=T.REAL, reversed_dir=True)
        self.assertFalse(fail_rev)
        self.assertEqual(out_rev, T.SingletonType(T.NAT, 5))

        # Backward: embedReal⁻¹(i) MUST fail because im = 1 != 0
        _, _, fail_i, _ = O.invoke_proc(r, embed_real, in_type=T.REAL, out_type=i_val)
        self.assertTrue(fail_i)

    def test_all_seven_examples_compile_cleanly(self) -> None:
        examples_dir = os.path.join(ROOT, "examples")
        files = sorted(f for f in os.listdir(examples_dir) if f.endswith(".w"))
        self.assertGreaterEqual(len(files), 7)
        for fname in files:
            r = O.compile_and_run_file(os.path.join(examples_dir, fname))
            self.assertFalse(r.failed, f"{fname} failed: {r.scope.fail_reason}")

    def test_import_nat_spec_and_run_derived_arithmetic(self) -> None:
        r = O.compile_and_run_source(
            '%^import wombat.spec.nat\n'
            '`sum34 = Nat.addNat(3, 4);\n'
            '`prod34 = Nat.mulNat(3, 4);\n'
            '`same44 = Nat.eqNatBool(4, 4);\n'
            '`diff34 = Nat.eqNatBool(3, 4);\n'
            '`p : PosNat = 5;\n'
            '(sum34, prod34, same44, diff34, p)\n'
        )
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("sum34"), T.make_number_singleton(7))
        self.assertEqual(r.get("prod34"), T.make_number_singleton(12))
        self.assertEqual(r.get("same44"), T.SingletonType(T.BOOL, True))
        self.assertEqual(r.get("diff34"), T.SingletonType(T.BOOL, False))
        self.assertEqual(r.get("p"), T.make_number_singleton(5))

        # PosNat rejects 0
        r_bad = O.compile_and_run_source('%^import wombat.spec.nat\n`p : PosNat = 0;\np\n')
        self.assertTrue(r_bad.failed)

    def test_cli_runner(self) -> None:
        import io
        import contextlib
        import wombat as CLI

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = CLI.main([os.path.join(ROOT, "tests", "a", "t1.w"), "--check-sizes"])
        self.assertEqual(rc, 0)
        out = buf.getvalue()
        self.assertIn("[sizes] OK", out)
        self.assertIn("hello world", out)

        buf2 = io.StringIO()
        with contextlib.redirect_stdout(buf2):
            rc2 = CLI.main([os.path.join(ROOT, "tests", "a", "t2_closures.w"), "--call", "label", '"a"'])
        self.assertEqual(rc2, 0)
        self.assertIn("alpha", buf2.getvalue())


class TestBidirectionalAndActorNarrowing(unittest.TestCase):
    FACTORIAL_SRC = (
        '`factorial = { Nat`n =>> Nat`fn :\n'
        '  fn = n | ({ Nat 0 : 1 } + { Nat(`m+1) : n × factorial(m) });\n'
        '  `f2n = fn | (\n'
        '    { : $ > 1 ; { Nat`k * Nat`f => Nat :\n'
        '        (k, f) | ({ : k = f ; k } ~ { : f2n(k+1, f/k) })\n'
        '    } }\n'
        '  + { : $ < 2 ; { Nat`k * Nat`f => Nat//[0, 1] : n } }\n'
        '  );\n'
        '  n = f2n(2, fn);\n'
        '};\n'
        'factorial\n'
    )

    def test_verbatim_techspec_bidirectional_factorial(self) -> None:
        r = O.compile_and_run_source(self.FACTORIAL_SRC)
        self.assertFalse(r.failed, r.scope.fail_reason)

        # Compile-time abstract call terminates at Nat -> Nat
        ni, no, fail, _ = O.invoke_proc(r, "factorial", in_type=T.NAT, out_type=T.ANY)
        self.assertFalse(fail)
        self.assertEqual(ni, T.NAT)
        self.assertEqual(no, T.NAT)

        # Forward calls
        for n, expected in ((0, 1), (1, 1), (5, 120), (6, 720)):
            _, out_t, fail, _ = O.invoke_proc(r, "factorial", in_type=T.make_number_singleton(n))
            self.assertFalse(fail)
            self.assertEqual(out_t, T.make_number_singleton(expected))

        # Backward unique inversion: factorial⁻¹(120) == Nat//[5]
        in_t, _, fail, _ = O.invoke_proc(r, "factorial", in_type=T.NAT, out_type=T.make_number_singleton(120))
        self.assertFalse(fail)
        self.assertEqual(in_t, T.make_number_singleton(5))

        # Backward non-unique inversion: factorial⁻¹(1) == Nat//[0, 1]!
        in_t1, _, fail1, _ = O.invoke_proc(r, "factorial", in_type=T.NAT, out_type=T.make_number_singleton(1))
        self.assertFalse(fail1)
        self.assertEqual(in_t1, T.make_finite_set(T.NAT, (0, 1)))

        # Backward impossible inversion: factorial⁻¹(7) fails!
        _, _, fail7, _ = O.invoke_proc(r, "factorial", in_type=T.NAT, out_type=T.make_number_singleton(7))
        self.assertTrue(fail7)

    def test_suspended_actor_wakeup_forward_and_backward(self) -> None:
        r = O.compile_and_run_source(self.FACTORIAL_SRC)
        fact = r.get("factorial")

        # 1. Compile-time quiescence with abstract input, then wake up forward with x = 6
        sc_f = r.engine.new_scope(r.scope, "wake_fwd")
        x_f = r.engine.new_cell("x", T.NAT, sc_f)
        y_f = r.engine.new_cell("y", T.ANY, sc_f)
        E.wire_call_known(r.engine, sc_f, fact, x_f, y_f)
        r.engine.run()
        self.assertEqual(r.engine.read(y_f, sc_f), T.NAT)  # Waiting!

        r.engine.narrow(x_f, T.make_number_singleton(6), sc_f, "runtime-x")
        r.engine.run()
        self.assertFalse(sc_f.is_failed())
        self.assertEqual(r.engine.read(y_f, sc_f), T.make_number_singleton(720))

        # 2. Same suspended network, wake up BACKWARD with y = 720
        sc_b = r.engine.new_scope(r.scope, "wake_bwd")
        x_b = r.engine.new_cell("x", T.NAT, sc_b)
        y_b = r.engine.new_cell("y", T.ANY, sc_b)
        E.wire_call_known(r.engine, sc_b, fact, x_b, y_b)
        r.engine.run()
        self.assertEqual(r.engine.read(x_b, sc_b), T.NAT)

        r.engine.narrow(y_b, T.make_number_singleton(720), sc_b, "runtime-y")
        r.engine.run()
        self.assertFalse(sc_b.is_failed())
        self.assertEqual(r.engine.read(x_b, sc_b), T.make_number_singleton(6))

    def test_iszero_and_bidirectional_nat_succ(self) -> None:
        r = O.compile_and_run_source(
            '`isZero = { Nat`n =>> Bool :\n'
            '  n | ({ : $ = Nat.zero ; Bool.true } + { : $ = Nat.succ _ ; Bool.false })\n'
            '};\n'
            '`s = Nat.succ;\n'
            'isZero\n'
        )
        self.assertFalse(r.failed, r.scope.fail_reason)

        _, o0, f0, _ = O.invoke_proc(r, "isZero", in_type=T.make_number_singleton(0))
        self.assertFalse(f0)
        self.assertEqual(o0, T.SingletonType(T.BOOL, True))

        _, o5, f5, _ = O.invoke_proc(r, "isZero", in_type=T.make_number_singleton(5))
        self.assertFalse(f5)
        self.assertEqual(o5, T.SingletonType(T.BOOL, False))

        # Nat.succ⁻¹(5) == 4, Nat.succ⁻¹(0) fails
        _, rev5, fr5, _ = O.invoke_proc(r, "s", in_type=T.make_number_singleton(5), reversed_dir=True)
        self.assertFalse(fr5)
        self.assertEqual(rev5, T.make_number_singleton(4))

        _, _, fr0, _ = O.invoke_proc(r, "s", in_type=T.make_number_singleton(0), reversed_dir=True)
        self.assertTrue(fr0)

    def test_subsets_and_predicate_refinement(self) -> None:
        r_ok = O.compile_and_run_source(
            '`Just42 = Nat // [42];\n'
            '`Bit = Nat // [0, 1];\n'
            '`NonNegReal = Real // { : $ >=% 0 };\n'
            '`a : Just42 = 42;\n'
            '`b : Bit = 1;\n'
            '`c : NonNegReal = 5;\n'
            '(a, b, c)\n'
        )
        self.assertFalse(r_ok.failed, r_ok.scope.fail_reason)
        self.assertEqual(r_ok.get("a"), T.make_number_singleton(42))
        self.assertEqual(r_ok.get("b"), T.make_number_singleton(1))
        self.assertEqual(r_ok.get("c"), T.make_number_singleton(5))

        # Reject out-of-subset values
        self.assertTrue(O.compile_and_run_source('`Just42 = Nat // [42]; `x : Just42 = 41; x\n').failed)
        self.assertTrue(O.compile_and_run_source('`Bit = Nat // [0, 1]; `x : Bit = 2; x\n').failed)
        self.assertTrue(
            O.compile_and_run_source('`NonNegReal = Real // { : $ >=% 0 }; `x : NonNegReal = 0 - 3; x\n').failed
        )

    def test_out_of_order_constraints_and_combine_disagreement(self) -> None:
        # Out-of-order pure constraints resolve via actor wakeups!
        r = O.compile_and_run_source(
            '`x : Nat;\n'
            '`y : Nat;\n'
            'y = x + 1;\n'
            'x = 2;\n'
            'y\n'
        )
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.result_type, T.make_number_singleton(3))

        # Backwards linear solve: x + 2 = 5 => x = 3!
        r_bwd = O.compile_and_run_source(
            '`x : Nat;\n'
            'x + 2 = 5;\n'
            'x\n'
        )
        self.assertFalse(r_bwd.failed, r_bwd.scope.fail_reason)
        self.assertEqual(r_bwd.result_type, T.make_number_singleton(3))

        # Commutative combine (`+`) MUST fail when both branches succeed and disagree!
        r_disagree = O.compile_and_run_source(
            '`bad = { String => String : "alpha" } + { String => String : "beta" };\n'
            'bad "hi"\n'
        )
        self.assertTrue(r_disagree.failed)

        # List cons forward & backward destructuring
        r_list = O.compile_and_run_source(
            '`xs = [1, 2, 3];\n'
            '`h : Nat;\n'
            '`t : List(Nat);\n'
            '[h | t] = xs;\n'
            'h\n'
        )
        self.assertFalse(r_list.failed, r_list.scope.fail_reason)
        self.assertEqual(r_list.result_type, T.make_number_singleton(1))

    def test_parameterized_defs_totalise_disjoint_union_and_converts_to(self) -> None:
        # Verbatim Total(Y), Totalise, and bidirectional DisjointUnion matching
        r = O.compile_and_run_source(
            '`pred = { Nat`n => Nat : n | { : $ > 0 ; $ - 1 } };\n'
            '`safePred = Totalise pred;\n'
            '`r5 = safePred 5;\n'
            '`r0 = safePred 0;\n'
            '`unwrapOr99 = { Total(Nat)`t =>> Nat :\n'
            '  t | (\n'
            '    { : $ = Total(Nat).succeed `v ; v }\n'
            '  + { : $ = Total(Nat).fail _ ; 99 }\n'
            '  )\n'
            '};\n'
            '`u5 = unwrapOr99 r5;\n'
            '`u0 = unwrapOr99 r0;\n'
            '(u5, u0)\n'
        )
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertIsInstance(r.get("r5"), T.VariantSingletonType)
        self.assertIsInstance(r.get("r0"), T.VariantSingletonType)
        self.assertEqual(r.get("u5"), T.make_number_singleton(4))
        self.assertEqual(r.get("u0"), T.make_number_singleton(99))

        # Parameterized Fin(5) from wombat.spec.nat
        rf_ok = O.compile_and_run_source('%^import wombat.spec.nat\n`x : Fin(5) = 3;\nx\n')
        self.assertFalse(rf_ok.failed, rf_ok.scope.fail_reason)
        self.assertEqual(rf_ok.result_type, T.make_number_singleton(3))
        rf_bad = O.compile_and_run_source('%^import wombat.spec.nat\n`x : Fin(5) = 5;\nx\n')
        self.assertTrue(rf_bad.failed)

        # Universal Conversion Rule: `Real convertsTo Complex by ...`
        rc = O.compile_and_run_source(
            '`Complex = < : `re : Real; `im : Real; >;\n'
            'Real convertsTo Complex by { Real`r =>> Complex : @< Complex : re = r; im = 0; > };\n'
            '`z1 : Complex = 5;\n'
            '`r : Real = 7;\n'
            '`z2 : Complex = r;\n'
            '(z1, z2)\n'
        )
        self.assertFalse(rc.failed, rc.scope.fail_reason)
        z1 = rc.get("z1")
        z2 = rc.get("z2")
        self.assertIsInstance(z1, T.StructureValueType)
        self.assertIsInstance(z2, T.StructureValueType)
        assert isinstance(z1, T.StructureValueType) and isinstance(z2, T.StructureValueType)
        self.assertEqual(z1.get_field("re"), T.make_number_singleton(5))
        self.assertEqual(z1.get_field("im"), T.make_number_singleton(0))
        self.assertEqual(z2.get_field("re"), T.make_number_singleton(7))
        self.assertEqual(z2.get_field("im"), T.make_number_singleton(0))

    def test_combinable_structure_across_all_type_kinds(self) -> None:
        r = O.compile_and_run_source(
            '`nOk = Nat.combinable.combine(5, 5);\n'
            '`sOk = String.combinable.combine("hi", "hi");\n'
            '`bOk = Bool.combinable.combine(Bool.true, Bool.true);\n'
            '`ffOk = FiniteFloat64.combinable.combine(1.5 : FiniteFloat64, 1.5 : FiniteFloat64);\n'
            '`tComb = Type.combinable.combine(Nat, String);\n'
            '`pTop = Prop.combinable.combine(⊤, ⊤);\n'
            '`pBot = Prop.combinable.combine(⊤, ⊥);\n'
            '`tupOk = (Nat * String).combinable.combine((1, "a"), (1, "a"));\n'
            '`f1 = { Nat//[0] => Nat : 10 };\n'
            '`f2 = { Nat//[1] => Nat : 20 };\n'
            '`fComb = (Nat => Nat).combinable.combine(f1, f2);\n'
            '`fRes0 = fComb(0);\n'
            '`fRes1 = fComb(1);\n'
            '`Complex = < : `re : Real; `im : Real; >;\n'
            '`z1 = @< Complex : re = 1; im = 2; >;\n'
            '`zOk = Complex.combinable.combine(z1, z1);\n'
            '`mComb = Monoid.combinable.combine(Nat.addMonoid, String.addMonoid);\n'
            '`mNat = mComb.op(3, 4);\n'
            '`mStr = mComb.op("x", "y");\n'
            '`mT = mComb.T;\n'
        )
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("nOk"), T.make_number_singleton(5))
        self.assertEqual(r.get("sOk"), T.SingletonType(T.STRING, "hi"))
        self.assertEqual(r.get("bOk"), T.SingletonType(T.BOOL, True))
        self.assertEqual(r.get("ffOk"), T.make_float64_singleton(1.5))
        self.assertEqual(r.get("tComb"), T.TypeValueType(T.join(T.NAT, T.STRING)))
        self.assertEqual(r.get("pTop"), T.TOP_PROP)
        self.assertEqual(r.get("pBot"), T.BOTTOM_PROP)
        self.assertEqual(r.get("tupOk"), T.TupleType((T.make_number_singleton(1), T.SingletonType(T.STRING, "a"))))
        self.assertEqual(r.get("fRes0"), T.make_number_singleton(10))
        self.assertEqual(r.get("fRes1"), T.make_number_singleton(20))
        self.assertEqual(r.get("zOk"), r.get("z1"))
        self.assertEqual(r.get("mNat"), T.make_number_singleton(7))
        self.assertEqual(r.get("mStr"), T.SingletonType(T.STRING, "xy"))
        self.assertEqual(r.get("mT"), T.TypeValueType(T.join(T.NAT, T.STRING)))

        # Disagreements on Distinguishable / Tuple / Structure / Monoid must fail cleanly!
        for bad_src in (
            '`x = Nat.combinable.combine(5, 6);',
            '`x = String.combinable.combine("a", "b");',
            '`x = Bool.combinable.combine(Bool.true, Bool.false);',
            '`x = (Nat * String).combinable.combine((1, "a"), (1, "b"));',
            '`C = < : `re : Real; `im : Real; >; `z1 = @<C:re=1;im=2;>; `z2 = @<C:re=1;im=3;>; `x = C.combinable.combine(z1, z2);',
            '`C = < : `re : Real; `im : Real; >; `z1 = @<C:re=1;im=2;>; `z2 = @<C:re=1;im=3;>; `x = z1 + z2;',
            '`x = (Nat.addMonoid + Nat.mulMonoid).op(2, 3);',
            '`x = (Nat.addMonoid + Nat.mulMonoid).unit;',
            '`x = Monoid.combinable.combine(Nat.addMonoid, Nat.mulMonoid).op(2, 3);',
            '`x = Float64.combinable;',
        ):
            with self.subTest(bad_src=bad_src):
                self.assertTrue(O.compile_and_run_source(bad_src).failed)


if __name__ == "__main__":
    unittest.main()
