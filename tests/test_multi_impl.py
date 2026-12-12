import os
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src"))

import wtype as T
import wops as O
import wimpl as I


class TestMultiImplementationRuntime(unittest.TestCase):
    def test_nat_impls_registration_and_recursive_disjoint_unions(self) -> None:
        r = O.compile_and_run_file(os.path.join(ROOT, "examples", "nat_impls.w"))
        self.assertFalse(r.failed, r.scope.fail_reason)

        reg = r.engine.impl_registry
        impls = reg.get_impls(T.NAT)
        self.assertEqual(set(impls.keys()), {"NatUnary", "NatBinary"})
        self.assertEqual(impls["NatUnary"].carrier_type.display(), "UnaryRep")
        self.assertEqual(impls["NatBinary"].carrier_type.display(), "BinRep")
        self.assertIn("addNat", impls["NatBinary"].overrides)
        self.assertNotIn("addNat", impls["NatUnary"].overrides)
        self.assertIn(("NatBinary", "NatUnary"), reg.converters)

        # Round-trip ints 0..8 through BOTH NatUnary (Peano) and NatBinary (LSB binary)
        for n in range(9):
            u = reg.nat_from_int("NatUnary", n, r.engine, r.scope)
            b = reg.nat_from_int("NatBinary", n, r.engine, r.scope)
            self.assertEqual(reg.nat_to_int(u, r.engine, r.scope), n)
            self.assertEqual(reg.nat_to_int(b, r.engine, r.scope), n)
            # Abstract $TypeOf hides concrete rep_id!
            self.assertEqual(reg.abstract_typeof(u), T.NAT)
            self.assertEqual(reg.abstract_typeof(b), T.NAT)

    def test_fast_override_fast_convert_and_cross_rep_dispatch(self) -> None:
        r = O.compile_and_run_file(os.path.join(ROOT, "examples", "nat_impls.w"))
        self.assertFalse(r.failed, r.scope.fail_reason)
        reg = r.engine.impl_registry

        u3 = reg.nat_from_int("NatUnary", 3, r.engine, r.scope)
        b4 = reg.nat_from_int("NatBinary", 4, r.engine, r.scope)

        # Cross-rep dispatch: NatUnary(3) + NatBinary(4) converts 3 -> NatBinary and runs binAddFast!
        res, info = reg.dispatch_op(T.NAT, "addNat", [u3, b4], r.engine, r.scope)
        self.assertEqual(info.chosen_rep, "NatBinary")
        self.assertTrue(info.used_fast_override)
        self.assertEqual(info.conversions_performed, 1)
        self.assertEqual(res.rep_id, "NatBinary")
        self.assertEqual(reg.nat_to_int(res, r.engine, r.scope), 7)

        # Verified fastConvert `binToUnary` converts NatBinary(7) -> NatUnary(7)
        res_u = reg.convert(res, "NatUnary", r.engine, r.scope)
        self.assertEqual(res_u.rep_id, "NatUnary")
        self.assertEqual(reg.nat_to_int(res_u, r.engine, r.scope), 7)

        # Pinned preferred_rep (`{% useImpl NatBinary %}`) forces conversion from NatUnary -> NatBinary
        u2 = reg.nat_from_int("NatUnary", 2, r.engine, r.scope)
        pinned_res, pinned_info = reg.dispatch_op(
            T.NAT, "addNat", [u3, u2], r.engine, r.scope, preferred_rep="NatBinary"
        )
        self.assertEqual(pinned_info.chosen_rep, "NatBinary")
        self.assertTrue(pinned_info.used_fast_override)
        self.assertEqual(pinned_info.conversions_performed, 2)
        self.assertEqual(reg.nat_to_int(pinned_res, r.engine, r.scope), 5)

    def test_amortized_adaptive_migration(self) -> None:
        r = O.compile_and_run_file(os.path.join(ROOT, "examples", "nat_impls.w"))
        self.assertFalse(r.failed, r.scope.fail_reason)
        reg = r.engine.impl_registry
        reg.migration_threshold = 3

        u3 = reg.nat_from_int("NatUnary", 3, r.engine, r.scope)
        u2 = reg.nat_from_int("NatUnary", 2, r.engine, r.scope)

        # First 3 additions stay on NatUnary (hysteresis prevents thrashing!)
        for _ in range(3):
            out, info = reg.dispatch_op(T.NAT, "addNat", [u3, u2], r.engine, r.scope, adaptive=True)
            self.assertEqual(info.chosen_rep, "NatUnary")
            self.assertFalse(info.used_fast_override)
            self.assertEqual(info.migrated_reps, ())
            self.assertEqual(reg.nat_to_int(out, r.engine, r.scope), 5)

        # 4th addition crosses threshold -> migrates both operands in-place to NatBinary and uses binAddFast!
        out4, info4 = reg.dispatch_op(T.NAT, "addNat", [u3, u2], r.engine, r.scope, adaptive=True)
        self.assertEqual(info4.chosen_rep, "NatBinary")
        self.assertTrue(info4.used_fast_override)
        self.assertEqual(info4.migrated_reps, ("NatBinary", "NatBinary"))
        self.assertEqual(u3.rep_id, "NatBinary")
        self.assertEqual(u2.rep_id, "NatBinary")
        self.assertEqual(u3.migrations, 1)
        self.assertEqual(reg.nat_to_int(out4, r.engine, r.scope), 5)

        # Subsequent call runs directly on NatBinary with zero conversions or migrations!
        out5, info5 = reg.dispatch_op(T.NAT, "addNat", [u3, u2], r.engine, r.scope, adaptive=True)
        self.assertEqual(info5.chosen_rep, "NatBinary")
        self.assertTrue(info5.used_fast_override)
        self.assertEqual(info5.conversions_performed, 0)
        self.assertEqual(info5.migrated_reps, ())
        self.assertEqual(reg.nat_to_int(out5, r.engine, r.scope), 5)

    def test_complex_impls_direct_and_quotient_models_registered(self) -> None:
        r = O.compile_and_run_file(os.path.join(ROOT, "examples", "complex_impls.w"))
        self.assertFalse(r.failed, r.scope.fail_reason)

        reg = r.engine.impl_registry
        cnum = r.get("ComplexNum")
        impls = reg.get_impls(cnum)
        self.assertEqual(set(impls.keys()), {"CartesianComplex", "PolarRaw"})
        self.assertFalse(impls["CartesianComplex"].is_quotient)
        self.assertTrue(impls["PolarRaw"].is_quotient)

        # Dispatch `mul` on two Tagged CartesianComplex values (`i * i == -1 + 0i`)
        i_val = r.get("i")
        ti = I.TaggedImplValue(abstract_type=cnum.target if isinstance(cnum, T.TypeValueType) else cnum, rep_id="CartesianComplex", payload=i_val)
        prod, info = reg.dispatch_op(cnum, "mul", [ti, ti], r.engine, r.scope)
        self.assertEqual(info.chosen_rep, "CartesianComplex")
        self.assertIsInstance(prod.payload, T.StructureValueType)
        assert isinstance(prod.payload, T.StructureValueType)
        self.assertEqual(prod.payload.get_field("re"), T.make_number_singleton(-1))
        self.assertEqual(prod.payload.get_field("im"), T.make_number_singleton(0))


if __name__ == "__main__":
    unittest.main()
