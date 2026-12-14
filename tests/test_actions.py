# test_actions.py -- Chunk 5a Tests: Action (~>, ~>>), TimeOrder, Assignable(X),
#                    new / := / +:= / -:= / ×:=, Assignable(X) convertsTo X,
#                    Transactional Rollback, Behavior Traces, and Multi-Impl Migration.

import os
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src"))

import wtype as T
import wengine as E
import wops as O
import wimpl as I


class TestActionsAndAssignable(unittest.TestCase):
    def test_pure_arrows_embed_into_action_arrows(self) -> None:
        self.assertTrue(T.is_subtype(T.ArrowType(T.NAT, T.NAT, "=>>"), T.ArrowType(T.NAT, T.NAT, "~>>")))
        self.assertTrue(T.is_subtype(T.ArrowType(T.NAT, T.NAT, "=>>"), T.ArrowType(T.NAT, T.NAT, "~>")))
        self.assertTrue(T.is_subtype(T.ArrowType(T.NAT, T.NAT, "=>"), T.ArrowType(T.NAT, T.NAT, "~>")))
        self.assertFalse(T.is_subtype(T.ArrowType(T.NAT, T.NAT, "~>>"), T.ArrowType(T.NAT, T.NAT, "=>>")))

    def test_new_assign_compound_ops_and_implicit_dereferencing(self) -> None:
        code = """
        `c = new Nat;
        c := 10;
        c +:= 5;
        c -:= 3;
        c ×:= 2;
        `readViaAnnot : Nat = c;
        `readViaArith = c + 1;
        `readViaDot = c.get;
        `readViaTypeProp = Assignable(Nat).get(c);
        `cmpOk = (c == 24);
        c : Nat
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("readViaAnnot"), T.make_number_singleton(24))
        self.assertEqual(r.get("readViaArith"), T.make_number_singleton(25))
        self.assertEqual(r.get("readViaDot"), T.make_number_singleton(24))
        self.assertEqual(r.get("readViaTypeProp"), T.make_number_singleton(24))
        self.assertEqual(r.get("cmpOk"), T.SingletonType(T.BOOL, True))
        self.assertEqual(r.result_type, T.make_number_singleton(24))

        # Handle itself remains an immutable Assignable(Nat) handle!
        c_handle = r.get("c")
        self.assertIsInstance(c_handle, T.AssignableRefType)
        assert isinstance(c_handle, T.AssignableRefType)
        self.assertEqual(c_handle.elem, T.NAT)
        self.assertEqual(c_handle.label, "c")

    def test_new_variants_and_copy_by_value(self) -> None:
        code = """
        `a = new Nat 7;
        `b = new(Nat, 3);
        `s = new "hello";
        s +:= " world";
        a := b;
        b +:= 100;
        `va : Nat = a;
        `vb : Nat = b;
        `vs : String = s;
        va
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("va"), T.make_number_singleton(3))
        self.assertEqual(r.get("vb"), T.make_number_singleton(103))
        self.assertEqual(r.get("vs"), T.SingletonType(T.STRING, "hello world"))

    def test_action_sequencing_inside_closure_and_repeated_calls(self) -> None:
        code = """
        `seqTest = { Unit ~>> Nat :
          `x = new Nat 0;
          x +:= 1;
          x ×:= 10;
          x -:= 3;
          x
        };
        `counter = new Nat 0;
        `inc = { Unit ~>> Nat :
          counter +:= 1;
          counter
        };
        `double = { Nat`n =>> Nat : n × 2 };
        `readDoubled = { Unit ~>> Nat : double(counter) };
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)

        # Strict left-to-right `;` order inside closure: (0 + 1) * 10 - 3 == 7
        _, out_seq, failed_seq, _ = O.invoke_proc(r, "seqTest", in_type=T.UNIT)
        self.assertFalse(failed_seq)
        self.assertEqual(out_seq, T.make_number_singleton(7))

        # Repeated calls to stateful action advance counter 0 -> 1 -> 2 -> 3
        for expected in (1, 2, 3):
            _, out_i, f_i, _ = O.invoke_proc(r, "inc", in_type=T.UNIT)
            self.assertFalse(f_i)
            self.assertEqual(out_i, T.make_number_singleton(expected))

        # Passing Assignable(Nat) to pure function `double : Nat =>> Nat` dereferences automatically!
        _, out_dbl, f_dbl, _ = O.invoke_proc(r, "readDoubled", in_type=T.UNIT)
        self.assertFalse(f_dbl)
        self.assertEqual(out_dbl, T.make_number_singleton(6))

    def test_transactional_rollback_on_failed_partial_actions(self) -> None:
        code = """
        `c = new Nat 5;
        `tryThenFallback = { Unit ~>> Nat :
          () | ({ : c := 99; 1 = 2; c } ~ { : c +:= 10; c })
        };
        `alwaysFails = { Unit ~> Nat :
          c := 777;
          1 = 2;
          c
        };
        `underflowNat = { Unit ~> Nat :
          c -:= 100;
          c
        };
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)

        # Fallback: `~L` writes 99 then fails -> rolled back! `~R` sees 5 and produces 15!
        _, out_fb, f_fb, _ = O.invoke_proc(r, "tryThenFallback", in_type=T.UNIT)
        self.assertFalse(f_fb)
        self.assertEqual(out_fb, T.make_number_singleton(15))

        # Failing partial action invoked directly: rolled back, c stays 15!
        _, _, f_bad, _ = O.invoke_proc(r, "alwaysFails", in_type=T.UNIT)
        self.assertTrue(f_bad)
        c_ref = r.get("c")
        assert isinstance(c_ref, T.AssignableRefType)
        self.assertEqual(r.engine.read_store(c_ref.ref_id, r.scope), T.make_number_singleton(15))

        # Underflowing Nat (`15 - 100 = -85` not in Nat): fails and rolls back, c stays 15!
        _, _, f_uf, _ = O.invoke_proc(r, "underflowNat", in_type=T.UNIT)
        self.assertTrue(f_uf)
        self.assertEqual(r.engine.read_store(c_ref.ref_id, r.scope), T.make_number_singleton(15))

        # Rolled-back values (99, 777) must NEVER appear in the committed TimeOrder trace!
        committed_vals = [snap.as_dict().get("c") for snap in r.engine.state_trace]
        self.assertEqual(committed_vals, [T.make_number_singleton(5), T.make_number_singleton(15)])

    def test_type_safety_and_uninitialized_read_fail(self) -> None:
        # Writing negative number into Assignable(Nat) fails
        r1 = O.compile_and_run_source("`c = new Nat 0; c := 0 - 1;")
        self.assertTrue(r1.failed)

        # Reading uninitialized Assignable(Nat) fails
        r2 = O.compile_and_run_source("`c = new Nat; `n : Nat = c;")
        self.assertTrue(r2.failed)

    def test_time_order_trace_monotonicity(self) -> None:
        code = """
        `c = new Nat 0;
        c +:= 1;
        c +:= 2;
        c +:= 3;
        c : Nat
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)
        trace = r.engine.state_trace
        self.assertEqual(len(trace), 4)
        # Strictly increasing non-overlapping TimeOrder intervals
        prev_end = 0
        observed = []
        for snap in trace:
            self.assertGreater(snap.time_start, prev_end)
            self.assertGreater(snap.time_end, snap.time_start)
            prev_end = snap.time_end
            observed.append(snap.as_dict()["c"])
        self.assertEqual(
            observed,
            [T.make_number_singleton(0), T.make_number_singleton(1), T.make_number_singleton(3), T.make_number_singleton(6)],
        )

    def test_assignable_nat_in_place_multi_impl_migration(self) -> None:
        """Appendix A.4 / C.3: Assignable(Nat) preserves handle identity while migrating
        its stored rigid NewType value in-place from NatUnary to NatBinary."""
        r = O.compile_and_run_file(os.path.join(ROOT, "examples", "nat_impls.w"))
        self.assertFalse(r.failed, r.scope.fail_reason)

        reg: I.ImplRegistry = r.engine.impl_registry
        u4 = reg.nat_from_int("NatUnary", 4, r.engine, r.scope)
        self.assertEqual(u4.rep_id, "NatUnary")
        self.assertEqual(reg.abstract_typeof(u4), T.NAT)

        ref = r.engine.alloc_assignable(T.NAT, u4, r.scope, label="nCell")
        self.assertIsNotNone(ref)
        assert ref is not None
        orig_id = ref.ref_id
        t_before = r.engine.time_clock

        migrated = r.engine.migrate_assignable(ref.ref_id, "NatBinary", r.scope)
        self.assertIsNotNone(migrated)
        assert isinstance(migrated, I.TaggedImplValue)
        self.assertEqual(migrated.rep_id, "NatBinary")
        self.assertEqual(migrated.migrations, 1)
        self.assertEqual(reg.abstract_typeof(migrated), T.NAT)
        self.assertEqual(reg.nat_to_int(migrated, r.engine, r.scope), 4)

        # Handle identity preserved, TimeOrder advanced with stuttering-compatible migration step!
        self.assertEqual(ref.ref_id, orig_id)
        self.assertGreater(r.engine.time_clock, t_before)
        self.assertIs(r.engine.read_store(ref.ref_id, r.scope), migrated)
        self.assertTrue(r.engine.state_trace[-1].action.startswith("migrate nCell: NatUnary -> NatBinary"))

    def test_pointer_no_implicit_deref_and_pointer_to_pointer(self) -> None:
        """Pointer(X) is identical to Assignable(X) EXCEPT it never implicitly converts to X."""
        code = """
        `p = new Pointer(Nat) 10;
        `q = p;                        # copies pointer handle (same heap slot!)
        q := 42;
        `v1 = p.get;                   # 42
        p +:= 8;
        `v2 = q.get;                   # 50
        p.set(7);
        `v3 = p.get;                   # 7

        # Pointer-to-pointer: moving pointers around with ZERO accidental dereferencing!
        `pA = new Pointer(Nat) 100;
        `pB = new Pointer(Nat) 200;
        `pp = new Pointer(Pointer(Nat)) pA;
        `beforeSwap = pp.get.get;      # 100
        pp := pB;
        `afterSwap = pp.get.get;       # 200

        # Explicit .asAssignable / .asPointer views share the exact same heap cell
        `aView = p.asAssignable;
        `sumViaView = aView + 3;       # 10 (Assignable auto-derefs!)
        aView := 99;
        `pAfterView = p.get;           # 99
        `backPtr = aView.asPointer;
        `backVal = backPtr.get;        # 99

        # Transactional rollback on failed partial action works on Pointer too
        `tryFail = { : p := 777 ; @⊥ } ~ { : p.get };
        `afterRollback = tryFail();    # 99 (777 rolled back!)
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)

        self.assertIsInstance(r.get("p"), T.PointerRefType)
        self.assertEqual(r.get("v1"), T.make_number_singleton(42))
        self.assertEqual(r.get("v2"), T.make_number_singleton(50))
        self.assertEqual(r.get("v3"), T.make_number_singleton(7))
        self.assertEqual(r.get("beforeSwap"), T.make_number_singleton(100))
        self.assertEqual(r.get("afterSwap"), T.make_number_singleton(200))
        self.assertEqual(r.get("sumViaView"), T.make_number_singleton(10))
        self.assertEqual(r.get("pAfterView"), T.make_number_singleton(99))
        self.assertEqual(r.get("backVal"), T.make_number_singleton(99))
        self.assertEqual(r.get("afterRollback"), T.make_number_singleton(99))

        # Pointer(Nat) MUST NOT implicitly dereference to Nat!
        self.assertTrue(O.compile_and_run_source("`p = new Pointer(Nat) 5; `n : Nat = p;").failed)
        self.assertTrue(O.compile_and_run_source("`p = new Pointer(Nat) 5; `p2 = new Pointer(Nat) 1; p2 := p;").failed)
        # Passing Pointer(Nat) where plain Nat is expected MUST NOT auto-deref
        self.assertTrue(O.compile_and_run_source("`p = new Pointer(Nat) 5; `f = { Nat`n =>> Nat : n + 1 }; `y = f p;").failed)


if __name__ == "__main__":
    unittest.main()
