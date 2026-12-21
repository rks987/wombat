"""tests/test_memory_safety.py -- Tests for Wombat4 Memory & Reference Safety:
  1. Static ban on `Assignable(Assignable(X))`, while permitting `Assignable(Pointer(X))` & `Pointer(Pointer(X))`.
  2. Generational heap handles: `new`, `delete`, `isAlive` / `.isAlive`, `.lifetime`,
     clean failure on use-after-free (read/write/compound-assign/implicit-deref) & double-delete.
  3. Transactional rollback of `delete` when a speculative `~` branch fails.
  4. `static`: program-lifetime mutable state, rejects `delete`.
  5. `local`: block-scoped mutable state, rejects `delete`, rejects escaping via return
     (direct, tuple, list, pointer view) or storing into longer-lived `heap`/`static`/outer `local` slots,
     and invalidates captured closures on block exit (use-after-free on later call).
  6. `withRegion { `r : ... }`: scoped arenas allowing cyclic & aliased `Pointer` graphs inside the
     region, $O(1)$ bulk invalidation on exit, nested regions, and rejection of region escape.
"""

import os
import sys
import unittest

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.join(ROOT, "src"))

import wops as O
import wtype as T


class TestMemorySafety(unittest.TestCase):
    # ------------------------------------------------------------------
    # 1. Ban Assignable(Assignable(X)), allow Assignable(Pointer(X)) & Pointer(Pointer(X))
    # ------------------------------------------------------------------

    def test_ban_assignable_of_assignable_allow_pointer_combinations(self) -> None:
        # Type constructor Assignable(Assignable(Nat)) is rejected statically!
        r_bad_type = O.compile_and_run_source("`Bad = Assignable(Assignable(Nat));")
        self.assertTrue(r_bad_type.failed)
        self.assertIn("Assignable(Assignable(X))", r_bad_type.scope.fail_reason)

        # Allocating Assignable(Assignable(Nat)) via `new` is rejected!
        r_bad_new = O.compile_and_run_source("`a = new Nat 5; `bad = new Assignable(Nat) a;")
        self.assertTrue(r_bad_new.failed)
        self.assertIn("Assignable(Assignable(X))", r_bad_new.scope.fail_reason)

        # Viewing Pointer(Assignable(Nat)) as Assignable via .asAssignable is rejected!
        r_bad_view = O.compile_and_run_source(
            "`a = new Nat 5; `pa = new Pointer(Assignable(Nat)) a; `bad = pa.asAssignable;"
        )
        self.assertTrue(r_bad_view.failed)
        self.assertIn("Assignable(Assignable(X))", r_bad_view.scope.fail_reason)

        # Assignable(Pointer(Nat)) and Pointer(Pointer(Nat)) are ALLOWED and work cleanly!
        code = """
        `Good1 = Assignable(Pointer(Nat));
        `Good2 = Pointer(Pointer(Nat));
        `p1 = new Pointer(Nat) 10;
        `p2 = new Pointer(Nat) 20;

        # `new p1` allocates Assignable(Pointer(Nat)) initialized to `p1` (no double deref!)
        `cur = new p1;
        `v1 = cur.get.get;             # 10
        cur := p2;                     # re-seats Assignable(Pointer(Nat)) to p2 without derefing p2!
        `v2 = cur.get.get;             # 20
        `q : Pointer(Nat) = cur;       # single auto-deref: Assignable(Pointer(Nat)) -> Pointer(Nat)
        `v3 = q.get;                   # 20
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertIsInstance(r.get("cur"), T.AssignableRefType)
        self.assertIsInstance(r.get("cur").elem, T.PointerType)
        self.assertEqual(r.get("v1"), T.make_number_singleton(10))
        self.assertEqual(r.get("v2"), T.make_number_singleton(20))
        self.assertEqual(r.get("v3"), T.make_number_singleton(20))

    # ------------------------------------------------------------------
    # 2. Generational Heap Handles: delete, isAlive, use-after-free, double-delete
    # ------------------------------------------------------------------

    def test_heap_delete_is_alive_and_use_after_free(self) -> None:
        code = """
        `p = new Pointer(Nat) 42;
        `alias = p;
        `lt = p.lifetime;
        `aliveBefore = isAlive(p);
        `aliveDotBefore = p.isAlive;
        `val = p.get;
        delete(p);
        `aliveAfter = isAlive(p);
        `aliasAliveAfter = alias.isAlive;
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("lt"), T.SingletonType(T.STRING, "heap"))
        self.assertEqual(r.get("aliveBefore"), T.SingletonType(T.BOOL, True))
        self.assertEqual(r.get("aliveDotBefore"), T.SingletonType(T.BOOL, True))
        self.assertEqual(r.get("val"), T.make_number_singleton(42))
        self.assertEqual(r.get("aliveAfter"), T.SingletonType(T.BOOL, False))
        self.assertEqual(r.get("aliasAliveAfter"), T.SingletonType(T.BOOL, False))

        # Use-after-free on .get (even via an alias!)
        r_uaf_get = O.compile_and_run_source("`p = new Pointer(Nat) 7; `q = p; delete(p); `x = q.get;")
        self.assertTrue(r_uaf_get.failed)
        self.assertIn("use-after-free", r_uaf_get.scope.fail_reason)

        # Use-after-free on implicit Assignable dereference
        r_uaf_deref = O.compile_and_run_source("`a = new Nat 7; delete(a); `x = a + 1;")
        self.assertTrue(r_uaf_deref.failed)
        self.assertIn("use-after-free", r_uaf_deref.scope.fail_reason)

        # Use-after-free on write `:=`
        r_uaf_write = O.compile_and_run_source("`p = new Pointer(Nat) 7; delete(p); p := 99;")
        self.assertTrue(r_uaf_write.failed)
        self.assertIn("use-after-free", r_uaf_write.scope.fail_reason)

        # Use-after-free on `.set`
        r_uaf_set = O.compile_and_run_source("`p = new Pointer(Nat) 7; delete(p); p.set(99);")
        self.assertTrue(r_uaf_set.failed)
        self.assertIn("use-after-free", r_uaf_set.scope.fail_reason)

        # Use-after-free on compound `+:=`
        r_uaf_comp = O.compile_and_run_source("`a = new Nat 7; delete(a); a +:= 1;")
        self.assertTrue(r_uaf_comp.failed)
        self.assertIn("use-after-free", r_uaf_comp.scope.fail_reason)

        # Double-delete fails cleanly
        r_dbl = O.compile_and_run_source("`p = new Pointer(Nat) 7; delete(p); delete(p);")
        self.assertTrue(r_dbl.failed)
        self.assertIn("double-delete", r_dbl.scope.fail_reason)

    # ------------------------------------------------------------------
    # 3. Transactional Rollback of `delete` on Failed Speculative Branch
    # ------------------------------------------------------------------

    def test_transactional_rollback_of_delete(self) -> None:
        code = """
        `p = new Pointer(Nat) 123;
        `tryDeleteThenFail = { : delete(p); @⊥ } ~ { : p.get };
        `recovered = tryDeleteThenFail();
        `stillAlive = isAlive(p);
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("recovered"), T.make_number_singleton(123))
        self.assertEqual(r.get("stillAlive"), T.SingletonType(T.BOOL, True))

    # ------------------------------------------------------------------
    # 4. `static`: Program-Lifetime References Cannot Be Deleted
    # ------------------------------------------------------------------

    def test_static_lifetime_and_cannot_delete(self) -> None:
        code = """
        `counter = static Nat 0;
        `lt = counter.lifetime;
        `inc = { : counter +:= 1; counter.get };
        `a = inc();
        `b = inc();
        `alive = counter.isAlive;
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("lt"), T.SingletonType(T.STRING, "static"))
        self.assertEqual(r.get("a"), T.make_number_singleton(1))
        self.assertEqual(r.get("b"), T.make_number_singleton(2))
        self.assertEqual(r.get("alive"), T.SingletonType(T.BOOL, True))

        r_del = O.compile_and_run_source("`s = static Nat 10; delete(s);")
        self.assertTrue(r_del.failed)
        self.assertIn("cannot delete static", r_del.scope.fail_reason)

    # ------------------------------------------------------------------
    # 5. `local`: Lexical Block-Scoped References & Non-Escape Enforcement
    # ------------------------------------------------------------------

    def test_local_safe_use_and_non_escape(self) -> None:
        code = """
        `compute = { Nat`n :
            `acc = local Nat n;
            `lt = acc.lifetime;
            acc +:= 10;
            acc ×:= 2;
            (acc.get, lt)
        };
        `res1 = compute 5;
        `res2 = compute 1;
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(
            r.get("res1"),
            T.make_tuple_type([T.make_number_singleton(30), T.SingletonType(T.STRING, "local")]),
        )
        self.assertEqual(
            r.get("res2"),
            T.make_tuple_type([T.make_number_singleton(22), T.SingletonType(T.STRING, "local")]),
        )

        # Cannot manually delete a `local` reference
        r_del = O.compile_and_run_source("`f = { : `x = local Nat 5; delete(x); 0 }; `v = f();")
        self.assertTrue(r_del.failed)
        self.assertIn("cannot delete local", r_del.scope.fail_reason)

        # Direct return of `local` Assignable fails with escape error
        r_esc1 = O.compile_and_run_source("`leak = { : `x = local Nat 5; x }; `v = leak();")
        self.assertTrue(r_esc1.failed)
        self.assertIn("escape error", r_esc1.scope.fail_reason)

        # Return of `local` Pointer view fails with escape error
        r_esc2 = O.compile_and_run_source("`leak = { : `x = local Pointer(Nat) 5; x }; `v = leak();")
        self.assertTrue(r_esc2.failed)
        self.assertIn("escape error", r_esc2.scope.fail_reason)

        # Return of `local` pointer nested inside a tuple or list fails with escape error
        r_esc3 = O.compile_and_run_source("`leak = { : `x = local Pointer(Nat) 5; (1, x) }; `v = leak();")
        self.assertTrue(r_esc3.failed)
        self.assertIn("escape error", r_esc3.scope.fail_reason)

        # Storing a `local` pointer into an outer heap Pointer(Pointer(Nat)) fails with escape error!
        r_esc4 = O.compile_and_run_source("""
        `pInit = new Pointer(Nat) 0;
        `outer = new Pointer(Pointer(Nat)) pInit;
        `smuggle = { : `loc = local Pointer(Nat) 99; outer := loc; 0 };
        `v = smuggle();
        """)
        self.assertTrue(r_esc4.failed)
        self.assertIn("escape error", r_esc4.scope.fail_reason)

        # Storing a `local` pointer into a `static` slot fails with escape error!
        r_esc5 = O.compile_and_run_source("""
        `pInit = static Pointer(Nat) 0;
        `st = static Pointer(Pointer(Nat)) pInit;
        `smuggle = { : `loc = local Pointer(Nat) 77; st := loc; 0 };
        `v = smuggle();
        """)
        self.assertTrue(r_esc5.failed)
        self.assertIn("escape error", r_esc5.scope.fail_reason)

        # Closure capturing a `local` ref and called AFTER the block exits fails with use-after-free!
        r_uaf_closure = O.compile_and_run_source("""
        `mkThunk = { : `x = local Nat 42; { : x.get } };
        `thunk = mkThunk();
        `boom = thunk();
        """)
        self.assertTrue(r_uaf_closure.failed)
        self.assertIn("use-after-free", r_uaf_closure.scope.fail_reason)

    # ------------------------------------------------------------------
    # 6. Scoped Regions (`withRegion`): Cyclic/Aliased Graphs & O(1) Bulk Free
    # ------------------------------------------------------------------

    def test_with_region_cyclic_aliasing_nested_and_non_escape(self) -> None:
        # Cyclic / aliased pointer graph inside a region, returning a pure Nat sum!
        code = """
        `total = withRegion { Region`r :
            `a = r.new(Pointer(Nat), 10);
            `b = regionNew(r, Pointer(Nat), 25);
            `lt = a.lifetime;
            # Aliased pointer-to-pointer inside the SAME region (zero borrow-checker friction!)
            `p1 = r.new(Pointer(Pointer(Nat)), a);
            `p2 = r.new(Pointer(Pointer(Nat)), b);
            `p1Alias = p1;
            p1 := b;
            p2 := a;
            # Mutate through aliased handles in the region
            p1Alias.get +:= 5;          # b becomes 30
            p2.get +:= 2;               # a becomes 12
            (a.get + b.get, lt)
        };
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(
            r.get("total"),
            T.make_tuple_type([T.make_number_singleton(42), T.SingletonType(T.STRING, "region")]),
        )

        # Nested regions: outer region pointer CAN be stored inside inner region slot,
        # while inner region pointer CANNOT be stored into outer region slot!
        code_nested_ok = """
        `ans = withRegion { `outer :
            `a = outer.new(Pointer(Nat), 100);
            `innerRes = withRegion { `inner :
                `pIn = inner.new(Pointer(Pointer(Nat)), a);
                pIn.get +:= 23;
                pIn.get.get
            };
            a.get + innerRes
        };
        """
        r_nok = O.compile_and_run_source(code_nested_ok)
        self.assertFalse(r_nok.failed, r_nok.scope.fail_reason)
        self.assertEqual(r_nok.get("ans"), T.make_number_singleton(246))

        # Inner region pointer stored into outer region slot MUST FAIL escape check!
        r_nbad = O.compile_and_run_source("""
        `ans = withRegion { `outer :
            `a = outer.new(Pointer(Nat), 1);
            `slot = outer.new(Pointer(Pointer(Nat)), a);
            withRegion { `inner :
                `b = inner.new(Pointer(Nat), 2);
                slot := b;
                0
            }
        };
        """)
        self.assertTrue(r_nbad.failed)
        self.assertIn("escape error", r_nbad.scope.fail_reason)

        # Returning a region pointer from `withRegion` MUST FAIL escape check!
        r_esc_ret = O.compile_and_run_source("""
        `leaked = withRegion { `r : r.new(Pointer(Nat), 7) };
        """)
        self.assertTrue(r_esc_ret.failed)
        self.assertIn("escape error", r_esc_ret.scope.fail_reason)

        # Returning the Region handle `r` itself from `withRegion` MUST FAIL escape check!
        r_esc_handle = O.compile_and_run_source("""
        `leakedR = withRegion { `r : r };
        """)
        self.assertTrue(r_esc_handle.failed)
        self.assertIn("escape error", r_esc_handle.scope.fail_reason)

        # Storing a region pointer into an outer heap slot MUST FAIL escape check!
        r_esc_heap = O.compile_and_run_source("""
        `initP = new Pointer(Nat) 0;
        `heapBox = new Pointer(Pointer(Nat)) initP;
        `ans = withRegion { `r :
            `rp = r.new(Pointer(Nat), 99);
            heapBox := rp;
            0
        };
        """)
        self.assertTrue(r_esc_heap.failed)
        self.assertIn("escape error", r_esc_heap.scope.fail_reason)

        # Cannot manually `delete` a region pointer
        r_del_reg = O.compile_and_run_source("""
        `ans = withRegion { `r :
            `rp = r.new(Pointer(Nat), 99);
            delete(rp);
            0
        };
        """)
        self.assertTrue(r_del_reg.failed)
        self.assertIn("cannot delete region", r_del_reg.scope.fail_reason)

        # Closure capturing a region pointer called AFTER `withRegion` exits -> use-after-free!
        r_uaf_reg = O.compile_and_run_source("""
        `thunk = withRegion { `r :
            `rp = r.new(Pointer(Nat), 55);
            { : rp.get }
        };
        `boom = thunk();
        """)
        self.assertTrue(r_uaf_reg.failed)
        self.assertIn("use-after-free", r_uaf_reg.scope.fail_reason)

    # ------------------------------------------------------------------
    # 7. Local Effect Encapsulation: promoting `~>>` to `=>>` (and `~>` to `=>`)
    # ------------------------------------------------------------------

    def test_local_effect_encapsulation_promotes_action_to_pure(self) -> None:
        # User's exact motivating example: `sum` uses `local Nat 0` + `for` + `+:=`,
        # does not touch outer state or caller's TimeOrder, and auto-derefs `s` to `Nat`!
        code = """
        `sum = { List(Nat)`l ~>> Nat :
            `s = local Nat 0;
            for `i in l do s +:= i od;
            s
        };
        # Promoted automatically from `~>>` to pure `=>>`!
        `sumPure : List(Nat) =>> Nat = sum;
        `ans1 = sum([1, 2, 3, 4, 5]);

        # Can also write `=>>` directly and call it inside a PURE `{' ... }` stream!
        `sumDirect = { List(Nat)`l =>> Nat :
            `s = local Nat 0;
            for `i in l do s +:= i od;
            s
        };
        `streamOfSums = {' Nat :
            yield(sum([1, 2, 3]));
            yield(sumDirect([10, 20, 30]))
        };
        `resList = streamOfSums.toList;

        # Scoped `withRegion` inside `~>>` also promotes cleanly to pure `=>>`!
        `viaRegion = { Nat`n ~>> Nat :
            withRegion { `r :
                `a = r.new(Nat, n);
                a +:= 7;
                a.get
            }
        };
        `viaRegionPure : Nat =>> Nat = viaRegion;
        `ans2 = viaRegion(5);
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("sum").arrow.kind, "=>>")
        self.assertEqual(r.get("viaRegion").arrow.kind, "=>>")
        self.assertEqual(r.get("ans1"), T.make_number_singleton(15))
        self.assertEqual(r.get("ans2"), T.make_number_singleton(12))
        self.assertEqual(
            r.get("resList").value,
            (T.make_number_singleton(6), T.make_number_singleton(60)),
        )
        # Private TimeOrder does NOT leak into caller's state_trace!
        self.assertEqual(len(r.engine.state_trace), 0)

        # Counterexamples that MUST NOT be promoted to `=>>`:
        # 1. Mutating an outer Assignable stays `~>>`
        r_outer = O.compile_and_run_source("""
        `g = new Nat 0;
        `impure = { Nat`n ~>> Nat : g +:= n; g.get };
        `bad : Nat =>> Nat = impure;
        """)
        self.assertTrue(r_outer.failed)

        # 2. Taking an Assignable parameter stays `~>>`
        r_param = O.compile_and_run_source("""
        `inc = { Assignable(Nat)`c ~>> Nat : c +:= 1; c.get };
        `bad : Assignable(Nat) =>> Nat = inc;
        """)
        self.assertTrue(r_param.failed)

        # 3. Allocating global `new` or `static` stays `~>>`
        r_heap = O.compile_and_run_source("""
        `mk = { Nat`n ~>> Nat : `h = new Nat n; h.get };
        `bad : Nat =>> Nat = mk;
        """)
        self.assertTrue(r_heap.failed)


if __name__ == "__main__":
    unittest.main()
