"""tests/test_streams.py -- Tests for Wombat4 Lazy Streams (`{'` pure, `{~'` action), `yield`, and `for`:
  1. Pure `{' X : ... yield(x) ... }`: `.toList`, `.next`, `s()`, `.isEmpty`, referential transparency,
     `for `x in s do ... od`, typed `for Nat`x in s do ... od`, and `for` over `List`.
  2. Lazy infinite streams (`natsFrom` with tail-optimized `yieldFrom`), lazy `for`-composition
     (`mapStream`, `filterStream` with total `~` guards), `take`, and `takeStream`.
  3. Side-effectful `{~' X : ... }`: `ActionStream(X)`, `Stream(X) isa ActionStream(X)`, `TimeOrder`
     sequencing with `for ... do sum +:= x od`, and transactional rollback on failed `~`.
  4. Static purity enforcement: `{'` rejects any side effect or consuming an `ActionStream` (must use `{~'`).
  5. Static non-failing totality enforcement: both `{'` and `{~'` reject `@⊥`, unguarded guards,
     partial `=>`/`~>` calls, partial final `~` fallbacks, and guards after `yield`.
  6. Runtime error integrity: a runtime failure inside a generator (e.g., use-after-free in `{~'`)
     propagates as a hard failure and is NEVER swallowed as normal end-of-stream.
"""

import os
import sys
import unittest

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.join(ROOT, "src"))

import wops as O
import wtype as T


class TestStreamsYieldAndFor(unittest.TestCase):
    # ------------------------------------------------------------------
    # 1. Basic pure stream: yield, .toList, .next, s(), .isEmpty, for
    # ------------------------------------------------------------------

    def test_pure_stream_basic_stepping_and_for_consumption(self) -> None:
        code = """
        `s : Stream(Nat) = {' Nat :
            yield(10);
            yield(20);
            yield(30)
        };
        `emptyStream = {' Nat : unit };
        `emptyFlag = emptyStream.isEmpty;
        `nonEmptyFlag = s.isEmpty;
        `asList = s.toList;

        # Stream(X) = Unit => X * Stream(X): stepping via `.next` and `s()`
        (`first, `s1) = s.next;
        (`firstAgain, `s1Again) = s();          # Referential transparency: pure `s` replays cleanly!
        (`second, `s2) = s1.next;
        (`third, `s3) = s2();
        `endEmpty = s3.isEmpty;

        # `for` loop consuming Stream (untyped & typed binders) and List
        `doubled = for `x in s do x × 2 od;
        `plusOne = for Nat`n in s do n + 1 od;
        `fromList = for `k in [1, 2, 3] do k × k od;
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("emptyFlag"), T.SingletonType(T.BOOL, True))
        self.assertEqual(r.get("nonEmptyFlag"), T.SingletonType(T.BOOL, False))
        self.assertEqual(r.get("endEmpty"), T.SingletonType(T.BOOL, True))
        self.assertEqual(r.get("first"), T.make_number_singleton(10))
        self.assertEqual(r.get("firstAgain"), T.make_number_singleton(10))
        self.assertEqual(r.get("second"), T.make_number_singleton(20))
        self.assertEqual(r.get("third"), T.make_number_singleton(30))
        self.assertEqual(
            r.get("asList").value,
            (T.make_number_singleton(10), T.make_number_singleton(20), T.make_number_singleton(30)),
        )
        self.assertEqual(
            r.get("doubled").value,
            (T.make_number_singleton(20), T.make_number_singleton(40), T.make_number_singleton(60)),
        )
        self.assertEqual(
            r.get("plusOne").value,
            (T.make_number_singleton(11), T.make_number_singleton(21), T.make_number_singleton(31)),
        )
        self.assertEqual(
            r.get("fromList").value,
            (T.make_number_singleton(1), T.make_number_singleton(4), T.make_number_singleton(9)),
        )

        # Stepping an exhausted stream fails cleanly (matching `Unit => X * Stream(X)`)
        r_exh = O.compile_and_run_source("`e = {' Nat : unit }; `boom = e.next;")
        self.assertTrue(r_exh.failed)
        self.assertIn("exhausted", r_exh.scope.fail_reason)

    # ------------------------------------------------------------------
    # 2. Infinite lazy streams, `yieldFrom`, lazy `for` map/filter, `take`
    # ------------------------------------------------------------------

    def test_infinite_lazy_streams_map_filter_and_take(self) -> None:
        code = """
        `natsFrom = { Nat`n =>> Stream(Nat) :
            {' Nat :
                yield(n);
                yieldFrom(natsFrom(n + 1))
            }
        };

        `squares = { Stream(Nat)`s =>> Stream(Nat) :
            {' Nat :
                for `x in s do
                    yield(x × x)
                od
            }
        };

        # Total guarded filter using `~` fallback (every element either yields or returns `unit`)
        `gtTwo = { Stream(Nat)`s =>> Stream(Nat) :
            {' Nat :
                for `x in s do
                    (x | ({ : $ > 2; yield($) } ~ { : unit }))
                od
            }
        };

        `firstFive = take(5, natsFrom(0));
        `firstFourSq = take(4, squares(gtTwo(natsFrom(0))));
        `viaTakeStream = for `v in takeStream(3, natsFrom(10)) do v + 5 od;
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(
            r.get("firstFive").value,
            tuple(T.make_number_singleton(i) for i in (0, 1, 2, 3, 4)),
        )
        self.assertEqual(
            r.get("firstFourSq").value,
            tuple(T.make_number_singleton(i * i) for i in (3, 4, 5, 6)),
        )
        self.assertEqual(
            r.get("viaTakeStream").value,
            tuple(T.make_number_singleton(i) for i in (15, 16, 17)),
        )

    # ------------------------------------------------------------------
    # 3. Side-effectful action streams (`{~'`), `TimeOrder`, & rollback
    # ------------------------------------------------------------------

    def test_action_stream_time_order_subtyping_and_rollback(self) -> None:
        code = """
        `counter = new Nat 0;
        `ticks : ActionStream(Nat) = {~' Nat :
            counter +:= 1; yield(counter.get);
            counter +:= 1; yield(counter.get);
            counter +:= 1; yield(counter.get)
        };

        # Pure Stream(Nat) isa ActionStream(Nat)
        `pureS : ActionStream(Nat) = {' Nat : yield(100); yield(200) };

        `acc = new Nat 0;
        for `v in ticks do
            acc +:= v
        od;
        `sumTicks = acc.get;           # 1 + 2 + 3 = 6
        `countAfter = counter.get;     # 3

        # Imperative accumulation over a pure stream
        for `p in pureS do
            acc +:= p
        od;
        `sumAll = acc.get;             # 6 + 100 + 200 = 306

        # Transactional rollback when a failing `~` branch pulls from an ActionStream!
        `tryPullFail = { :
            `t2 = {~' Nat : counter +:= 100; yield(counter.get) };
            for `z in t2 do z od;
            @⊥
        } ~ { : counter.get };
        `countAfterRollback = tryPullFail();   # 3 (not 103!)
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("sumTicks"), T.make_number_singleton(6))
        self.assertEqual(r.get("countAfter"), T.make_number_singleton(3))
        self.assertEqual(r.get("sumAll"), T.make_number_singleton(306))
        self.assertEqual(r.get("countAfterRollback"), T.make_number_singleton(3))

    # ------------------------------------------------------------------
    # 4. Static purity enforcement: `{'` MUST NOT have side effects (use `{~'`)
    # ------------------------------------------------------------------

    def test_pure_stream_rejects_side_effects(self) -> None:
        # Mutating an Assignable inside `{'` -> MUST FAIL
        r1 = O.compile_and_run_source("""
        `c = new Nat 0;
        `bad = {' Nat : c +:= 1; yield(1) };
        """)
        self.assertTrue(r1.failed)
        self.assertIn("{~'", r1.scope.fail_reason)

        # Allocating `new` or `local` inside `{'` -> MUST FAIL
        r2 = O.compile_and_run_source("`bad = {' Nat : `x = new Nat 1; yield(1) };")
        self.assertTrue(r2.failed)
        self.assertIn("{~'", r2.scope.fail_reason)

        r3 = O.compile_and_run_source("`bad = {' Nat : `x = local Nat 1; yield(1) };")
        self.assertTrue(r3.failed)
        self.assertIn("{~'", r3.scope.fail_reason)

        # Consuming an `ActionStream` inside a pure `{'` -> MUST FAIL
        r4 = O.compile_and_run_source("""
        `c = new Nat 0;
        `actS = {~' Nat : c +:= 1; yield(c.get) };
        `bad = {' Nat : for `x in actS do yield(x) od };
        """)
        self.assertTrue(r4.failed)
        self.assertIn("{~'", r4.scope.fail_reason)

        # `ActionStream(Nat)` is NOT a subtype of pure `Stream(Nat)`
        r5 = O.compile_and_run_source("""
        `c = new Nat 0;
        `bad : Stream(Nat) = {~' Nat : c +:= 1; yield(c.get) };
        """)
        self.assertTrue(r5.failed)

    # ------------------------------------------------------------------
    # 5. Static non-failing totality enforcement on generator bodies
    # ------------------------------------------------------------------

    def test_stream_generator_body_must_be_unable_to_fail(self) -> None:
        # `@⊥` inside `{'` or `{~'` -> REJECTED statically
        r_bot = O.compile_and_run_source("`s = {' Nat : yield(1); @⊥ };")
        self.assertTrue(r_bot.failed)
        self.assertIn("total", r_bot.scope.fail_reason)

        r_bot_act = O.compile_and_run_source("`s = {~' Nat : yield(1); @⊥ };")
        self.assertTrue(r_bot_act.failed)
        self.assertIn("total", r_bot_act.scope.fail_reason)

        # Unguarded fail-or-left comparison (`>`) -> REJECTED statically
        r_cmp = O.compile_and_run_source("""
        `f = { Nat`n =>> Stream(Nat) : {' Nat : n > 0; yield(n) } };
        `s = f 5;
        """)
        self.assertTrue(r_cmp.failed)
        self.assertIn("total", r_cmp.scope.fail_reason)

        # Unguarded equality constraint (`n = 0`) -> REJECTED statically
        r_eq = O.compile_and_run_source("""
        `f = { Nat`n =>> Stream(Nat) : {' Nat : n = 0; yield(n) } };
        `s = f 0;
        """)
        self.assertTrue(r_eq.failed)
        self.assertIn("total", r_eq.scope.fail_reason)

        # Calling a partial procedure (`=>`) directly without `~` or `Totalise` -> REJECTED statically
        r_part = O.compile_and_run_source("""
        `pred = { Nat`n => Nat : n > 0; n - 1 };
        `f = { Nat`n =>> Stream(Nat) : {' Nat : yield(pred(n)) } };
        `s = f 5;
        """)
        self.assertTrue(r_part.failed)
        self.assertIn("partial", r_part.scope.fail_reason)

        # Calling `delete` (`~>`) directly inside `{~'` without fallback -> REJECTED statically
        r_del = O.compile_and_run_source("""
        `p = new Pointer(Nat) 1;
        `s = {~' Nat : delete(p); yield(1) };
        """)
        self.assertTrue(r_del.failed)
        self.assertIn("partial", r_del.scope.fail_reason)

        # Guard AFTER `yield` inside left branch of `~` -> REJECTED statically
        r_after_y = O.compile_and_run_source("""
        `f = { Nat`n =>> Stream(Nat) :
            {' Nat : ({ : yield(1); n = 0 } ~ { : unit })(unit) }
        };
        `s = f 5;
        """)
        self.assertTrue(r_after_y.failed)
        self.assertIn("total", r_after_y.scope.fail_reason)

        # Final branch of `~` is itself partial (can still fail) -> REJECTED statically
        r_non_tot_fb = O.compile_and_run_source("""
        `f = { Nat`n =>> Stream(Nat) :
            {' Nat : ({ : n = 0; yield(1) } ~ { : n = 1; yield(2) })(unit) }
        };
        `s = f 5;
        """)
        self.assertTrue(r_non_tot_fb.failed)
        self.assertIn("total", r_non_tot_fb.scope.fail_reason)

        # Unguarded division `/` (partial: division by zero can fail) -> REJECTED statically
        r_div = O.compile_and_run_source("""
        `f = { Nat`n =>> Stream(Rational) : {' Rational : yield(1 / n) } };
        `s = f 2;
        """)
        self.assertTrue(r_div.failed)
        self.assertIn("partial", r_div.scope.fail_reason)

        # Calling `yield` outside any stream generator -> REJECTED cleanly
        r_out = O.compile_and_run_source("`x = yield(42);")
        self.assertTrue(r_out.failed)
        self.assertIn("stream generator", r_out.scope.fail_reason)

    # ------------------------------------------------------------------
    # 6. Runtime Error Integrity: error inside generator NEVER becomes end-of-stream!
    # ------------------------------------------------------------------

    def test_runtime_error_inside_generator_propagates_never_silently_ends(self) -> None:
        # Use-after-free inside `{~'` MUST propagate as failure in `for`, NOT silently end the stream!
        r_uaf = O.compile_and_run_source("""
        `p = new Pointer(Nat) 42;
        `s = {~' Nat : yield(1); yield(p.get) };
        delete(p);
        `xs = for `v in s do v od;
        """)
        self.assertTrue(r_uaf.failed)
        self.assertIn("use-after-free", r_uaf.scope.fail_reason)


if __name__ == "__main__":
    unittest.main()
