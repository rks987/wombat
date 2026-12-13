# test_tla_checker.py -- Chunk 5c Tests: Executable TLA+ Trace Monitor & Mini-TLC Model Checker
#
# Verifies:
#   1. Runtime Trace Monitor (`wtla.check_trace_property`) over Chunk 5a `Engine.state_trace`:
#        □%, ◇%, ◇□%, □◇%, ↝%, Until%, WeakUntil% (both passing and failing traces).
#   2. Mini-TLC finite-state model checking directly on Wombat4 TLA+ specs:
#        - Verbatim `CounterSpec` extracted from `docs/techSpec.typ` (with & without WF%),
#        - Minimal safety counterexample trace discovery (`n <= 5` -> length-7 trace to `n=6`),
#        - Peterson's 2-process Mutex (`examples/tla_counter_and_mutex.w`: safety & starvation freedom),
#        - Buggy mutex safety violation discovery (`pc1 = "cs" And% pc2 = "cs"`),
#        - Missing fairness starvation lasso counterexample,
#        - Strong Fairness (`SF%`) vs Weak Fairness (`WF%`) textbook distinction.
#   3. CLI `--check-tla` integration (`src/wombat.py`).

import io
import os
import sys
import tempfile
import unittest
from contextlib import redirect_stdout

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src"))
sys.path.insert(0, os.path.join(ROOT, "tests"))

import compiler
import wops as O
import wtla as TLA
import wombat as CLI


def _check_wombat_tla(code: str) -> TLA.TlaFileReport:
    wombat_wh = os.path.abspath(os.path.join(ROOT, "wlib", "wombat.wh"))
    temporal_wh = os.path.abspath(os.path.join(ROOT, "wlib", "spec", "temporal.wh"))
    with tempfile.NamedTemporaryFile("w", suffix=".w", delete=False, encoding="utf-8") as tf:
        tf.write(f"%/include {wombat_wh}\n%/include {temporal_wh}\n{code}\n")
        tmp_path = tf.name
    try:
        ast = compiler.parse_file(tmp_path)
        return TLA.check_tla_ast(ast)
    finally:
        os.unlink(tmp_path)


class TestRuntimeTraceMonitor(unittest.TestCase):
    def test_monitor_all_temporal_operators_on_action_trace(self) -> None:
        code = """
        `c = new Nat 0;
        c +:= 1;
        c +:= 2;
        c +:= 3;
        c +:= 4;
        c : Nat
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)
        trace = r.engine.state_trace
        # Observed values of `c`: [0, 1, 3, 6, 10]
        self.assertEqual(len(trace), 5)

        le10 = TLA.StatePred(lambda s: s.get("c") <= 10, "c <= 10")
        le5 = TLA.StatePred(lambda s: s.get("c") <= 5, "c <= 5")
        eq3 = TLA.StatePred(lambda s: s.get("c") == 3, "c == 3")
        eq6 = TLA.StatePred(lambda s: s.get("c") == 6, "c == 6")
        eq10 = TLA.StatePred(lambda s: s.get("c") == 10, "c == 10")
        eq99 = TLA.StatePred(lambda s: s.get("c") == 99, "c == 99")
        ge6 = TLA.StatePred(lambda s: s.get("c") >= 6, "c >= 6")
        lt6 = TLA.StatePred(lambda s: s.get("c") < 6, "c < 6")
        lt3 = TLA.StatePred(lambda s: s.get("c") < 3, "c < 3")
        eq1 = TLA.StatePred(lambda s: s.get("c") == 1, "c == 1")

        # □% (Always)
        self.assertTrue(TLA.check_trace_property(trace, TLA.Always(le10), "AlwaysLE10").ok)
        res_bad = TLA.check_trace_property(trace, TLA.Always(le5), "AlwaysLE5")
        self.assertFalse(res_bad.ok)
        self.assertEqual(res_bad.failing_index, 3)
        assert res_bad.failing_state is not None
        self.assertEqual(res_bad.failing_state.get("c"), 6)

        # ◇% (Eventually)
        self.assertTrue(TLA.check_trace_property(trace, TLA.Eventually(eq10), "Ev10").ok)
        self.assertFalse(TLA.check_trace_property(trace, TLA.Eventually(eq99), "Ev99").ok)

        # ◇□% (EventuallyAlways) & □◇% (AlwaysEventually)
        self.assertTrue(TLA.check_trace_property(trace, TLA.EventuallyAlways(ge6), "EvAlwGE6").ok)
        self.assertFalse(TLA.check_trace_property(trace, TLA.EventuallyAlways(eq3), "EvAlw3").ok)
        self.assertTrue(TLA.check_trace_property(trace, TLA.AlwaysEventually(ge6), "AlwEvGE6").ok)

        # ↝% (LeadsTo)
        self.assertTrue(TLA.check_trace_property(trace, TLA.LeadsTo(eq3, eq10), "3LeadsTo10").ok)
        res_lt_bad = TLA.check_trace_property(trace, TLA.LeadsTo(eq6, eq1), "6LeadsTo1")
        self.assertFalse(res_lt_bad.ok)
        self.assertEqual(res_lt_bad.failing_index, 3)

        # Until% & WeakUntil%
        self.assertTrue(TLA.check_trace_property(trace, TLA.Until(lt6, eq6, weak=False), "Lt6Until6").ok)
        self.assertFalse(TLA.check_trace_property(trace, TLA.Until(lt3, eq6, weak=False), "Lt3Until6").ok)
        self.assertFalse(TLA.check_trace_property(trace, TLA.Until(le10, eq99, weak=False), "StrongUntil99").ok)
        self.assertTrue(TLA.check_trace_property(trace, TLA.Until(le10, eq99, weak=True), "WeakUntil99").ok)


class TestMiniTlcModelChecker(unittest.TestCase):
    def test_verbatim_techspec_counter_spec_passes_safety_and_liveness(self) -> None:
        """Model-check the verbatim CounterSpec extracted directly from docs/techSpec.typ!"""
        from test_doc_snippets import extract_techspec_blocks

        tla_blocks = [code for _, code in extract_techspec_blocks() if "`CounterSpec :" in code]
        self.assertEqual(len(tla_blocks), 1)
        rep = _check_wombat_tla(tla_blocks[0])
        self.assertTrue(rep.ok, f"errors={rep.errors}, results={rep.results}")
        by_name = {r.property_name: r for r in rep.results}
        self.assertIn("CounterSafe%", by_name)
        self.assertIn("CounterLive%", by_name)
        self.assertEqual(by_name["CounterSafe%"].states_explored, 12)
        self.assertTrue(by_name["CounterSafe%"].ok)
        self.assertTrue(by_name["CounterLive%"].ok)

    def test_counter_without_fairness_fails_liveness_with_stuttering_lasso(self) -> None:
        code = """
        `CounterState = < : `n : Nat; `done : Bool; >;
        `CounterVars = { CounterState`s =>> Nat * Bool : (s.n, s.done) };
        `CounterInit : StateProp(CounterState) =
          { CounterState`s =>> Prop : (s.n =% 0) And% (s.done =% Bool.false) };
        `CounterStep : StepProp(CounterState) =
          { CounterState`s * CounterState`s' =>> Prop :
            ((s.n <% 10) And% (s'.n =% s.n + 1) And% (s'.done =% Bool.false))
            Or%
            ((s.n =% 10) And% (s'.n =% s.n) And% (s'.done =% Bool.true))
          };
        # No WF% fairness! Stuttering forever at n=0 is a valid unfair behavior!
        `UnfairSpec : TempProp(CounterState) = CounterInit And% □%[CounterStep]_CounterVars;
        `Safe% = UnfairSpec Implies% □%{ CounterState`s =>> Prop : s.n <=% 10 };
        `Live% = UnfairSpec Implies% ◇□%{ CounterState`s =>> Prop : s.done =% Bool.true };
        `TooTight% = UnfairSpec Implies% □%{ CounterState`s =>> Prop : s.n <=% 5 };
        """
        rep = _check_wombat_tla(code)
        self.assertEqual(len(rep.errors), 0, rep.errors)
        by_name = {r.property_name: r for r in rep.results}
        self.assertTrue(by_name["Safe%"].ok)

        # Liveness fails with stuttering lasso!
        live = by_name["Live%"]
        self.assertFalse(live.ok)
        self.assertGreaterEqual(len(live.counterexample_stem), 1)
        self.assertGreaterEqual(len(live.counterexample_cycle), 1)
        self.assertEqual(live.counterexample_cycle[0].get("done"), False)

        # Safety `n <= 5` fails with minimal 7-state trace `0 -> 1 -> 2 -> 3 -> 4 -> 5 -> 6`!
        tight = by_name["TooTight%"]
        self.assertFalse(tight.ok)
        self.assertEqual([st.get("n") for st in tight.counterexample_stem], [0, 1, 2, 3, 4, 5, 6])

    def test_example_tla_counter_and_peterson_mutex_all_pass(self) -> None:
        path = os.path.join(ROOT, "examples", "tla_counter_and_mutex.w")
        ast = compiler.parse_file(path)
        rep = TLA.check_tla_ast(ast)
        self.assertTrue(rep.ok, f"errors={rep.errors}, results={rep.results}")
        by_name = {r.property_name: r for r in rep.results}
        self.assertEqual(
            set(by_name.keys()),
            {"CounterSafe%", "CounterLive%", "MutexSafe%", "P1NoStarve%", "P2NoStarve%"},
        )
        self.assertEqual(by_name["MutexSafe%"].states_explored, 20)

    def test_buggy_mutex_catches_mutual_exclusion_violation(self) -> None:
        """Removing Peterson's `turn` guard lets both processes enter CS simultaneously!"""
        code = """
        `St = < : `pc1 : String; `pc2 : String; >;
        `Vars = { St`s =>> String * String : (s.pc1, s.pc2) };
        `Init : StateProp(St) = { St`s =>> Prop : (s.pc1 =% "idle") And% (s.pc2 =% "idle") };
        `Next : StepProp(St) =
          { St`s * St`s' =>> Prop :
            ((s.pc1 =% "idle") And% (s'.pc1 =% "cs") And% (s'.pc2 =% s.pc2))
            Or%
            ((s.pc2 =% "idle") And% (s'.pc2 =% "cs") And% (s'.pc1 =% s.pc1))
          };
        `BuggySpec : TempProp(St) = Init And% □%[Next]_Vars;
        `MutexSafe% = BuggySpec Implies% □%{ St`s =>> Prop : Not%((s.pc1 =% "cs") And% (s.pc2 =% "cs")) };
        """
        rep = _check_wombat_tla(code)
        self.assertEqual(len(rep.errors), 0, rep.errors)
        res = rep.results[0]
        self.assertFalse(res.ok)
        # Minimal 3-state trace: (idle, idle) -> (cs, idle) -> (cs, cs)
        self.assertEqual(len(res.counterexample_stem), 3)
        self.assertEqual(res.counterexample_stem[-1].get("pc1"), "cs")
        self.assertEqual(res.counterexample_stem[-1].get("pc2"), "cs")

    def test_strong_fairness_vs_weak_fairness_distinction(self) -> None:
        """Textbook TLA+ WF% vs SF% distinction:
        Resource oscillates `free <-> busy`; `Acquire` is only enabled when `free`.
          - Under WF%(Acquire): `◇% acquired` FAILS (cycle `free <-> busy` disables Acquire at `busy`!).
          - Under SF%(Acquire): `◇% acquired` PASSES (Acquire is enabled infinitely often on the cycle!).
        """
        code = """
        `ResState = < : `busy : Bool; `acquired : Bool; >;
        `ResVars = { ResState`s =>> Bool * Bool : (s.busy, s.acquired) };
        `ResInit : StateProp(ResState) =
          { ResState`s =>> Prop : (s.busy =% Bool.false) And% (s.acquired =% Bool.false) };
        `Flicker : StepProp(ResState) =
          { ResState`s * ResState`s' =>> Prop :
            ((s.busy =% Bool.false) And% (s'.busy =% Bool.true) And% (s'.acquired =% s.acquired))
            Or%
            ((s.busy =% Bool.true) And% (s'.busy =% Bool.false) And% (s'.acquired =% s.acquired))
          };
        `Acquire : StepProp(ResState) =
          { ResState`s * ResState`s' =>> Prop :
            (s.busy =% Bool.false) And% (s.acquired =% Bool.false)
            And% (s'.busy =% Bool.true) And% (s'.acquired =% Bool.true)
          };
        `ResNext : StepProp(ResState) =
          { ResState`s * ResState`s' =>> Prop : Flicker(s, s') Or% Acquire(s, s') };

        `WeakSpec   : TempProp(ResState) =
          ResInit And% □%[ResNext]_ResVars And% WF%(ResVars, Flicker) And% WF%(ResVars, Acquire);
        `StrongSpec : TempProp(ResState) =
          ResInit And% □%[ResNext]_ResVars And% WF%(ResVars, Flicker) And% SF%(ResVars, Acquire);

        `GotIt : StateProp(ResState) = { ResState`s =>> Prop : s.acquired =% Bool.true };
        `WeakLive%   = WeakSpec   Implies% ◇% GotIt;
        `StrongLive% = StrongSpec Implies% ◇% GotIt;
        """
        rep = _check_wombat_tla(code)
        self.assertEqual(len(rep.errors), 0, rep.errors)
        by_name = {r.property_name: r for r in rep.results}
        # WF% is NOT strong enough -> fails with 2-state flicker cycle!
        self.assertFalse(by_name["WeakLive%"].ok)
        self.assertGreaterEqual(len(by_name["WeakLive%"].counterexample_cycle), 2)
        # SF% IS strong enough -> passes!
        self.assertTrue(by_name["StrongLive%"].ok)

    def test_cli_check_tla_flag(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = CLI.main(
                ["--check-sizes", "--check-tla", os.path.join(ROOT, "examples", "tla_counter_and_mutex.w")]
            )
        self.assertEqual(rc, 0)
        out = buf.getvalue()
        self.assertIn("[tla] OK CounterSafe%", out)
        self.assertIn("[tla] OK MutexSafe%", out)
        self.assertIn("[tla] OK P1NoStarve%", out)
        self.assertIn("[tla] OK P2NoStarve%", out)


if __name__ == "__main__":
    unittest.main()
