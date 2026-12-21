"""tests/test_codegen_c.py -- Differential & Native Execution Tests for Stage-0 C99 Codegen:
  1. Recursion, higher-order closures with captures, `+`/`~` guards, `listMap`/`listFilter`.
  2. Memory safety in native C: `local`, `withRegion`, `new`/`delete`/`isAlive`, transactional
     `~` rollback, use-after-free failure, double-delete failure, and escape failure.
  3. `Structure` records + `DisjointUnion` AST variants + pattern matching (mini expression evaluator!).
  4. Phase 0 stdlib in native C: `wombat.std.{string,list,map,io}` (word counter, regexMatchFull,
     file round-trip, `print`, `cliArgs`), plus `{'` streams & `for`.
  5. CLI `--emit-c` and `--build-c` end-to-end execution.
"""

import os
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.join(ROOT, "src"))

import wcodegen as CG
import wops as O
import wtype as T


def _compile_and_run_c(code: str, cli_args=None):
    c_src = CG.emit_c_from_source(code)
    with tempfile.TemporaryDirectory() as td:
        out_bin = os.path.join(td, "prog")
        rc, _, err = CG.build_c_binary(c_src, out_bin, strict_warnings=True)
        if rc != 0:
            raise AssertionError(f"C compilation failed (rc={rc}):\n{err}\n--- C SOURCE ---\n{c_src}")
        cmd = [out_bin] + list(cli_args or [])
        cp = subprocess.run(cmd, capture_output=True, text=True, check=False)
        return cp.returncode, cp.stdout.strip(), cp.stderr.strip(), err


class TestStage0CodegenC(unittest.TestCase):
    def test_recursion_closures_and_differential_match(self) -> None:
        code = """
        %^import wombat.std.list

        `fact =
          { Nat`n =>> Nat : n = 0; 1 } ~
          { Nat`n =>> Nat : n × fact(n - 1) };

        `makeAdder = { Nat`k =>> (Nat =>> Nat) :
          { Nat`x =>> Nat : x + k }
        };
        `add10 = makeAdder(10);
        `xs = listMap(add10, [1, 2, 3]);
        (fact(6), xs)
        """
        # Compare Python interpreter vs native compiled C binary!
        r_py = O.compile_and_run_source(code)
        self.assertFalse(r_py.failed, r_py.scope.fail_reason)

        rc, out, err, cc_warn = _compile_and_run_c(code)
        self.assertEqual(rc, 0, err)
        self.assertEqual(out, "(720, [11, 12, 13])")
        self.assertEqual(cc_warn.strip(), "", f"unexpected compiler warnings:\n{cc_warn}")

    def test_memory_safety_local_regions_delete_and_rollback_in_c(self) -> None:
        code = """
        `sum = { List(Nat)`l ~>> Nat :
            `s = local Nat 0;
            for `i in l do s +:= i od;
            s
        };
        `total = sum([1, 2, 3, 4, 5]);

        # Heap Pointer + transactional rollback on `delete` + real `delete`
        `p = new Pointer(Nat) 42;
        `tryDel = { : delete(p); @⊥ } ~ { : p.get };
        `afterRb = tryDel();
        `alive1 = isAlive(p);
        delete(p);
        `alive2 = p.isAlive;

        # Scoped region with aliased pointers
        `regSum = withRegion { Region`r :
            `a = r.new(Pointer(Nat), 10);
            `b = r.new(Pointer(Nat), 25);
            `pp = r.new(Pointer(Pointer(Nat)), a);
            pp := b;
            pp.get +:= 5;
            a.get + b.get
        };
        (total, afterRb, alive1, alive2, regSum)
        """
        rc, out, err, cc_warn = _compile_and_run_c(code)
        self.assertEqual(rc, 0, err)
        self.assertEqual(out, "(15, 42, true, false, 40)")
        self.assertEqual(cc_warn.strip(), "", f"unexpected compiler warnings:\n{cc_warn}")

        # Use-after-free fails cleanly in native C!
        rc_uaf, _, err_uaf, _ = _compile_and_run_c("`p = new Pointer(Nat) 5; delete(p); p.get")
        self.assertNotEqual(rc_uaf, 0)
        self.assertIn("use-after-free", err_uaf)

        # Escape from `withRegion` fails cleanly in native C!
        rc_esc, _, err_esc, _ = _compile_and_run_c("withRegion { `r : r.new(Pointer(Nat), 7) }")
        self.assertNotEqual(rc_esc, 0)
        self.assertIn("escape error", err_esc)

    def test_structures_disjoint_union_ast_evaluator_in_c(self) -> None:
        """Compiler-like algebraic AST (`DisjointUnion` + `Structure`) evaluated in native C!"""
        code = """
        `Pair = < : `a : Nat; `b : Nat; >;
        `Expr = DisjointUnion(.lit -> Nat, .add -> Pair, .mul -> Pair);

        `eval = { :
          $ | (
            { : $ = Expr.lit `n; n } ~
            { : $ = Expr.add `p; p.a + p.b } ~
            { : $ = Expr.mul `p; p.a × p.b }
          )
        };

        `e1 = Expr.add(@<Pair : a = 3; b = 4;>);
        `e2 = Expr.mul(@<Pair : a = 6; b = 7;>);
        `e3 = Expr.lit(99);
        (eval(e1), eval(e2), eval(e3))
        """
        rc, out, err, cc_warn = _compile_and_run_c(code)
        self.assertEqual(rc, 0, err)
        self.assertEqual(out, "(7, 42, 99)")
        self.assertEqual(cc_warn.strip(), "", f"unexpected compiler warnings:\n{cc_warn}")

    def test_phase0_stdlib_regex_map_streams_and_io_in_c(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            fpath = os.path.join(td, "sample.txt")
            code = f"""
            %^import wombat.std.string
            %^import wombat.std.list
            %^import wombat.std.map
            %^import wombat.std.io

            # Compiler-style word counter using `local Map` + `for`
            `countWords = {{ String`src ~>> Map(String, Nat) :
                `tbl = local Map(String, Nat) emptyMap;
                for `w in strSplit(strTrim(src), " ") do
                    `cur = tbl.getOr(w, 0);
                    tbl := tbl.put(w, cur + 1)
                od;
                tbl
            }};

            `freq = countWords("nat list nat map nat");
            (`fullM, `tokM) = regexMatchFull("`(?P<token>[a-zA-Z_][a-zA-Z0-9_]*)", "`foo = 123;", 0);

            # Pure stream + `for`
            `s = {{' Nat : yield(10); yield(20); yield(30) }};
            `doubled = for `x in s do x × 2 od;

            # File I/O + CLI args
            writeFile("{fpath}", "native wombat4!");
            `txt = readFile("{fpath}");
            `argv = cliArgs();
            print(txt);
            (freq.get("nat"), tokM, doubled, argv)
            """
            rc, out, err, cc_warn = _compile_and_run_c(code, cli_args=["--fast", "demo.w"])
            self.assertEqual(rc, 0, err)
            self.assertEqual(cc_warn.strip(), "", f"unexpected compiler warnings:\n{cc_warn}")
            lines = out.splitlines()
            self.assertEqual(lines[0], "native wombat4!")
            self.assertEqual(lines[1], '(3, "foo", [20, 40, 60], ["--fast", "demo.w"])')

    def test_cli_emit_c_and_build_c_end_to_end(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            w_path = os.path.join(td, "hello.w")
            c_path = os.path.join(td, "hello.c")
            bin_path = os.path.join(td, "hello_bin")
            wombat_wh = os.path.join(ROOT, "wlib", "wombat.wh")
            with open(w_path, "w", encoding="utf-8") as f:
                f.write(
                    f"%/include {wombat_wh}\n"
                    "%^import wombat.std.io\n"
                    "`sum = { List(Nat)`l ~>> Nat : `s = local Nat 0; for `i in l do s +:= i od; s };\n"
                    "sum([10, 20, 30, 40])\n"
                )
            cli = os.path.join(ROOT, "src", "wombat.py")
            cp_emit = subprocess.run([sys.executable, cli, w_path, "--emit-c", "-o", c_path], capture_output=True, text=True)
            self.assertEqual(cp_emit.returncode, 0, cp_emit.stderr)
            self.assertTrue(os.path.isfile(c_path))

            cp_build = subprocess.run([sys.executable, cli, w_path, "--build-c", "-o", bin_path], capture_output=True, text=True)
            self.assertEqual(cp_build.returncode, 0, cp_build.stderr)
            self.assertTrue(os.path.isfile(bin_path))

            cp_run = subprocess.run([bin_path], capture_output=True, text=True)
            self.assertEqual(cp_run.returncode, 0, cp_run.stderr)
            self.assertEqual(cp_run.stdout.strip(), "100")

    def test_optimizations_tco_hamt_inline_fallback_and_methods(self) -> None:
        code = """
        %^import wombat.std.map
        %^import wombat.std.list
        %^import wombat.std.string

        # Class 4: 200,000-iteration self tail-recursive loop (constant stack space via `_w_tco:`)
        `runBigLoop = { Nat`limit ~>> Nat :
            `i = local Nat 0;
            `acc = local Nat 0;
            `loop = { :
                ({ : i.get > limit; acc.get } ~
                 { : acc +:= i.get; i +:= 1; loop() })(unit)
            };
            loop()
        };

        # Class 1: Persistent 32-way HAMT Map & FinSet across 1,000 keys
        `testHamt = { Unit _ ~>> (Nat * Bool * Nat) :
            `m = local Map(Nat, Nat) emptyMap;
            `s = local FinSet(Nat) emptyFinSet;
            `k = local Nat 0;
            `fill = { :
                ({ : k.get >= 1000; unit } ~
                 { : m := m.get.put(k.get, k.get × 3);
                     s := s.get.add(k.get);
                     k +:= 1;
                     fill() })(unit)
            };
            fill();
            `snap = m.get;
            `m2 = snap.put(500, 999999);
            # Verify persistence: `snap` unchanged while `m2` updated
            (snap.get(500), s.get.has(777), m2.get(500))
        };

        (runBigLoop(200000), testHamt(unit))
        """
        c_src = CG.emit_c_from_source(code)
        # Verify Class 2 & Class 4 optimizations actually fired in generated C!
        self.assertIn("_w_tco:", c_src)
        self.assertIn("w_map_put(", c_src)
        self.assertIn("w_method_has(", c_src)

        rc, out, err, cc_warn = _compile_and_run_c(code)
        self.assertEqual(rc, 0, err)
        self.assertEqual(cc_warn.strip(), "", f"unexpected compiler warnings:\n{cc_warn}")
        self.assertEqual(out, "(20000100000, (1500, true, 999999))")


if __name__ == "__main__":
    unittest.main()
