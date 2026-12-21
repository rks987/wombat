"""tests/test_std_selfhost.py -- Tests for Phase 0 Self-Hosting Standard Library:
  - `wombat.std.string` (String/Char slicing, splitting, joining, parsing, regex scanning)
  - `wombat.std.list`   (listAppend, listConcat, listReverse, listSlice, listZip, listContains, listMap/Filter)
  - `wombat.std.map`    (persistent Map(K, V), FinSet(K), methods, `for` iteration, local mutable updates)
  - `wombat.std.io`     (readFile, writeFile, fileExists, pathJoin/Dirname, print/eprint, cliArgs, runCmd,
                         and strict Action/purity separation!)
  - Mini self-hosting smoke test: a Wombat4 function lexing a source string into typed tokens
    and building a symbol frequency Map using `local` + `for`, automatically promoted to pure `=>>`!
"""

import os
import sys
import tempfile
import unittest

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.join(ROOT, "src"))

import wops as O
import wtype as T


class TestStdSelfHost(unittest.TestCase):
    def test_std_string_and_regex_scanner(self) -> None:
        code = """
        %^import wombat.std.string

        `s = "  hello,wombat,42  ";
        `tr = strTrim(s);
        `n = tr.length;
        `c0 = tr.charAt(0);
        `sl = tr.slice(0, 5);
        `sw = tr.startsWith("hello");
        `ew = tr.endsWith("42");
        `ct = tr.contains("wombat");
        `idx = indexOf(tr, "wombat");
        `miss = indexOf(tr, "xyz");
        `parts = strSplit(tr, ",");
        `joined = strJoin(" | ", parts);
        `rep = strReplace(tr, "wombat", "w4");
        `codeA = charCode("A");
        `fromA = fromCharCode(65);
        `asStr = toString(123);
        `pNat = parseNat("42");
        `pInt = parseInt("-7");

        # Regex scanning at an arbitrary offset (exactly how `src/lexer.py` matches `%/token`!)
        `src = "`foo = 123;";
        (`fullM, `tokM) = regexMatchFull("`(?P<token>[a-zA-Z_][a-zA-Z0-9_]*)", src, 0);
        `numTok = regexMatchAt("[0-9]+", src, 7);
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("tr"), T.SingletonType(T.STRING, "hello,wombat,42"))
        self.assertEqual(r.get("n"), T.make_number_singleton(15))
        self.assertEqual(r.get("c0"), T.SingletonType(T.STRING, "h"))
        self.assertEqual(r.get("sl"), T.SingletonType(T.STRING, "hello"))
        self.assertEqual(r.get("sw"), T.SingletonType(T.BOOL, True))
        self.assertEqual(r.get("ew"), T.SingletonType(T.BOOL, True))
        self.assertEqual(r.get("ct"), T.SingletonType(T.BOOL, True))
        self.assertEqual(r.get("idx"), T.make_number_singleton(6))
        self.assertEqual(r.get("miss"), T.make_number_singleton(-1, T.INT))
        self.assertEqual(r.get("joined"), T.SingletonType(T.STRING, "hello | wombat | 42"))
        self.assertEqual(r.get("rep"), T.SingletonType(T.STRING, "hello,w4,42"))
        self.assertEqual(r.get("codeA"), T.make_number_singleton(65))
        self.assertEqual(r.get("fromA"), T.SingletonType(T.STRING, "A"))
        self.assertEqual(r.get("asStr"), T.SingletonType(T.STRING, "123"))
        self.assertEqual(r.get("pNat"), T.make_number_singleton(42))
        self.assertEqual(r.get("pInt"), T.make_number_singleton(-7, T.INT))
        self.assertEqual(r.get("fullM"), T.SingletonType(T.STRING, "`foo"))
        self.assertEqual(r.get("tokM"), T.SingletonType(T.STRING, "foo"))
        self.assertEqual(r.get("numTok"), T.SingletonType(T.STRING, "123"))

        # Partial string ops fail cleanly
        self.assertTrue(O.compile_and_run_source("%^import wombat.std.string\n`x = parseNat(\"abc\");").failed)
        self.assertTrue(O.compile_and_run_source("%^import wombat.std.string\n`x = \"hi\".charAt(5);").failed)

    def test_std_list_map_and_finset(self) -> None:
        code = """
        %^import wombat.std.list
        %^import wombat.std.map

        `xs = [1, 2, 3];
        `xs2 = listAppend(xs, 4);
        `rev = listReverse(xs2);
        `sl = listSlice(xs2, 1, 3);
        `zp = listZip(["a", "b"], [10, 20]);
        `has2 = listContains(xs2, 2);
        `has9 = listContains(xs2, 9);

        # Persistent Map(String, Nat)
        `m0 : Map(String, Nat) = emptyMap;
        `m1 = m0.put("x", 10);
        `m2 = m1.put("y", 20);
        `m3 = m2.put("x", 99);
        `vx = m3.get("x");
        `vy = m3.getOr("y", 0);
        `vz = m3.getOr("z", 77);
        `sz = m3.size;
        `m4 = m3.remove("x");
        `hasXAfter = m4.has("x");
        `mFrom = mapFromList(zp);
        `va = mFrom.get("a");

        # Persistent FinSet(String) + `for` iteration
        `s1 = finSetFromList(["a", "b", "a"]);
        `s2 = s1.add("c");
        `s3 = finSetFromList(["b", "c", "d"]);
        `su = s2.union(s3);
        `si = s2.inter(s3);
        `sd = s2.diff(s3);
        `setItems = for `k in si do k od;
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("rev").value, tuple(T.make_number_singleton(i) for i in (4, 3, 2, 1)))
        self.assertEqual(r.get("sl").value, (T.make_number_singleton(2), T.make_number_singleton(3)))
        self.assertEqual(r.get("has2"), T.SingletonType(T.BOOL, True))
        self.assertEqual(r.get("has9"), T.SingletonType(T.BOOL, False))
        self.assertEqual(r.get("vx"), T.make_number_singleton(99))
        self.assertEqual(r.get("vy"), T.make_number_singleton(20))
        self.assertEqual(r.get("vz"), T.make_number_singleton(77))
        self.assertEqual(r.get("sz"), T.make_number_singleton(2))
        self.assertEqual(r.get("hasXAfter"), T.SingletonType(T.BOOL, False))
        self.assertEqual(r.get("va"), T.make_number_singleton(10))
        self.assertEqual(r.get("su").items, tuple(T.SingletonType(T.STRING, c) for c in ("a", "b", "c", "d")))
        self.assertEqual(r.get("si").items, tuple(T.SingletonType(T.STRING, c) for c in ("b", "c")))
        self.assertEqual(r.get("sd").items, (T.SingletonType(T.STRING, "a"),))
        self.assertEqual(r.get("setItems").value, (T.SingletonType(T.STRING, "b"), T.SingletonType(T.STRING, "c")))

        # Map.get on missing key fails cleanly (usable with `~` fallback!)
        r_miss = O.compile_and_run_source("%^import wombat.std.map\n`m = emptyMap; `v = m.get(\"nope\");")
        self.assertTrue(r_miss.failed)

    def test_std_io_and_purity_enforcement(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            fpath = os.path.join(td, "hello.txt")
            code = f"""
            %^import wombat.std.io

            `p = pathJoin("{td}", "hello.txt");
            `d = pathDirname(p);
            writeFile(p, "wombat4 self-hosting!");
            `ex = fileExists(p);
            `txt = readFile(p);
            print("read ok");
            `rc = runCmd(["true"]);
            """
            r = O.compile_and_run_source(code)
            self.assertFalse(r.failed, r.scope.fail_reason)
            self.assertEqual(r.get("p"), T.SingletonType(T.STRING, fpath))
            self.assertEqual(r.get("d"), T.SingletonType(T.STRING, td))
            self.assertEqual(r.get("ex"), T.SingletonType(T.BOOL, True))
            self.assertEqual(r.get("txt"), T.SingletonType(T.STRING, "wombat4 self-hosting!"))
            self.assertEqual(r.get("rc"), T.make_number_singleton(0))
            self.assertEqual(r.engine.io_stdout, ["read ok"])
            self.assertGreaterEqual(len(r.engine.state_trace), 5)

        # I/O actions MUST NOT be promoted to pure `=>>` and MUST be rejected in pure `{'` streams!
        r_no_prom = O.compile_and_run_source("""
        %^import wombat.std.io
        `noisy = { String`s ~>> Unit : print(s) };
        `bad : String =>> Unit = noisy;
        """)
        self.assertTrue(r_no_prom.failed)

        r_pure_stream = O.compile_and_run_source("""
        %^import wombat.std.io
        `bad = {' Nat : print("hi"); yield(1) };
        """)
        self.assertTrue(r_pure_stream.failed)
        self.assertIn("{~'", r_pure_stream.scope.fail_reason)

    def test_mini_compiler_word_counter_promoted_to_pure(self) -> None:
        """Realistic compiler-style helper using `local` Map + `for` + `wombat.std.string`:
        automatically promoted from `~>>` to pure `=>>` with zero leaked TimeOrder!"""
        code = """
        %^import wombat.std.string
        %^import wombat.std.map

        `countWords = { String`src ~>> Map(String, Nat) :
            `tbl = local Map(String, Nat) emptyMap;
            `words = strSplit(strTrim(src), " ");
            for `w in words do
                `cur = tbl.getOr(w, 0);
                tbl := tbl.put(w, cur + 1)
            od;
            tbl
        };
        `pureCount : String =>> Map(String, Nat) = countWords;
        `freq = countWords("nat list nat map nat list");
        `nNat = freq.get("nat");
        `nList = freq.get("list");
        `nMap = freq.get("map");
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("countWords").arrow.kind, "=>>")
        self.assertEqual(r.get("nNat"), T.make_number_singleton(3))
        self.assertEqual(r.get("nList"), T.make_number_singleton(2))
        self.assertEqual(r.get("nMap"), T.make_number_singleton(1))
        self.assertEqual(len(r.engine.state_trace), 0)


if __name__ == "__main__":
    unittest.main()
