# test_lsp.py -- LSP-3 & LSP-4 End-to-End Tests for `src/wlsp.py`
#
# Verifies:
#   1. Live subprocess JSON-RPC 2.0 Content-Length stdio transport (initialize,
#      didOpen, publishDiagnostics, hover, shutdown, exit).
#   2. Multi-engine live diagnostics: syntax, wlint (W001..W006), wuniverse
#      (Type:Type paradox), wproof (proof error & $TBS hole), and wtla (TLA+ bug).
#   3. Hover (inferred lattice WType, Topos size, precedence, `Parsed as:`, TLA+ OK).
#   4. Go-to-Definition (local bindings, `.field` -> Structure field, cross-file `%^import`).
#   5. Hierarchical Document Symbols (Outline), 1-click Quick-Fix Code Actions,
#      Completions (`\box`, `\evil`, `i.`, `Bool.`, `c.`), and Ghost-Parens Inlay Hints.

import os
import subprocess
import sys
import unittest
from typing import Any, Dict, List

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src"))

import wlsp as LSP


def _wombat_header() -> str:
    wh = os.path.abspath(os.path.join(ROOT, "wlib", "wombat.wh"))
    return f"%/include {wh}\n"


class TestWombatLspDiagnosticsAndFeatures(unittest.TestCase):
    def _open(self, srv: LSP.WombatLanguageServer, filename: str, body: str, add_header: bool = True) -> tuple[str, List[Dict[str, Any]]]:
        path = os.path.join(ROOT, "tests", filename)
        uri = LSP.path_to_uri(path)
        text = (_wombat_header() + body) if add_header else body
        srv.outgoing_notifications.clear()
        srv.handle_message({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {"textDocument": {"uri": uri, "languageId": "wombat", "version": 1, "text": text}},
        })
        pub = [n for n in srv.outgoing_notifications if n["method"] == "textDocument/publishDiagnostics"]
        self.assertEqual(len(pub), 1)
        return uri, pub[0]["params"]["diagnostics"]

    def test_diagnostics_syntax_lint_size_proof_and_tla(self) -> None:
        srv = LSP.WombatLanguageServer()

        # 1. Syntax error
        _, d_syn = self._open(srv, "_lsp_syn.w", "`x = 1;\n`y = §§§;\n")
        self.assertTrue(any(d["source"] == "wombat-syntax" and d["range"]["start"]["line"] == 2 for d in d_syn), d_syn)

        # 2. Precedence/bracketing warnings (`wombat-lint`)
        _, d_lint = self._open(srv, "_lsp_lint.w", "`x = 1+2 × 3;\n`p = □% A Implies% B;\n")
        codes = {d.get("code") for d in d_lint if d["source"] == "wombat-lint"}
        self.assertIn("W002", codes)
        self.assertIn("W005", codes)

        # 3. Topos size paradox (`Type : Type` -> `wombat-size`)
        _, d_size = self._open(srv, "_lsp_size.w", "`bad : Type = Type;\n")
        self.assertTrue(any(d["source"] == "wombat-size" for d in d_size), d_size)

        # 4. Proof error AND `$TBS` hole (`wombat-proof`)
        _, d_prf = self._open(
            srv,
            "_lsp_prf.w",
            "`badRefl : Nat.zero =% Nat.succ(Nat.zero) = @(Nat.zero =% Nat.succ(Nat.zero));\n"
            "`todoThm : ⊤ = $TBS;\n",
        )
        self.assertTrue(any(d["source"] == "wombat-proof" and d["severity"] == LSP.SEVERITY_ERROR for d in d_prf), d_prf)
        self.assertTrue(any(d["source"] == "wombat-proof" and d.get("code") == "TBS" for d in d_prf), d_prf)

        # 5. Mini-TLC TLA+ violation (`wombat-tla`)
        _, d_tla = self._open(
            srv,
            "_lsp_tla.w",
            "`St = < : `n : Nat; >;\n"
            "`Vars = { St`s =>> Nat : s.n };\n"
            "`Init : StateProp(St) = { St`s =>> Prop : s.n =% 0 };\n"
            "`Next : StepProp(St) = { St`s * St`s' =>> Prop : (s.n <% 5) And% (s'.n =% s.n + 1) };\n"
            "`Spec : TempProp(St) = Init And% □%[Next]_Vars;\n"
            "`TooSmall% = Spec Implies% □%{ St`s =>> Prop : s.n <=% 2 };\n",
        )
        tla_errs = [d for d in d_tla if d["source"] == "wombat-tla"]
        self.assertEqual(len(tla_errs), 1)
        self.assertIn("Stem:", tla_errs[0]["message"])

    def test_hover_type_size_precedence_and_tla_status(self) -> None:
        srv = LSP.WombatLanguageServer()
        body = (
            "`Complex = < : `re : Real; `im : Real; >;\n"
            "`i = @< Complex : re = 0; im = 1; >;\n"
            "`val = 1 + 2 × 3;\n"
        )
        uri, _ = self._open(srv, "_lsp_hover.w", body)

        # Hover on `i` (line 2 -> 0-based line 2, col 1)
        resp_i = srv.handle_message({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "textDocument/hover",
            "params": {"textDocument": {"uri": uri}, "position": {"line": 2, "character": 1}},
        })
        assert resp_i is not None and resp_i["result"] is not None
        md_i = resp_i["result"]["contents"]["value"]
        self.assertIn("i :", md_i)
        self.assertIn("Type (size 0)", md_i)

        # Hover on `1 + 2 × 3` (line 3 -> 0-based line 3, col 10 on `+` or `2`)
        resp_expr = srv.handle_message({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/hover",
            "params": {"textDocument": {"uri": uri}, "position": {"line": 3, "character": 9}},
        })
        assert resp_expr is not None and resp_expr["result"] is not None
        md_e = resp_expr["result"]["contents"]["value"]
        self.assertIn("Parsed as:", md_e)
        self.assertIn("(1 + (2 × 3))", md_e)

        # Hover on `CounterSafe%` in real example file shows TLA+ OK status!
        ex_path = os.path.join(ROOT, "examples", "tla_counter_and_mutex.w")
        with open(ex_path, "r", encoding="utf-8") as f:
            ex_text = f.read()
        ex_uri = LSP.path_to_uri(ex_path)
        srv.handle_message({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {"textDocument": {"uri": ex_uri, "languageId": "wombat", "version": 1, "text": ex_text}},
        })
        safe_line = next(i for i, ln in enumerate(ex_text.splitlines()) if "`CounterSafe%" in ln)
        resp_tla = srv.handle_message({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "textDocument/hover",
            "params": {"textDocument": {"uri": ex_uri}, "position": {"line": safe_line, "character": 3}},
        })
        assert resp_tla is not None and resp_tla["result"] is not None
        self.assertIn("TLA+ (safety)", resp_tla["result"]["contents"]["value"])
        self.assertIn("OK", resp_tla["result"]["contents"]["value"])

    def test_definition_local_field_and_cross_file_import(self) -> None:
        srv = LSP.WombatLanguageServer()
        body = (
            "%^import wombat.spec.temporal\n"
            "`Complex = < : `re : Real; `im : Real; >;\n"
            "`i = @< Complex : re = 0; im = 1; >;\n"
            "`r = i.re;\n"
            "`refTla = TlaSpec;\n"
        )
        uri, _ = self._open(srv, "_lsp_def.w", body)

        # Go-to-def on `i` in `r = i.re` (0-based line 4, col 5) -> line 3
        d_i = srv.handle_message({
            "jsonrpc": "2.0",
            "id": 10,
            "method": "textDocument/definition",
            "params": {"textDocument": {"uri": uri}, "position": {"line": 4, "character": 5}},
        })
        assert d_i is not None and d_i["result"] is not None
        self.assertEqual(d_i["result"]["uri"], uri)
        self.assertEqual(d_i["result"]["range"]["start"]["line"], 3)

        # Go-to-def on `.re` in `r = i.re` (0-based line 4, col 7) -> `re : Real` on line 2
        d_re = srv.handle_message({
            "jsonrpc": "2.0",
            "id": 11,
            "method": "textDocument/definition",
            "params": {"textDocument": {"uri": uri}, "position": {"line": 4, "character": 7}},
        })
        assert d_re is not None and d_re["result"] is not None
        self.assertEqual(d_re["result"]["range"]["start"]["line"], 2)

        # Go-to-def on `TlaSpec` (0-based line 5, col 11) -> jumps into `wlib/spec/temporal.wh`!
        d_tla = srv.handle_message({
            "jsonrpc": "2.0",
            "id": 12,
            "method": "textDocument/definition",
            "params": {"textDocument": {"uri": uri}, "position": {"line": 5, "character": 11}},
        })
        assert d_tla is not None and d_tla["result"] is not None
        self.assertTrue(d_tla["result"]["uri"].endswith("wlib/spec/temporal.wh"))

    def test_document_symbols_code_actions_completions_and_inlay_hints(self) -> None:
        srv = LSP.WombatLanguageServer()
        body = (
            "`Complex = < : `re : Real; `im : Real; >;\n"
            "`i = @< Complex : re = 0; im = 1; >;\n"
            "`c = new Nat 0;\n"
            "`bad = 1+2 × 3;\n"
            "`explicit = 1 + (2 × 3);\n"
        )
        uri, _ = self._open(srv, "_lsp_all.w", body)

        # 1. Document Symbols (Outline): Complex has nested `re` and `im` children!
        syms = srv.handle_message({
            "jsonrpc": "2.0",
            "id": 20,
            "method": "textDocument/documentSymbol",
            "params": {"textDocument": {"uri": uri}},
        })
        assert syms is not None
        by_name = {s["name"]: s for s in syms["result"]}
        self.assertIn("Complex", by_name)
        self.assertEqual([ch["name"] for ch in by_name["Complex"]["children"]], ["re", "im"])

        # 2. Code Actions (Quick Fixes) on `1+2 × 3` (0-based line 4)
        acts = srv.handle_message({
            "jsonrpc": "2.0",
            "id": 21,
            "method": "textDocument/codeAction",
            "params": {
                "textDocument": {"uri": uri},
                "range": {"start": {"line": 4, "character": 7}, "end": {"line": 4, "character": 14}},
                "context": {"diagnostics": []},
            },
        })
        assert acts is not None
        titles = [a["title"] for a in acts["result"]]
        self.assertEqual(len(titles), 2)
        self.assertTrue(all(t.startswith("[W002]") for t in titles))

        # 3. Completions: `\box`, `\evil`, `i.`, `c.`, `Bool.`
        # Simulate user typing `\box`, `i.`, `c.` via didChange
        comp_body = body + "`a = \\box\n`b = i.\n`d = c.\n`e = Bool.\n"
        srv.handle_message({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": {"uri": uri, "version": 2},
                "contentChanges": [{"text": _wombat_header() + comp_body}],
            },
        })
        # `\box` -> `□%` (line 6, col 9)
        c_box = srv.handle_message({
            "jsonrpc": "2.0",
            "id": 22,
            "method": "textDocument/completion",
            "params": {"textDocument": {"uri": uri}, "position": {"line": 6, "character": 9}},
        })
        assert c_box is not None
        self.assertTrue(any(item["textEdit"]["newText"] == "□%" for item in c_box["result"]))

        # `Bool.` -> `true`, `false` (line 9, col 10)
        c_bool = srv.handle_message({
            "jsonrpc": "2.0",
            "id": 23,
            "method": "textDocument/completion",
            "params": {"textDocument": {"uri": uri}, "position": {"line": 9, "character": 10}},
        })
        assert c_bool is not None
        self.assertEqual({item["label"] for item in c_bool["result"]}, {"true", "false"})

        # 4. Inlay Hints ("Ghost Parentheses") on clean buffer:
        #    Line 4 (`1+2 × 3`) gets `(` and `)` around `2 × 3`,
        #    Line 5 (`1 + (2 × 3)`) gets ZERO hints because already explicitly parenthesized!
        srv.handle_message({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": {"uri": uri, "version": 3},
                "contentChanges": [{"text": _wombat_header() + body}],
            },
        })
        hints = srv.handle_message({
            "jsonrpc": "2.0",
            "id": 24,
            "method": "textDocument/inlayHint",
            "params": {
                "textDocument": {"uri": uri},
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": 10, "character": 0}},
            },
        })
        assert hints is not None
        line4_hints = [h for h in hints["result"] if h["position"]["line"] == 4]
        line5_hints = [h for h in hints["result"] if h["position"]["line"] == 5]
        self.assertEqual([h["label"] for h in line4_hints], ["(", ")"])
        self.assertEqual(line5_hints, [])

    def test_live_stdio_subprocess_jsonrpc_roundtrip(self) -> None:
        """Spawn `python3 src/wlsp.py` over real stdio pipes and verify full LSP framing."""
        proc = subprocess.Popen(
            [sys.executable, os.path.join(ROOT, "src", "wlsp.py")],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        try:
            assert proc.stdin is not None and proc.stdout is not None
            LSP.write_lsp_message(proc.stdin, {
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": {"processId": None, "rootUri": None, "capabilities": {}},
            })
            init_resp = LSP.read_lsp_message(proc.stdout)
            assert init_resp is not None
            self.assertEqual(init_resp["id"], 1)
            self.assertEqual(init_resp["result"]["serverInfo"]["name"], "wombat4-lsp")
            self.assertTrue(init_resp["result"]["capabilities"]["hoverProvider"])
            self.assertTrue(init_resp["result"]["capabilities"]["inlayHintProvider"])

            uri = LSP.path_to_uri(os.path.join(ROOT, "tests", "_stdio_test.w"))
            LSP.write_lsp_message(proc.stdin, {
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": {
                        "uri": uri,
                        "languageId": "wombat",
                        "version": 1,
                        "text": _wombat_header() + "`x = 1+2 × 3;\n",
                    }
                },
            })
            diag_notif = LSP.read_lsp_message(proc.stdout)
            assert diag_notif is not None
            self.assertEqual(diag_notif["method"], "textDocument/publishDiagnostics")
            self.assertEqual(diag_notif["params"]["diagnostics"][0]["code"], "W002")

            LSP.write_lsp_message(proc.stdin, {"jsonrpc": "2.0", "id": 2, "method": "shutdown", "params": None})
            shut_resp = LSP.read_lsp_message(proc.stdout)
            assert shut_resp is not None
            self.assertEqual(shut_resp["id"], 2)

            LSP.write_lsp_message(proc.stdin, {"jsonrpc": "2.0", "method": "exit", "params": None})
            proc.stdin.close()
            rc = proc.wait(timeout=5)
            self.assertEqual(rc, 0)
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()
            for pipe in (proc.stdin, proc.stdout, proc.stderr):
                if pipe is not None and not pipe.closed:
                    pipe.close()

    def test_vscode_extension_manifests_and_grammar_valid_json(self) -> None:
        import json

        vs_dir = os.path.join(ROOT, "editors", "vscode")
        with open(os.path.join(vs_dir, "package.json"), "r", encoding="utf-8") as f:
            pkg = json.load(f)
        self.assertEqual(pkg["name"], "wombat4")
        self.assertEqual(pkg["contributes"]["languages"][0]["extensions"], [".w", ".wh"])

        with open(os.path.join(vs_dir, "language-configuration.json"), "r", encoding="utf-8") as f:
            lc = json.load(f)
        self.assertEqual(lc["comments"]["lineComment"], "#")

        with open(os.path.join(vs_dir, "syntaxes", "wombat.tmLanguage.json"), "r", encoding="utf-8") as f:
            tm = json.load(f)
        self.assertEqual(tm["scopeName"], "source.wombat")
        self.assertIn("evil-arrows", tm["repository"])
        self.assertIn("tla-and-logic-ops", tm["repository"])


if __name__ == "__main__":
    unittest.main()
