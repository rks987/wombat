# test_selfhost_tools.py -- End-to-End Tests for Pure-Native Self-Hosted Tools in `build/wombat_c`
#
# Tests all four tools ported from Python (`wlint.py`, `wproof.py`, `wtla.py`, `wlsp.py`)
# directly against the zero-Python compiled native binary `build/wombat_c`:
#   1. `wombat_c lint`          (precedence/bracketing warnings W001..W006)
#   2. `wombat_c check-proofs` / `strict-proofs` (Mitchell-Bénabou + TLA+ proof checker)
#   3. `wombat_c check-tla`     (Mini-TLC finite-state model checker + WF%/SF%)
#   4. `wombat_c lsp wlib`      (live stdio JSON-RPC 2.0 Language Server Protocol)

import json
import os
import subprocess
import tempfile
import unittest
from typing import Any, Dict, List, Optional
from urllib.parse import quote

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WLIB = os.path.join(ROOT, "wlib")
WOMBAT_C = os.path.join(ROOT, "build", "wombat_c")


def _ensure_wombat_c() -> str:
    if not os.path.exists(WOMBAT_C):
        res = subprocess.run(["make", "bootstrap"], cwd=ROOT, capture_output=True, text=True)
        if res.returncode != 0:
            raise RuntimeError(f"make bootstrap failed:\n{res.stdout}\n{res.stderr}")
    return WOMBAT_C


def _wombat_header() -> str:
    wh = os.path.abspath(os.path.join(ROOT, "wlib", "wombat.wh"))
    return f"%/include {wh}\n"


def _path_to_uri(path: str) -> str:
    return "file://" + quote(os.path.abspath(path), safe="/:")


def _write_lsp(stream, payload: Dict[str, Any]) -> None:
    body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
    header = f"Content-Length: {len(body)}\r\n\r\n".encode("ascii")
    stream.write(header + body)
    stream.flush()


def _read_lsp(stream) -> Optional[Dict[str, Any]]:
    content_len = -1
    while True:
        line = stream.readline()
        if not line:
            return None
        if line in (b"\r\n", b"\n"):
            break
        s = line.decode("ascii", errors="replace").strip()
        if ":" in s:
            k, v = s.split(":", 1)
            if k.strip().lower() == "content-length":
                content_len = int(v.strip())
    if content_len < 0:
        return None
    body = stream.read(content_len)
    if not body:
        return None
    return json.loads(body.decode("utf-8"))


class _NativeLspClient:
    """Thin stdio JSON-RPC 2.0 test harness driving `./build/wombat_c lsp wlib`."""

    def __init__(self) -> None:
        self.proc = subprocess.Popen(
            [_ensure_wombat_c(), "lsp", WLIB],
            cwd=ROOT,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        self._next_id = 1

    def request(self, method: str, params: Any = None) -> Dict[str, Any]:
        rid = self._next_id
        self._next_id += 1
        assert self.proc.stdin is not None and self.proc.stdout is not None
        _write_lsp(self.proc.stdin, {"jsonrpc": "2.0", "id": rid, "method": method, "params": params})
        while True:
            msg = _read_lsp(self.proc.stdout)
            if msg is None:
                err = self.proc.stderr.read().decode("utf-8", errors="replace") if self.proc.stderr else ""
                raise AssertionError(f"LSP exited unexpectedly waiting for {method} (id={rid}); stderr={err}")
            if msg.get("id") == rid:
                return msg

    def notify(self, method: str, params: Any = None) -> None:
        assert self.proc.stdin is not None
        _write_lsp(self.proc.stdin, {"jsonrpc": "2.0", "method": method, "params": params})

    def open_doc(self, filename: str, body: str, add_header: bool = True) -> tuple[str, List[Dict[str, Any]]]:
        path = os.path.join(ROOT, "tests", filename)
        uri = _path_to_uri(path)
        text = (_wombat_header() + body) if add_header else body
        self.notify("textDocument/didOpen", {
            "textDocument": {"uri": uri, "languageId": "wombat", "version": 1, "text": text},
        })
        assert self.proc.stdout is not None
        notif = _read_lsp(self.proc.stdout)
        if notif is None:
            err = self.proc.stderr.read().decode("utf-8", errors="replace") if self.proc.stderr else ""
            raise AssertionError(f"LSP exited waiting for publishDiagnostics on {filename}; stderr={err}")
        assert notif.get("method") == "textDocument/publishDiagnostics", notif
        return uri, notif["params"]["diagnostics"]

    def change_doc(self, uri: str, version: int, text: str) -> List[Dict[str, Any]]:
        self.notify("textDocument/didChange", {
            "textDocument": {"uri": uri, "version": version},
            "contentChanges": [{"text": text}],
        })
        assert self.proc.stdout is not None
        notif = _read_lsp(self.proc.stdout)
        assert notif is not None and notif.get("method") == "textDocument/publishDiagnostics", notif
        return notif["params"]["diagnostics"]

    def close(self) -> int:
        try:
            self.request("shutdown", None)
            self.notify("exit", None)
            if self.proc.stdin and not self.proc.stdin.closed:
                self.proc.stdin.close()
            return self.proc.wait(timeout=5)
        finally:
            if self.proc.poll() is None:
                self.proc.kill()
                self.proc.wait()
            for pipe in (self.proc.stdin, self.proc.stdout, self.proc.stderr):
                if pipe is not None and not pipe.closed:
                    pipe.close()


class TestSelfHostedNativeTools(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.bin = _ensure_wombat_c()

    def _run_tool(self, mode: str, path: str) -> subprocess.CompletedProcess:
        return subprocess.run(
            [self.bin, mode, WLIB, path],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=60,
        )

    def _run_snippet(self, mode: str, body: str) -> subprocess.CompletedProcess:
        with tempfile.NamedTemporaryFile("w", suffix=".w", dir=os.path.join(ROOT, "tests"), delete=False, encoding="utf-8") as f:
            f.write(_wombat_header() + body)
            tmp = f.name
        try:
            return self._run_tool(mode, tmp)
        finally:
            if os.path.exists(tmp):
                os.remove(tmp)

    def test_native_lint(self) -> None:
        r_clean = self._run_tool("lint", os.path.join(ROOT, "examples", "topos_and_classes.w"))
        self.assertEqual(r_clean.returncode, 0, r_clean.stdout + r_clean.stderr)
        self.assertIn("0 precedence/bracketing warnings", r_clean.stdout)

        r_warn = self._run_snippet("lint", "`a = 1+2 × 3;\n`b = □% A Implies% B;\n")
        self.assertNotEqual(r_warn.returncode, 0)
        self.assertIn("W002", r_warn.stdout)
        self.assertIn("W005", r_warn.stdout)

    def test_native_proofs(self) -> None:
        r_rig = self._run_tool("strict-proofs", os.path.join(ROOT, "wlib", "spec", "rigidity.wh"))
        self.assertEqual(r_rig.returncode, 0, r_rig.stdout + r_rig.stderr)
        self.assertIn("3/3 theorems complete, 0 $TBS hole(s)", r_rig.stdout)

        with open(os.path.join(ROOT, "tests", "big", "natUniqueIso.w"), "r", encoding="utf-8") as f:
            iso_src = f.read()
        r_iso = self._run_snippet("strict-proofs", iso_src)
        self.assertEqual(r_iso.returncode, 0, r_iso.stdout + r_iso.stderr)
        self.assertIn("3/3 theorems complete, 0 $TBS hole(s)", r_iso.stdout)

        r_syn = self._run_snippet("check", "`bad = §§§;\n")
        self.assertNotEqual(r_syn.returncode, 0)
        self.assertIn("[wombat-c] syntax error at", r_syn.stderr)

        r_bad = self._run_snippet("check-proofs", "`bad : Nat.zero =% Nat.succ(Nat.zero) = @(Nat.zero =% Nat.succ(Nat.zero));\n")
        self.assertNotEqual(r_bad.returncode, 0)
        self.assertIn("[proofs] ERROR:", r_bad.stderr)

    def test_native_tla(self) -> None:
        r_ok = self._run_tool("check-tla", os.path.join(ROOT, "examples", "tla_counter_and_mutex.w"))
        self.assertEqual(r_ok.returncode, 0, r_ok.stdout + r_ok.stderr)
        self.assertIn("[tla] OK CounterSafe%", r_ok.stdout)
        self.assertIn("[tla] OK P2NoStarve%", r_ok.stdout)

        r_bug = self._run_snippet(
            "check-tla",
            "`St = < : `n : Nat; >;\n"
            "`Vars = { St`s =>> Nat : s.n };\n"
            "`Init : StateProp(St) = { St`s =>> Prop : s.n =% 0 };\n"
            "`Next : StepProp(St) = { St`s * St`s' =>> Prop : (s.n <% 5) And% (s'.n =% s.n + 1) };\n"
            "`Spec : TempProp(St) = Init And% □%[Next]_Vars;\n"
            "`TooSmall% = Spec Implies% □%{ St`s =>> Prop : s.n <=% 2 };\n",
        )
        self.assertNotEqual(r_bug.returncode, 0)
        self.assertIn("[tla] FAIL TooSmall%", r_bug.stderr)
        self.assertIn("stem:", r_bug.stderr)

    def test_native_lsp_full_roundtrip(self) -> None:
        cli = _NativeLspClient()
        try:
            # 1. Initialize
            init = cli.request("initialize", {"processId": None, "rootUri": None, "capabilities": {}})
            self.assertEqual(init["result"]["serverInfo"]["name"], "wombat4-lsp")
            self.assertTrue(init["result"]["capabilities"]["hoverProvider"])
            self.assertTrue(init["result"]["capabilities"]["inlayHintProvider"])

            # 2. Diagnostics: syntax, lint, size, proof+hole, TLA+
            _, d_syn = cli.open_doc("_nat_lsp_syn.w", "`x = 1;\n`y = §§§;\n")
            self.assertTrue(any(d["source"] == "wombat-syntax" and d["range"]["start"]["line"] == 2 for d in d_syn), d_syn)

            _, d_lint = cli.open_doc("_nat_lsp_lint.w", "`x = 1+2 × 3;\n`p = □% A Implies% B;\n")
            codes = {d.get("code") for d in d_lint if d["source"] == "wombat-lint"}
            self.assertIn("W002", codes)
            self.assertIn("W005", codes)

            _, d_size = cli.open_doc("_nat_lsp_size.w", "`bad : Type = Type;\n")
            self.assertTrue(any(d["source"] == "wombat-size" for d in d_size), d_size)

            _, d_prf = cli.open_doc(
                "_nat_lsp_prf.w",
                "`badRefl : Nat.zero =% Nat.succ(Nat.zero) = @(Nat.zero =% Nat.succ(Nat.zero));\n"
                "`todoThm : ⊤ = $TBS;\n",
            )
            self.assertTrue(any(d["source"] == "wombat-proof" and d["severity"] == 1 for d in d_prf), d_prf)
            self.assertTrue(any(d["source"] == "wombat-proof" and d.get("code") == "TBS" for d in d_prf), d_prf)

            _, d_tla = cli.open_doc(
                "_nat_lsp_tla.w",
                "`St = < : `n : Nat; >;\n"
                "`Vars = { St`s =>> Nat : s.n };\n"
                "`Init : StateProp(St) = { St`s =>> Prop : s.n =% 0 };\n"
                "`Next : StepProp(St) = { St`s * St`s' =>> Prop : (s.n <% 5) And% (s'.n =% s.n + 1) };\n"
                "`Spec : TempProp(St) = Init And% □%[Next]_Vars;\n"
                "`TooSmall% = Spec Implies% □%{ St`s =>> Prop : s.n <=% 2 };\n",
            )
            tla_errs = [d for d in d_tla if d["source"] == "wombat-tla"]
            self.assertEqual(len(tla_errs), 1, d_tla)
            self.assertIn("Stem:", tla_errs[0]["message"])

            # 3. Hover (`i :`, Topos size, `Parsed as:`, TLA+ OK)
            hover_body = (
                "`Complex = < : `re : Real; `im : Real; >;\n"
                "`i = @< Complex : re = 0; im = 1; >;\n"
                "`val = 1 + 2 × 3;\n"
            )
            h_uri, _ = cli.open_doc("_nat_lsp_hover.w", hover_body)
            resp_i = cli.request("textDocument/hover", {
                "textDocument": {"uri": h_uri},
                "position": {"line": 2, "character": 1},
            })
            md_i = resp_i["result"]["contents"]["value"]
            self.assertIn("i", md_i)
            self.assertIn("Type (size 0)", md_i)

            resp_expr = cli.request("textDocument/hover", {
                "textDocument": {"uri": h_uri},
                "position": {"line": 3, "character": 9},
            })
            md_e = resp_expr["result"]["contents"]["value"]
            self.assertIn("Parsed as:", md_e)
            self.assertIn("(1 + (2 × 3))", md_e)

            ex_path = os.path.join(ROOT, "examples", "tla_counter_and_mutex.w")
            with open(ex_path, "r", encoding="utf-8") as f:
                ex_text = f.read()
            ex_uri = _path_to_uri(ex_path)
            cli.notify("textDocument/didOpen", {
                "textDocument": {"uri": ex_uri, "languageId": "wombat", "version": 1, "text": ex_text},
            })
            assert cli.proc.stdout is not None
            ex_notif = _read_lsp(cli.proc.stdout)
            self.assertIsNotNone(ex_notif)
            safe_line = next(i for i, ln in enumerate(ex_text.splitlines()) if "`CounterSafe%" in ln)
            resp_tla = cli.request("textDocument/hover", {
                "textDocument": {"uri": ex_uri},
                "position": {"line": safe_line, "character": 3},
            })
            self.assertIn("TLA+ (safety)", resp_tla["result"]["contents"]["value"])
            self.assertIn("OK", resp_tla["result"]["contents"]["value"])

            # 4. Go-to-Definition (local, `.field`, cross-file `%^import`)
            def_body = (
                "%^import wombat.spec.temporal\n"
                "`Complex = < : `re : Real; `im : Real; >;\n"
                "`i = @< Complex : re = 0; im = 1; >;\n"
                "`r = i.re;\n"
                "`refTla = TlaSpec;\n"
            )
            def_uri, _ = cli.open_doc("_nat_lsp_def.w", def_body)
            d_i = cli.request("textDocument/definition", {
                "textDocument": {"uri": def_uri},
                "position": {"line": 4, "character": 5},
            })
            self.assertEqual(d_i["result"]["uri"], def_uri)
            self.assertEqual(d_i["result"]["range"]["start"]["line"], 3)

            d_re = cli.request("textDocument/definition", {
                "textDocument": {"uri": def_uri},
                "position": {"line": 4, "character": 7},
            })
            self.assertEqual(d_re["result"]["range"]["start"]["line"], 2)

            d_imp = cli.request("textDocument/definition", {
                "textDocument": {"uri": def_uri},
                "position": {"line": 5, "character": 11},
            })
            self.assertTrue(d_imp["result"]["uri"].endswith("wlib/spec/temporal.wh"), d_imp)

            # 5. Document Symbols, Code Actions, Completions, Inlay Hints
            all_body = (
                "`Complex = < : `re : Real; `im : Real; >;\n"
                "`i = @< Complex : re = 0; im = 1; >;\n"
                "`c = new Nat 0;\n"
                "`bad = 1+2 × 3;\n"
                "`explicit = 1 + (2 × 3);\n"
            )
            all_uri, _ = cli.open_doc("_nat_lsp_all.w", all_body)

            syms = cli.request("textDocument/documentSymbol", {"textDocument": {"uri": all_uri}})
            by_name = {s["name"]: s for s in syms["result"]}
            self.assertIn("Complex", by_name)
            self.assertEqual([ch["name"] for ch in by_name["Complex"]["children"]], ["re", "im"])

            acts = cli.request("textDocument/codeAction", {
                "textDocument": {"uri": all_uri},
                "range": {"start": {"line": 4, "character": 7}, "end": {"line": 4, "character": 14}},
                "context": {"diagnostics": []},
            })
            titles = [a["title"] for a in acts["result"]]
            self.assertEqual(len(titles), 2, titles)
            self.assertTrue(all(t.startswith("[W002]") for t in titles))

            comp_body = all_body + "`a = \\box\n`b = i.\n`d = c.\n`e = Bool.\n"
            cli.change_doc(all_uri, 2, _wombat_header() + comp_body)

            c_box = cli.request("textDocument/completion", {
                "textDocument": {"uri": all_uri},
                "position": {"line": 6, "character": 9},
            })
            self.assertTrue(any(item["textEdit"]["newText"] == "□%" for item in c_box["result"]), c_box)

            c_bool = cli.request("textDocument/completion", {
                "textDocument": {"uri": all_uri},
                "position": {"line": 9, "character": 10},
            })
            self.assertEqual({item["label"] for item in c_bool["result"]}, {"true", "false"})

            cli.change_doc(all_uri, 3, _wombat_header() + all_body)
            hints = cli.request("textDocument/inlayHint", {
                "textDocument": {"uri": all_uri},
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": 10, "character": 0}},
            })
            line4_hints = [h for h in hints["result"] if h["position"]["line"] == 4]
            line5_hints = [h for h in hints["result"] if h["position"]["line"] == 5]
            self.assertEqual([h["label"] for h in line4_hints], ["(", ")"])
            self.assertEqual(line5_hints, [])

            # 6. Clean shutdown + exit
            rc = cli.close()
            self.assertEqual(rc, 0)
        except Exception:
            cli.proc.kill()
            cli.proc.wait()
            raise


if __name__ == "__main__":
    unittest.main()
