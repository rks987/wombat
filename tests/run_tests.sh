#!/usr/bin/env bash
# tests/run_tests.sh -- Pure Zero-Python Native Test Suite for Wombat4
#
# Verifies every component of the self-hosted native Wombat4 toolchain (`build/wombat_c`)
# with ZERO Python:
#   1. Zero-Python C99 seed bootstrap fixed point (Stage 2 == Stage 3)
#   2. Compiled native runtime (TCO, DisjointUnion, 4-tier memory & rollback, streams, HAMT, regex, JSON)
#   3. Static checker (mugen universes, memory safety, stream purity/totality, local effect promotion)
#   4. Precedence & bracketing linter (`W001..W006`)
#   5. Formal Mitchell-Bénabou & TLA+ proof checker (`check-proofs` / `strict-proofs`)
#   6. Mini-TLC finite-state TLA+ model checker (`check-tla` safety, liveness, WF%/SF%)
#   7. Live stdio JSON-RPC 2.0 LSP server (`wombat_c lsp wlib`)
#   8. Scientific engines (`wlib/sciw/`) & Literate Wombat PDFs (`wombat_c tex` / `literate`)

set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

BIN="$ROOT/build/wombat_c"
WLIB="$ROOT/wlib"
RT="$ROOT/runtime"
WH="$(realpath "$WLIB/wombat.wh")"
TMPD="$(mktemp -d /tmp/wombat_test_XXXXXX)"
trap 'rm -rf "$TMPD"' EXIT

PASS=0
FAIL=0

ok() {
  PASS=$((PASS + 1))
  printf "  [PASS] %s\n" "$1"
}

fail() {
  FAIL=$((FAIL + 1))
  printf "  [FAIL] %s\n" "$1" >&2
  if [ -n "${2:-}" ]; then
    printf "         %s\n" "$2" >&2
  fi
}

assert_contains() {
  local label="$1" haystack="$2" needle="$3"
  if printf "%s" "$haystack" | grep -qF -- "$needle"; then
    ok "$label"
  else
    fail "$label" "expected substring: $needle"
  fi
}

echo "=== 1. Zero-Python Bootstrap Fixed Point ==="
if [ ! -x "$BIN" ]; then
  make bootstrap
fi
"$BIN" emit-c "$WLIB" compiler_w/wombat_c.w "$TMPD/stage3.c"
if cmp -s build/wombat_c.c "$TMPD/stage3.c" && cmp -s bootstrap/wombat_c.c "$TMPD/stage3.c"; then
  ok "bootstrap/wombat_c.c == Stage 2 == Stage 3 bit-for-bit"
else
  fail "bootstrap fixed-point mismatch"
fi

echo "=== 2. Native Runtime, Slabs/RC, Memory Safety, Streams, HAMT, TCO & JSON ==="
if cc -std=c99 -O2 -Wall -Wextra -Werror -pthread -I"$RT" tests/native/test_slab_rc.c "$RT/wombat_rt.c" -lm -o "$TMPD/test_slab_rc" 2>&1; then
  if out="$("$TMPD/test_slab_rc" 2>&1)"; then
    assert_contains "9-class TLS slabs, 24-bit RC, HAMT/ListBuf & 4-thread isolation" "$out" "ALL CHECKS PASSED"
  else
    fail "test_slab_rc execution" "$out"
  fi
else
  fail "compile test_slab_rc.c" "cc failed"
fi
out="$("$BIN" build-c "$WLIB" "$RT" tests/native/test_runtime.w "$TMPD/test_runtime" 2>&1)"
run_out="$("$TMPD/test_runtime" 2>&1)"
assert_contains "compiled test_runtime.w executes cleanly" "$run_out" "[native-runtime] ALL CHECKS PASSED"

echo "=== 3. Static Checker (Topos Sizes, Memory, Streams, Effect Promotion) ==="
for ex in topos_and_classes complex_impls nat_impls list_impls vect_rigidity rational_and_set nat_monoid_clean tla_counter_and_mutex approx_numbers; do
  if out="$("$BIN" check "$WLIB" "examples/${ex}.w" 2>&1)"; then
    ok "check examples/${ex}.w"
  else
    fail "check examples/${ex}.w" "$out"
  fi
done

chk_rt="$("$BIN" check "$WLIB" tests/native/test_runtime.w 2>&1)"
assert_contains "local effect encapsulation promotes sumList" "$chk_rt" "sumList"

# Negative static checks
cat > "$TMPD/neg_paradox.w" <<EOF
%/include $WH
\`bad : Type = Type;
unit
EOF
if out="$("$BIN" check "$WLIB" "$TMPD/neg_paradox.w" 2>&1)"; then
  fail "rejects Type : Type paradox" "unexpectedly succeeded"
else
  ok "rejects Type : Type paradox"
fi

cat > "$TMPD/neg_nested_ref.w" <<EOF
%/include $WH
\`bad : Assignable(Assignable(Nat)) = new(Assignable(Nat), new(Nat, 0));
unit
EOF
if out="$("$BIN" check "$WLIB" "$TMPD/neg_nested_ref.w" 2>&1)"; then
  fail "rejects Assignable(Assignable(Nat))" "unexpectedly succeeded"
else
  ok "rejects Assignable(Assignable(Nat))"
fi

cat > "$TMPD/neg_impure_stream.w" <<EOF
%/include $WH
\`g = new Nat 0;
\`bad = {' Nat : g +:= 1; yield(g.get) };
unit
EOF
if out="$("$BIN" check "$WLIB" "$TMPD/neg_impure_stream.w" 2>&1)"; then
  fail "rejects impure pure stream" "unexpectedly succeeded"
else
  ok "rejects impure pure stream"
fi

cat > "$TMPD/neg_syntax.w" <<EOF
%/include $WH
\`bad = §§§;
EOF
if out="$("$BIN" check "$WLIB" "$TMPD/neg_syntax.w" 2>&1)"; then
  fail "reports clean syntax error" "unexpectedly succeeded"
else
  assert_contains "reports clean syntax error" "$out" "[wombat-c] syntax error at"
fi

echo "=== 4. Native Precedence & Bracketing Linter ==="
out="$("$BIN" lint "$WLIB" examples/topos_and_classes.w 2>&1)"
assert_contains "lint clean example (0 warnings)" "$out" "0 precedence/bracketing warnings"

cat > "$TMPD/lint_warns.w" <<EOF
%/include $WH
\`a = 1+2 × 3;
\`b = □% A Implies% B;
\`c = x | f + 1;
EOF
out="$("$BIN" lint "$WLIB" "$TMPD/lint_warns.w" 2>&1 || true)"
assert_contains "lint catches W002" "$out" "W002"
assert_contains "lint catches W005" "$out" "W005"
assert_contains "lint catches W006" "$out" "W006"

echo "=== 5. Native Mitchell-Bénabou & TLA+ Formal Proof Checker ==="
out="$("$BIN" strict-proofs "$WLIB" wlib/spec/rigidity.wh 2>&1)"
assert_contains "strict-proofs wlib/spec/rigidity.wh" "$out" "3/3 theorems complete, 0 \$TBS hole(s)"

{ printf "%%/include %s\n" "$WH"; cat tests/big/natUniqueIso.w; } > "$TMPD/natUniqueIso_full.w"
out="$("$BIN" strict-proofs "$WLIB" "$TMPD/natUniqueIso_full.w" 2>&1)"
assert_contains "strict-proofs 246-line Dedekind natUniqueIso.w" "$out" "3/3 theorems complete, 0 \$TBS hole(s)"

out="$("$BIN" check-proofs "$WLIB" examples/nat_monoid_clean.w 2>&1)"
assert_contains "check-proofs examples/nat_monoid_clean.w" "$out" "10/11 theorems complete, 1 \$TBS hole(s)"

if "$BIN" strict-proofs "$WLIB" examples/nat_monoid_clean.w >/dev/null 2>&1; then
  fail "strict-proofs rejects \$TBS hole" "unexpectedly succeeded"
else
  ok "strict-proofs rejects \$TBS hole in nat_monoid_clean.w"
fi

cat > "$TMPD/bad_proof.w" <<EOF
%/include $WH
\`bad : Nat.zero =% Nat.succ(Nat.zero) = @(Nat.zero =% Nat.succ(Nat.zero));
EOF
if out="$("$BIN" check-proofs "$WLIB" "$TMPD/bad_proof.w" 2>&1)"; then
  fail "check-proofs rejects fake reflexivity" "unexpectedly succeeded"
else
  assert_contains "check-proofs rejects fake reflexivity" "$out" "[proofs] ERROR:"
fi

echo "=== 6. Native Mini-TLC Finite-State TLA+ Model Checker ==="
out="$("$BIN" check-tla "$WLIB" examples/tla_counter_and_mutex.w 2>&1)"
assert_contains "check-tla CounterSafe% OK" "$out" "[tla] OK CounterSafe%"
assert_contains "check-tla CounterLive% OK" "$out" "[tla] OK CounterLive%"
assert_contains "check-tla MutexSafe% OK" "$out" "[tla] OK MutexSafe%"
assert_contains "check-tla P2NoStarve% OK" "$out" "[tla] OK P2NoStarve%"

cat > "$TMPD/bad_tla.w" <<EOF
%/include $WH
\`St = < : \`n : Nat; >;
\`Vars = { St\`s =>> Nat : s.n };
\`Init : StateProp(St) = { St\`s =>> Prop : s.n =% 0 };
\`Next : StepProp(St) = { St\`s * St\`s' =>> Prop : (s.n <% 5) And% (s'.n =% s.n + 1) };
\`Spec : TempProp(St) = Init And% □%[Next]_Vars;
\`TooSmall% = Spec Implies% □%{ St\`s =>> Prop : s.n <=% 2 };
EOF
if out="$("$BIN" check-tla "$WLIB" "$TMPD/bad_tla.w" 2>&1)"; then
  fail "check-tla catches safety violation" "unexpectedly succeeded"
else
  assert_contains "check-tla catches safety violation with stem" "$out" "stem:"
fi

echo "=== 7. Native Live Stdio JSON-RPC 2.0 LSP Server ==="
lsp_frame() {
  local body="$1"
  local len
  len=$(printf "%s" "$body" | wc -c)
  printf "Content-Length: %d\r\n\r\n%s" "$len" "$body"
}

LSP_URI="file://$TMPD/lsp_demo.w"
LSP_TEXT="%/include ${WH}\\n\`Complex = < : \`re : Real; \`im : Real; >;\\n\`bad = 1+2 × 3;\\n\`p = □% A Implies% B;\\n"
LSP_COMP_TEXT="${LSP_TEXT}\`a = \\\\box\\n\`e = Bool.\\n"
{
  lsp_frame '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"processId":null,"rootUri":null,"capabilities":{}}}'
  lsp_frame "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{\"textDocument\":{\"uri\":\"$LSP_URI\",\"languageId\":\"wombat\",\"version\":1,\"text\":\"$LSP_TEXT\"}}}"
  lsp_frame "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/hover\",\"params\":{\"textDocument\":{\"uri\":\"$LSP_URI\"},\"position\":{\"line\":2,\"character\":9}}}"
  lsp_frame "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/documentSymbol\",\"params\":{\"textDocument\":{\"uri\":\"$LSP_URI\"}}}"
  lsp_frame "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/codeAction\",\"params\":{\"textDocument\":{\"uri\":\"$LSP_URI\"},\"range\":{\"start\":{\"line\":2,\"character\":7},\"end\":{\"line\":2,\"character\":14}},\"context\":{\"diagnostics\":[]}}}"
  lsp_frame "{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/inlayHint\",\"params\":{\"textDocument\":{\"uri\":\"$LSP_URI\"},\"range\":{\"start\":{\"line\":0,\"character\":0},\"end\":{\"line\":6,\"character\":0}}}}"
  lsp_frame "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":\"$LSP_URI\",\"version\":2},\"contentChanges\":[{\"text\":\"$LSP_COMP_TEXT\"}]}}"
  lsp_frame "{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"textDocument/completion\",\"params\":{\"textDocument\":{\"uri\":\"$LSP_URI\"},\"position\":{\"line\":4,\"character\":9}}}"
  lsp_frame "{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"textDocument/completion\",\"params\":{\"textDocument\":{\"uri\":\"$LSP_URI\"},\"position\":{\"line\":5,\"character\":10}}}"
  lsp_frame '{"jsonrpc":"2.0","id":8,"method":"shutdown","params":null}'
  lsp_frame '{"jsonrpc":"2.0","method":"exit","params":null}'
} | "$BIN" lsp "$WLIB" > "$TMPD/lsp_out.txt" 2>"$TMPD/lsp_err.txt"
LSP_OUT="$(cat "$TMPD/lsp_out.txt")"
assert_contains "LSP initialize returns wombat4-lsp" "$LSP_OUT" '"name":"wombat4-lsp"'
assert_contains "LSP publishDiagnostics catches W002" "$LSP_OUT" '"code":"W002"'
assert_contains "LSP publishDiagnostics catches W005" "$LSP_OUT" '"code":"W005"'
assert_contains "LSP hover returns Parsed as: (1 + (2 × 3))" "$LSP_OUT" "(1 + (2 × 3))"
assert_contains "LSP documentSymbol indexes Complex + re" "$LSP_OUT" '"name":"Complex"'
assert_contains "LSP codeAction offers [W002] quick fix" "$LSP_OUT" '[W002]'
assert_contains "LSP inlayHint emits ghost parens" "$LSP_OUT" '"label":"("'
assert_contains "LSP completion expands \\box to □%" "$LSP_OUT" '"newText":"□%"'
assert_contains "LSP completion lists Bool.true" "$LSP_OUT" '"label":"true"'

echo "=== 8. Native Literate Wombat PDFs & -I External Include Paths ==="
if [ "${WOMBAT_TEST_QUICK:-0}" = "1" ]; then
  ok "literate PDF skipped (WOMBAT_TEST_QUICK=1)"
else
  if "$BIN" literate "$WLIB" "$RT" examples/literate_demo.w "$TMPD/literate_demo.pdf" "$TMPD/literate_demo.tex" >/dev/null 2>&1; then
    magic="$(head -c 5 "$TMPD/literate_demo.pdf")"
    if [ "$magic" = "%PDF-" ] && grep -qF '\mathrm{verified}\;\checkmark' "$TMPD/literate_demo.tex"; then
      ok "literate PDF + live @verify: examples/literate_demo.w"
    else
      fail "literate PDF output check: examples/literate_demo.w" "invalid PDF header or missing verified mark"
    fi
  else
    fail "literate build failed: examples/literate_demo.w"
  fi
fi

# Negative @verify check (core wombat.wh, no sciw needed)
cat > "$TMPD/bad_lit.w" <<EOF
%/include $WH
\`badCheck = (2 + 2 == 5);
#% @verify 2 + 2 = 5 : badCheck
badCheck
EOF
if out="$("$BIN" tex "$WLIB" "$RT" "$TMPD/bad_lit.w" "$TMPD/bad_lit.tex" 2>&1)"; then
  fail "literate aborts on false @verify" "unexpectedly succeeded"
else
  assert_contains "literate aborts on false @verify" "$out" "@verify 'badCheck'"
fi

# External library include path `-I <dir>` check (used by companion repos like wombat-sciw)
mkdir -p "$TMPD/extlib"
cat > "$TMPD/extlib/ext_math.wh" <<EOF
%/include wombat.wh
\`extTriple = { Nat\`n =>> Nat : n × 3 };
EOF
cat > "$TMPD/use_ext.w" <<EOF
%/include ext_math.wh
%/include $WLIB/std/io.wh
print(toString(extTriple(14)));
unit
EOF
if out="$("$BIN" -I "$TMPD/extlib" build-c "$WLIB" "$RT" "$TMPD/use_ext.w" "$TMPD/use_ext_bin" 2>&1)"; then
  ext_out="$("$TMPD/use_ext_bin" 2>&1)"
  assert_contains "-I external library include path compiles and runs (42)" "$ext_out" "42"
else
  fail "-I external library include path" "$out"
fi

echo "=== 9. Law-Guarded Contract Verification (LAWS.wh / PROOF.w) ==="
if out="$("$BIN" verify-laws "$WLIB" examples/laws_demo 2>&1)"; then
  assert_contains "verify-laws examples/laws_demo passes 4/4 laws" "$out" "OK (4/4 laws verified, 0 \$TBS holes)"
else
  fail "verify-laws examples/laws_demo" "$out"
fi

if out="$("$BIN" verify-laws "$WLIB" examples/laws_demo/LAWS.wh examples/laws_demo/PROOF.w 2>&1)"; then
  assert_contains "verify-laws explicit LAWS.wh + PROOF.w passes" "$out" "PASS [tla] CounterLive%"
else
  fail "verify-laws explicit files" "$out"
fi

# Negative 1: missing proof for a declared law
cat > "$TMPD/proof_missing.w" <<EOF
%/include $WLIB/wombat.wh
%/include $ROOT/examples/laws_demo/LAWS.wh
unit
EOF
if out="$("$BIN" verify-laws "$WLIB" examples/laws_demo/LAWS.wh "$TMPD/proof_missing.w" 2>&1)"; then
  fail "verify-laws rejects missing law proof" "unexpectedly succeeded"
else
  assert_contains "verify-laws rejects missing law proof" "$out" "MISSING [prop] AddZeroRight%"
fi

# Negative 2: $TBS hole in PROOF.w
cat > "$TMPD/proof_hole.w" <<EOF
%/include $WLIB/wombat.wh
%/include $ROOT/examples/laws_demo/LAWS.wh
\`proofAddZeroRight : AddZeroRight% = \$TBS;
\`proofAddAssoc : AddAssoc% = \$TBS;
unit
EOF
if out="$("$BIN" verify-laws "$WLIB" examples/laws_demo/LAWS.wh "$TMPD/proof_hole.w" 2>&1)"; then
  fail "verify-laws rejects \$TBS hole" "unexpectedly succeeded"
else
  assert_contains "verify-laws rejects \$TBS hole" "$out" "unfilled \$TBS hole"
fi

# Negative 3: sneaky weakened Prop law in PROOF.w (redefines AddZeroRight% to ⊤ and proves @⊤)
cat > "$TMPD/proof_weakened.w" <<EOF
%/include $WLIB/wombat.wh
%/include $ROOT/examples/laws_demo/LAWS.wh
\`AddZeroRight% : Prop = ⊤;
\`proofAddZeroRight : AddZeroRight% = @⊤;
unit
EOF
if out="$("$BIN" verify-laws "$WLIB" examples/laws_demo/LAWS.wh "$TMPD/proof_weakened.w" 2>&1)"; then
  fail "verify-laws rejects weakened Prop law" "unexpectedly succeeded"
else
  assert_contains "verify-laws rejects weakened Prop law" "$out" "WEAKENED [prop] AddZeroRight%"
fi

# Negative 4: sneaky weakened TLA+ law in PROOF.w (changes CounterSafe% bound from 5 to 99)
cat > "$TMPD/proof_tla_weak.w" <<EOF
%/include $WLIB/wombat.wh
%/include $ROOT/examples/laws_demo/LAWS.wh
\`CounterSafe% = CounterSpec Implies% □%{ CounterState\`s =>> Prop : s.n <=% 99 };
unit
EOF
if out="$("$BIN" verify-laws "$WLIB" examples/laws_demo/LAWS.wh "$TMPD/proof_tla_weak.w" 2>&1)"; then
  fail "verify-laws rejects weakened TLA+ law" "unexpectedly succeeded"
else
  assert_contains "verify-laws rejects weakened TLA+ law" "$out" "WEAKENED [tla] CounterSafe%"
fi

echo "=== 10. Mechanical Structural-Descent Totality for =>> ==="
cat > "$TMPD/tot_good.w" <<EOF
%/include $WLIB/wombat.wh
\`fact = { Nat\`n =>> Nat : ({ : n = 0; 1 } ~ { : n × fact(n - 1) })(unit) };
\`ack = { Nat\`m * Nat\`n =>> Nat :
  ({ : m = 0; n + 1 } ~
   { : n = 0; ack(m - 1, 1) } ~
   { : ack(m - 1, ack(m, n - 1)) })(unit)
};
\`gcd = { Nat\`a * Nat\`b =>> Nat :
  ({ : b = 0; a } ~ { : gcd(b, intMod(a, b)) })(unit)
};
\`isEven = { Nat\`n =>> Bool : ({ : n = 0; Bool.true } ~ { : isOdd(n - 1) })(unit) };
\`isOdd  = { Nat\`n =>> Bool : ({ : n = 0; Bool.false } ~ { : isEven(n - 1) })(unit) };
\`collatz = { Nat\`n => Nat :
  ({ : n <= 1; 0 } ~
   { : intMod(n, 2) = 0; 1 + collatz(bitShr(n, 1)) } ~
   { : 1 + collatz(3 × n + 1) })(unit)
};
unit
EOF
if out="$("$BIN" check "$WLIB" "$TMPD/tot_good.w" 2>&1)"; then
  assert_contains "accepts fact, Ackermann (lex), gcd, mutual isEven/isOdd & partial collatz" "$out" "total-verified: 3"
else
  fail "tot_good.w totality check" "$out"
fi

cat > "$TMPD/tot_spin.w" <<EOF
%/include $WLIB/wombat.wh
\`spin = { Nat\`n =>> Nat : spin(n) };
unit
EOF
if out="$("$BIN" check "$WLIB" "$TMPD/tot_spin.w" 2>&1)"; then
  fail "rejects direct non-descending =>> spin(n)" "unexpectedly succeeded"
else
  assert_contains "rejects direct non-descending =>> spin(n)" "$out" "without proven structural descent"
fi

cat > "$TMPD/tot_grow.w" <<EOF
%/include $WLIB/wombat.wh
\`grow = { Nat\`n =>> Nat : grow(n + 1) };
unit
EOF
if out="$("$BIN" check "$WLIB" "$TMPD/tot_grow.w" 2>&1)"; then
  fail "rejects upward-growing =>> grow(n + 1)" "unexpectedly succeeded"
else
  assert_contains "rejects upward-growing =>> grow(n + 1)" "$out" "without proven structural descent"
fi

cat > "$TMPD/tot_mutual.w" <<EOF
%/include $WLIB/wombat.wh
\`ping = { Nat\`n =>> Nat : pong(n) };
\`pong = { Nat\`n =>> Nat : ping(n) };
unit
EOF
if out="$("$BIN" check "$WLIB" "$TMPD/tot_mutual.w" 2>&1)"; then
  fail "rejects non-descending mutual =>> cycle" "unexpectedly succeeded"
else
  assert_contains "rejects non-descending mutual =>> cycle" "$out" "mutually recursive"
fi

cat > "$TMPD/tot_collatz.w" <<EOF
%/include $WLIB/wombat.wh
\`collatzTotal = { Nat\`n =>> Nat :
  ({ : n <= 1; 0 } ~
   { : intMod(n, 2) = 0; 1 + collatzTotal(bitShr(n, 1)) } ~
   { : 1 + collatzTotal(3 × n + 1) })(unit)
};
unit
EOF
if out="$("$BIN" check "$WLIB" "$TMPD/tot_collatz.w" 2>&1)"; then
  fail "rejects Collatz marked total (=>>)" "unexpectedly succeeded"
else
  assert_contains "rejects Collatz marked total (=>>)" "$out" "collatzTotal"
fi

if out="$("$BIN" check "$WLIB" compiler_w/wombat_c.w 2>&1)"; then
  assert_contains "self-checks entire compiler_w/wombat_c.w totality" "$out" "total-verified:"
else
  fail "self-check compiler_w/wombat_c.w totality" "$out"
fi

echo "=== 11. Structured, Contention-Free Fork-Join Parallelism ==="
cat > "$TMPD/par_impure_io.w" <<EOF
%/include $WLIB/wombat.wh
%/include $WLIB/std/list.wh
%/include $WLIB/std/io.wh
parMap(print, ["a", "b"])
EOF
if out="$("$BIN" check "$WLIB" "$TMPD/par_impure_io.w" 2>&1)"; then
  fail "rejects impure I/O action in parMap" "unexpectedly succeeded"
else
  assert_contains "rejects impure I/O action in parMap" "$out" "parallelism error"
fi

cat > "$TMPD/par_impure_ref.w" <<EOF
%/include $WLIB/wombat.wh
%/include $WLIB/std/list.wh
\`shared = new Nat 0;
\`badAct = { Nat\`x ~>> Nat : shared +:= x; shared.get };
parMap(badAct, [1, 2, 3])
EOF
if out="$("$BIN" check "$WLIB" "$TMPD/par_impure_ref.w" 2>&1)"; then
  fail "rejects un-encapsulated shared-ref action in parMap" "unexpectedly succeeded"
else
  assert_contains "rejects un-encapsulated shared-ref action in parMap" "$out" "parallelism error"
fi

# Verify deterministic parity between WOMBAT_THREADS=1 and WOMBAT_THREADS=4
if out="$("$BIN" build-c "$WLIB" "$RT" tests/native/test_runtime.w "$TMPD/test_par_bin" 2>&1)"; then
  out1="$(WOMBAT_THREADS=1 "$TMPD/test_par_bin" 2>&1)"
  out4="$(WOMBAT_THREADS=4 "$TMPD/test_par_bin" 2>&1)"
  if [ "$out1" = "$out4" ] && printf "%s" "$out4" | grep -qF "ALL CHECKS PASSED"; then
    ok "parMap/parFold/parBoth/parRangeMap deterministic across 1 and 4 threads"
  else
    fail "parallel determinism (1 vs 4 threads)" "t1=$out1 t4=$out4"
  fi
else
  fail "compile test_runtime.w for parallel determinism" "$out"
fi

echo ""
echo "========================================"
echo "Wombat4 Native Test Summary: $PASS passed, $FAIL failed (ZERO Python)"
echo "========================================"
[ "$FAIL" -eq 0 ]
