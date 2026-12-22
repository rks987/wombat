%/include ../../wlib/wombat.wh
%/include ../../wlib/std/string.wh
%/include ../../wlib/std/list.wh
%/include ../../wlib/std/map.wh
%/include ../../wlib/std/io.wh
%/include ../../wlib/std/json.wh

# tests/native/test_runtime.w -- Pure-Wombat4 Native Runtime, Memory, Streams, HAMT, TCO & JSON Suite

# 1. Self tail-call optimization (50,000 iterations without overflowing stack)
`sumTo = { Nat`n * Nat`acc =>> Nat :
  ({ : n = 0; acc } ~ { : sumTo(n - 1, acc + n) })(unit)
};
sumTo(50000, 0) = 1250025000;

# 2. Algebraic DisjointUnion + Structure evaluator
`BinOp = < : `lhs : Any; `rhs : Any; >;
`Expr = DisjointUnion(
  .lit -> Int,
  .add -> BinOp,
  .mul -> BinOp
);
`evalExpr = { Expr`e =>> Int :
  e | (
    { : $ = Expr.lit `n; n } ~
    { : $ = Expr.add `p; evalExpr(p.lhs) + evalExpr(p.rhs) } ~
    { : $ = Expr.mul `p; evalExpr(p.lhs) × evalExpr(p.rhs) }
  )
};
`tree = Expr.mul(@<BinOp :
  lhs = Expr.add(@<BinOp : lhs = Expr.lit(2); rhs = Expr.lit(3);>);
  rhs = Expr.lit(7);
>);
evalExpr(tree) = 35;

# 3. Four-tier memory safety: new/delete/isAlive, local, withRegion, and transactional `~` rollback
`h = new Nat 10;
isAlive(h) = Bool.true;
h +:= 5;
h.get = 15;
delete(h);
isAlive(h) = Bool.false;

`txCell = local Nat 100;
`txRes = ({ : txCell := 999; @⊥ } ~ { : txCell.get })(unit);
txRes = 100;

`regRes = withRegion({ Region`r ~>> Nat :
  `a = regionNew(r, Nat, 20);
  `b = regionNew(r, Nat, 22);
  a.get + b.get
});
regRes = 42;

# 4. Local effect encapsulation (`~>>` promoted to pure `=>>`)
`sumList = { List(Nat)`xs ~>> Nat :
  `acc = local Nat 0;
  for `x in xs do acc +:= x od;
  acc.get
};
sumList([1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) = 55;

# 5. Pure lazy streams (`{' ... }`, `yield`, `yieldFrom`, `take`, `for`)
`evens = {' Nat :
  yield(2);
  yield(4);
  yieldFrom({' Nat : yield(6); yield(8) })
};
take(3, evens) = [2, 4, 6];
`sTot = local Nat 0;
for `v in evens do sTot +:= v od;
sTot.get = 20;

# 6. Persistent 32-way HAMT Map & FinSet + regex + UTF-8 strings
`m0 = emptyMap;
`m1 = m0.put("a", 1).put("b", 2).put("c", 3);
m0.has("a") = Bool.false;
m1.get("b") = 2;
m1.size = 3;

`fs = finSetFromList(["x", "y", "x", "z"]);
fs.size = 3;
fs.has("y") = Bool.true;

regexMatchAt("[a-z]+[0-9]+", "wombat4", 0) = "wombat4";
({ : regexMatchAt("[a-z]+[0-9]+", "123", 0); Bool.false } ~ { : Bool.true })(unit) = Bool.true;

# 7. Pure-Wombat4 RFC 8259 JSON parser & encoder (with Unicode escapes)
(`jOk, `jVal) = jsonParse("{\"name\":\"Wombat4\",\"box\":\"\\u25a1%\",\"nums\":[1,2,3],\"ok\":true}");
jOk = Bool.true;
jAsStr(jGet(jVal, "name"), "") = "Wombat4";
jAsStr(jGet(jVal, "box"), "") = "□%";
jAsBool(jGet(jVal, "ok"), Bool.false) = Bool.true;

print("[native-runtime] ALL CHECKS PASSED");
unit
