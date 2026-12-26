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

# 8. Stage B4: Selective Hotness & Perceus In-Place Reuse (confined locals + fresh chains + COW safety)
`buildConfined = { Nat`n ~>> (List(Int) * Int) :
  `acc = local List(Int) [];
  `m = local Map(String, Int) emptyMap;
  `fs = local FinSet(Int) emptyFinSet;
  `i = local Nat 0;
  `loop = { :
    ({ : i.get < n;
       acc := listAppend(acc.get, i.get);
       m := m.get.put("k" + toString(i.get), i.get × 2);
       fs := fs.get.add(i.get);
       i +:= 1;
       loop()
     } ~ { : unit })(unit)
  };
  loop();
  acc := listSetAt(acc.get, 3, 999);
  (acc.get, m.get.get("k5") + fs.get.size)
};

`buildPureConfinedList = { Nat`n ~>> List(Int) :
  `acc = local List(Int) [];
  for `k in listRange(n) do
    acc := listAppend(acc.get, k × 3)
  od;
  acc := listSetAt(acc.get, 2, 777);
  acc.get
};

`buildPureConfinedMap = { Nat`n ~>> Map(String, Int) :
  `m = local Map(String, Int) emptyMap;
  for `k in listRange(n) do
    m := m.get.put("k" + toString(k), k × 10)
  od;
  m.get
};

`reuseBefore = heapInplaceReuses(unit);
`clRes = buildPureConfinedList(30);
clRes.length = 30;
clRes.at(2) = 777;
clRes.at(4) = 12;
`cmRes = buildPureConfinedMap(30);
cmRes.size = 30;
cmRes.get("k7") = 70;
`chainedMap = emptyMap.put("a", 1).put("b", 2).put("c", 3).put("d", 4);
chainedMap.size = 4;
chainedMap.get("d") = 4;
`reuseAfter = heapInplaceReuses(unit);
(reuseAfter >? reuseBefore) = Bool.true;

# Verify HOT (snapshotted) accumulator preserves snapshot immutably
`hotSnapTest = { Unit _ ~>> (Int * Int) :
  `m = local Map(String, Int) emptyMap;
  m := m.get.put("x", 10);
  `snap = m.get;
  m := m.get.put("x", 99);
  (snap.get("x"), m.get.get("x"))
};
(`snapV, `newV) = hotSnapTest(unit);
snapV = 10;
newV = 99;

# Verify transactional `~` rollback does NOT corrupt confined list
`txList = local List(Int) [1, 2];
`txListRes = ({ : txList := listAppend(txList.get, 999); @⊥ } ~ { : txList.get })(unit);
txListRes.length = 2;

# 9. Stage B5: Structured, Contention-Free Binary Fork-Join Parallelism
`sqFn = { Int`x =>> Int : x × x };
`pmRes = parMap(sqFn, [1, 2, 3, 4, 5, 6, 7, 8]);
pmRes = [1, 4, 9, 16, 25, 36, 49, 64];

# Locally-encapsulated `~>>` -> `=>>` (`sumList` uses private `local` cell!) runs lock-free in parallel!
`chunks = [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14], [15, 16]];
`chunkSums = parMap(sumList, chunks);
chunkSums = [6, 15, 24, 33, 27, 31];

# `parRangeMap` + `parFold` associative binary tree reduction
`squares100 = parRangeMap({ Int`k =>> Int : k × k }, 100);
squares100.length = 100;
squares100.at(9) = 81;
`parAdd = { Int`a * Int`b =>> Int : a + b };
`sumSq100 = parFold(parAdd, 0, squares100);
sumSq100 = 328350;

# `parBoth` runs two independent computations concurrently (including private `local` + `~` rollback)
(`pbL, `pbR) = parBoth(
  { Unit _ =>> Int : sumTo(2000, 0) },
  { Unit _ ~>> Int :
    `loc = local Int 10;
    `v = ({ : loc := 999; @⊥ } ~ { : loc.get })(unit);
    v + sumList([1, 2, 3, 4, 5])
  }
);
pbL = 2001000;
pbR = 25;

# 10. Partial Nat subtraction combining with Int subtraction (`3 - 5` = `-2 : Int`, fails in Nat context!)
subNat(5, 3) = 2;
({ : subNat(3, 5); Bool.false } ~ { : Bool.true })(unit) = Bool.true;
`iSub : Int = 3 - 5;
iSub = 0 - 2;
`nSubOk : Nat = 5 - 3;
nSubOk = 2;
({ : `nSubBad : Nat = 3 - 5; Bool.false } ~ { : Bool.true })(unit) = Bool.true;
`incNat = { Nat`n =>> Nat : n + 1 };
incNat(5 - 3) = 3;
({ : incNat(3 - 5); Bool.false } ~ { : Bool.true })(unit) = Bool.true;
`retNatFail = { Int`a * Int`b => Nat : a - b };
retNatFail(5, 3) = 2;
({ : retNatFail(3, 5); Bool.false } ~ { : Bool.true })(unit) = Bool.true;

# 11. Prefix `-` (MonoidWithInv partial inverse: `$ + $out = zero`)
`negZeroNat : Nat = -0;
negZeroNat = 0;
`negThreeInt : Int = -3;
negThreeInt = 0 - 3;
(-(-5)) = 5;
({ : `negBadNat : Nat = -3; Bool.false } ~ { : Bool.true })(unit) = Bool.true;
({ : incNat(-3); Bool.false } ~ { : Bool.true })(unit) = Bool.true;
# Precedence 82 sits between ×/÷ (80) and ^ (85): -2 ^ 2 = -(2 ^ 2) = -4
(-2 ^ 2) = -4;
(-2 ^ 3) = -8;
(-3 × 4) = -12;
(3 × -4) = -12;
(10 + -3) = 7;
(10 - -3) = 13;
`negFloat = -2.5;
(negFloat + 2.5) = 0.0;
`negCell = local(Int, 7);
(-negCell) = -7;
({ : $ = -1; 42 } ~ { : 0 })(-1) = 42;

print("[native-runtime] ALL CHECKS PASSED");
unit
