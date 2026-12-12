%/include ../wlib/wombat.wh
# examples/list_impls.w -- Three implementations of List(X) with different
# performance profiles:
#   1. ConsList(X)  -- O(1) cons/head/tail, O(n) len/index/append
#   2. ArrayList(X) -- O(1) len/index, O(n) cons/append
#   3. RopeList(X)  -- O(1) len, O(log n) append/splitAt/index/cons
#
# Because ListSpec(X) is rigid (initial algebra), all three coexist peacefully,
# fast converters commute automatically, and pragmas / runtime adaptive policies
# can switch between them transparently.

%^package wombat.examples.list_impls
%^import wombat.spec.nat
%^import wombat.spec.list

# ============================================================================
# Implementation 1: Linked ConsList(X)
# ============================================================================
`ConsRep (``X:Type) = DisjointUnion(.nil -> Unit, .cons -> X * ConsRep(X));

foreach X:Type do
  `consNil : ConsRep(X) = ConsRep(X).nil(unit);
  `consOp : (X * ConsRep(X)) <=>> ConsRep(X) = { (X`h * ConsRep(X)`t) <=>> ConsRep(X)`out :
    out = ConsRep(X).cons(h, t);
    (h, t) = out | { : $ = ConsRep(X).cons(`a, `b) ; (a, b) };
  };

  `ConsListImpl : ListSpec(X)(ConsRep(X)) = @< ListSpec(X)(ConsRep(X)) :
    List = ConsRep(X);
    nil = consNil;
    cons = consOp;
    consNotNil = $TBS;
    foldUnique = $TBS;
    induct = $TBS;
  >;

  List(X) implementedBy ConsListImpl;
od;

# ============================================================================
# Implementation 2: Contiguous ArrayList(X) = (length : Nat, at : Fin(length) =>> X)
# Optimal for random indexing, O(1) length, and cache-local iteration.
# ============================================================================
`ArrayRep (``X:Type) = < :
  `size : Nat;
  `at : Fin(size) =>> X;
>;

foreach X:Type do
  `arrNil : ArrayRep(X) = @< ArrayRep(X) :
    size = Nat.zero;
    at = { Fin(Nat.zero)`i =>> X : i : Empty }; # vacuous total function from Empty
  >;

  `arrCons : (X * ArrayRep(X)) <=>> ArrayRep(X) = { (X`h * ArrayRep(X)`a) <=>> ArrayRep(X)`out :
    out = @< ArrayRep(X) :
      size = Nat.succ(a.size);
      at = { Fin(Nat.succ(a.size))`i =>> X :
        i | (
          { : $ = Nat.zero ; h }
        + { : $ = Nat.succ `k ; a.at(k) }
        )
      };
    >;
    (h, a) = out | { ArrayRep(X)`arr => (X * ArrayRep(X)) :
      Nat.succ `prevSize = arr.size;
      (arr.at(Nat.zero), @< ArrayRep(X) :
        size = prevSize;
        at = { Fin(prevSize)`k =>> X : arr.at(Nat.succ k) };
      >)
    };
  };

  `ArrayListImpl : ListSpec(X)(ArrayRep(X)) = @< ListSpec(X)(ArrayRep(X)) :
    List = ArrayRep(X);
    nil = arrNil;
    cons = arrCons;
    consNotNil = $TBS;
    foldUnique = $TBS;
    induct = $TBS;
  >;

  List(X) implementedBy ArrayListImpl;

  # Fast O(1) overrides for ArrayList (discharging evilness via proof)
  `arrLenFast : ArrayRep(X) 🕱=>> Nat = { ArrayRep(X)`a 🕱=>> Nat : a.size };
  arrLenFast fastOverride List(X).len by $TBS;

  `arrIndexFast : ArrayRep(X) * Nat 🕱=> X = { ArrayRep(X)`a * Nat`i 🕱=> X :
    i < a.size;
    a.at(i)
  };
  arrIndexFast fastOverride List(X).index by $TBS;

  # Fast O(n) converter ArrayRep(X) -> ConsRep(X)
  # Proving it preserves nil and cons guarantees equality with canonical unique iso!
  `arrToCons : ArrayRep(X) =>> ConsRep(X) = { ArrayRep(X)`a =>> ConsRep(X) :
    `build = { Nat`idx =>> ConsRep(X) :
      idx | (
        { : $ = a.size ; ConsRep(X).nil(unit) }
      + { : $ < a.size ; ConsRep(X).cons(a.at(idx), build(Nat.succ idx)) }
      )
    };
    build(Nat.zero)
  };

  arrToCons fastConvert (ArrayListImpl, ConsListImpl) by $TBS;
od;

# ============================================================================
# Implementation 3: Weight-balanced RopeList(X) (binary tree of ArrayRep chunks)
# Optimal for O(log n) concatenation, splitting, and balanced indexing.
# ============================================================================
`RopeNode (``X:Type) = DisjointUnion(
  .empty -> Unit,
  .leaf  -> ArrayRep(X),
  .branch -> < : `weight : Nat; `left : RopeNode(X); `right : RopeNode(X); >
);

foreach X:Type do
  `ropeLen : RopeNode(X) =>> Nat = { RopeNode(X)`r =>> Nat :
    r | (
      { : $ = RopeNode(X).empty(unit) ; Nat.zero }
    + { : $ = RopeNode(X).leaf(`chunk) ; chunk.size }
    + { : $ = RopeNode(X).branch(`b) ; b.weight }
    )
  };

  `ropeConcat : RopeNode(X) * RopeNode(X) =>> RopeNode(X) = { RopeNode(X)`l * RopeNode(X)`r =>> RopeNode(X) :
    (l, r) | (
      { : $ = (RopeNode(X).empty(unit), `y) ; y }
    + { : $ = (`x, RopeNode(X).empty(unit)) ; x }
    + { : (`x, `y) = $ ;
        RopeNode(X).branch(@< :
          weight = ropeLen(x) + ropeLen(y);
          left = x;
          right = y;
        >)
      }
    )
  };

  `ropeIndexFast : RopeNode(X) * Nat 🕱=> X = { RopeNode(X)`r * Nat`i 🕱=> X :
    r | (
      { : $ = RopeNode(X).leaf(`chunk) ; i < chunk.size ; chunk.at(i) }
    + { : $ = RopeNode(X).branch(`b) ;
        `lw = ropeLen(b.left);
        i | (
          { : $ < lw ; ropeIndexFast(b.left, i) }
        + { : $ >= lw ; ropeIndexFast(b.right, i - lw) }
        )
      }
    )
  };

  # Note: RopeNode(X) itself has multiple trees representing the same sequence!
  # So RopeList is a QUOTIENT implementation of List(X) modulo sequence equivalence
  # (two ropes are equivalent iff they flatten to the same ArrayRep/ConsRep).
  `ropeFlatten : RopeNode(X) =>> ConsRep(X) = $TBS;
  `RopeEquiv : Equivalence(RopeNode(X)) = @< Equivalence(RopeNode(X)) :
    Rel% = { RopeNode(X)`r1 * RopeNode(X)`r2 <=>> Prop : ropeFlatten(r1) =% ropeFlatten(r2) };
    refl% = $TBS;
    sym% = $TBS;
    trans% = $TBS;
  >;

  List(X) implementedBy (RopeNode(X), RopeEquiv, $TBS);

  # Fast overrides (each must also respect RopeEquiv, which holds because
  # length, append, and indexing depend only on the flattened sequence!)
  ropeLen fastOverride List(X).len by $TBS;
  ropeConcat fastOverride List(X).append by $TBS;
  ropeIndexFast fastOverride List(X).index by $TBS;
od;

# ============================================================================
# Example workload showing pragmas & adaptive runtime selection
# ============================================================================
# Build by repeated cons (optimal in ConsList), then switch to ArrayList for
# repeated random indexing, or let the runtime choose adaptively.
`buildThenQuery : Nat * List(Nat) =>> Nat = { Nat`n * List(Nat)`queries =>> Nat :
  {% useImpl List.ConsListImpl %}
  `build = { Nat`k =>> List(Nat) :
    k | (
      { : $ = Nat.zero ; [] }
    + { : $ = Nat.succ `j ; List(Nat).cons(k, build j) }
    )
  };
  `data : List(Nat) = build(n);

  # Compiler inserts a single O(n) ConsList -> ArrayList conversion at this boundary
  {% useImpl List.ArrayListImpl %}
  `indexed : List(Nat) = data;

  # Sum indexed lookups in O(1) per query instead of O(n) per query
  List(Nat).fold(Nat, Nat.zero, { Nat`q * Nat`acc =>> Nat :
    (q | ({ : List(Nat).index(indexed, $) } ~ { : Nat.zero })) + acc
  })(queries)
};

# Adaptive policy: compiler emits Dynamic(List(Nat)) and runtime migrates if
# indexing/concatenation profile crosses amortized hysteresis threshold
`adaptivePipeline : List(Nat) * List(Nat) =>> List(Nat) = { List(Nat)`a * List(Nat)`b =>> List(Nat) :
  {% implPolicy adaptive %}
  a + b + a + b
};

%^export ConsRep, ArrayRep, RopeNode, buildThenQuery, adaptivePipeline
