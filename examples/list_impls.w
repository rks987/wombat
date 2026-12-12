%/include ../wlib/wombat.wh
# examples/list_impls.w -- Three implementations of List(X):
#   1. ConsList(X)  -- O(1) cons/head/tail, O(n) len/index/append
#   2. ArrayList(X) -- O(1) len/index, O(n) cons/append
#   3. RopeList(X)  -- O(1) len, O(log n) append/splitAt/index/cons (quotient model)

%^package wombat.examples.list_impls
%^import wombat.spec.nat
%^import wombat.spec.list

# Implementation 1: Linked ConsList(X)
`ConsRep (``X:Type) = DisjointUnion(.nil -> Unit, .cons -> X * ConsRep(X));

foreach X:Type do
  `consNil : ConsRep(X) = ConsRep(X).nil(unit);
  `consOp : (X * ConsRep(X)) <=>> ConsRep(X) = { (X`h * ConsRep(X)`t) <=>> ConsRep(X)`out :
    out = ConsRep(X).cons(h, t);
    (h, t) = out | { : $ = ConsRep(X).cons(`a, `b) ; (a, b) };
  };

  `ConsListImpl : ListSpec(X) = @< ListSpec(X) :
    List = ConsRep(X);
    nil = consNil;
    cons = consOp;
    consNotNil = $TBS;
    induct = $TBS;
  >;

  List(X) implementedBy ConsListImpl;
od;

# Implementation 2: Contiguous ArrayList(X)
`ArrayRep (``X:Type) = < :
  `size : Nat;
  `at : Fin(size) =>> X;
>;

foreach X:Type do
  `arrNil : ArrayRep(X) = @< ArrayRep(X) :
    size = Nat.zero;
    at = { Fin(Nat.zero)`i =>> X : i : Empty };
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

  `ArrayListImpl : ListSpec(X) = @< ListSpec(X) :
    List = ArrayRep(X);
    nil = arrNil;
    cons = arrCons;
    consNotNil = $TBS;
    induct = $TBS;
  >;

  List(X) implementedBy ArrayListImpl;

  `arrLenFast : ArrayRep(X) 🕱=>> Nat = { ArrayRep(X)`a 🕱=>> Nat : a.size };
  arrLenFast fastOverride List(X).len by $TBS;

  `arrIndexFast : ArrayRep(X) * Nat 🕱=> X = { ArrayRep(X)`a * Nat`i 🕱=> X :
    i < a.size;
    a.at(i)
  };
  arrIndexFast fastOverride List(X).index by $TBS;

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

# Implementation 3: Weight-balanced RopeList(X) (quotient model)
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

  `ropeFlatten : RopeNode(X) =>> ConsRep(X) = $TBS;
  `RopeEquiv : Equivalence(RopeNode(X)) = @< Equivalence(RopeNode(X)) :
    Rel% = { RopeNode(X)`r1 * RopeNode(X)`r2 =>> Prop : ropeFlatten(r1) =% ropeFlatten(r2) };
    refl% = $TBS;
    sym% = $TBS;
    trans% = $TBS;
  >;

  List(X) implementedBy (RopeNode(X), RopeEquiv, $TBS);

  ropeLen fastOverride List(X).len by $TBS;
  ropeConcat fastOverride List(X).append by $TBS;
  ropeIndexFast fastOverride List(X).index by $TBS;
od;

# Pragma-guided & adaptive usage
`buildThenQuery : Nat * List(Nat) =>> Nat = { Nat`n * List(Nat)`queries =>> Nat :
  {% useImpl List.ConsListImpl %}
  `build = { Nat`k =>> List(Nat) :
    k | (
      { : $ = Nat.zero ; [] }
    + { : $ = Nat.succ `j ; List(Nat).cons(k, build j) }
    )
  };
  `data : List(Nat) = build(n);

  {% useImpl List.ArrayListImpl %}
  `indexed : List(Nat) = data;

  List(Nat).fold(Nat, Nat.zero, { Nat`q * Nat`acc =>> Nat :
    (q | ({ : List(Nat).index(indexed, $) } ~ { : Nat.zero })) + acc
  })(queries)
};

`adaptivePipeline : List(Nat) * List(Nat) =>> List(Nat) = { List(Nat)`a * List(Nat)`b =>> List(Nat) :
  {% implPolicy adaptive %}
  a + b + a + b
};

%^export ConsRep, ArrayRep, RopeNode, buildThenQuery, adaptivePipeline
