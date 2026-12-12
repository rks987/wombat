%/include ../../wlib/wombat.wh

# Minimal test 3: pure structures (< : ... >, < Parent : ... >), @, foreach, prefix |
`Pair = < :
  `first : String;
  `second : Nat;
>;
`NamedZero = < Pair :
  first = "zero";
  second = 0;
>;
`val = @NamedZero;
| (val.first == "zero");
foreach x : Nat, y : String do x =% x od
