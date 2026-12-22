#% @title Wombat4 Core Literate Programming Demo
#% @author Wombat4 Self-Hosted Toolchain
#% @hide
%/include ../wlib/wombat.wh
%/include ../wlib/std/list.wh
#% @show

#% \section{Live-Verified Arithmetic and Parallel Reduction}
#% Wombat4's native \texttt{literate} compiler executes every code block,
#% evaluates \texttt{@eval} display equations, and aborts PDF generation if any
#% \texttt{@verify} predicate is false.

`sq = { Nat`n =>> Nat : n × n };
`squares = parRangeMap(sq, 10);
`sumSq = parFold({ Nat`a * Nat`b =>> Nat : a + b }, 0, squares);
`natDiff : Nat = subNat(10, 4);
`checkSum = sumSq == 285;
`checkDiff = natDiff == 6;

#% @eval \sum_{k=0}^{9} k^2 = sumSq
#% @eval 10 -_{\mathbb{N}} 4 = natDiff
#% @verify \sum_{k=0}^{9} k^2 = 285 : checkSum
#% @verify 10 -_{\mathbb{N}} 4 = 6 : checkDiff

#% The sum of the first ten squares is @{sumSq}, and partial natural subtraction
#% gives @{natDiff}.
unit
