%/include ../wlib/wombat.wh
# examples/approx_numbers.w -- Honest Approximate Numbers in Wombat4
#
# Demonstrates all three approximate-number tiers:
#   1. Float64 & FiniteFloat64:
#        - Repeating `+'` (Shewchuk single-rounding exact sum) vs explicit `(a +' b) +' c`
#        - Exact dyadic embedding `FiniteFloat64 isa Rational` (`toExactRational`)
#   2. Validated Outward-Rounded `Interval`:
#        - `third = interval(1 / 3, 1 / 3)` provably encloses 1/3,
#        - `third +' third +' third` provably encloses 1 (`Interval.contains(..., 1) == true`)!
#   3. Probabilistic Approximate Numbers (`Dist` & correlated `RV`, Markov Categories):
#        - `coin = Dist.uniform([0, 1])` (mean 1/2, variance 1/4)
#        - Correlated `X - X` via `Dist.pushforward` collapses to Dirac(0) (variance 0!)
#        - Correlated `X + X` via `Dist.pushforward` has variance 1 (= 4 × 1/4)
#        - Independent `Dist.convolveAdd(coin, coin)` has variance 1/2 (= 2 × 1/4)

%^import wombat.spec.approx

# --- 1. Repeating Float64 `+'`/`-'` & `×'`/`/'` choice chains vs explicit nesting ---
`big : Float64 = 10000000000000000.0;
`one : Float64 = 1.0;
`flatSum     = big +' one +' one;         # 10000000000000002.0 (exact single final rounding!)
`permSum     = one +' big +' one;         # 10000000000000002.0 (permutation-invariant!)
`nestedSum   = (big +' one) +' one;       # 10000000000000000.0 (explicit inner rounding)
`mixedAddSub = big +' one -' big +' one;  # 2.0 (mixed +'/-' single Shewchuk rounding!)
`mixedMulDiv = (10.0 : Float64) /' (3.0 : Float64) ×' (3.0 : Float64);  # 10.0 (exact rational cancel!)
`halfExact   = toExactRational(roundToFloat64(1 / 2));  # exact Rational 1/2

# --- 2. Outward-rounded validated Interval arithmetic ---
`third = interval(1 / 3, 1 / 3);
`sumThreeThirds = third +' third +' third;
`enclosesOne = Interval.contains(sumThreeThirds, 1);   # Bool.true!

# --- 3. Probability Distributions (`Dist`) vs Correlated Random Variables (`RV`) ---
`coin = Dist.uniform([0, 1]);
`coinMean = Dist.expectation(coin);                    # 1/2
`coinVar  = Dist.variance(coin);                       # 1/4

`corrZero    = Dist.pushforward(coin, { Real`x =>> Real : x - x });
`corrZeroVar = Dist.variance(corrZero);                # 0 (exact cancellation!)

`corrDouble    = Dist.pushforward(coin, { Real`x =>> Real : x + x });
`corrDoubleVar = Dist.variance(corrDouble);            # 1 (= 4 * Var(coin))

`indepSum    = Dist.convolveAdd(coin, coin);
`indepSumVar = Dist.variance(indepSum);                # 1/2 (= 2 * Var(coin))

enclosesOne
