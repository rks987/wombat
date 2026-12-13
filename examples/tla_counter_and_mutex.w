%/include ../wlib/wombat.wh
# examples/tla_counter_and_mutex.w -- Executable TLA+ Specifications in Wombat4
#
# Demonstrates Wombat4's Topos-embedded TLA+ specifications verified by the
# Mini-TLC finite-state model checker (`python3 src/wombat.py --check-tla`):
#   1. Bounded Counter (`CounterSpec`): safety `□%(n <= 10)` and liveness
#      `◇□%(done = true)` under weak fairness `WF%`.
#   2. Peterson's 2-Process Mutual Exclusion (`MutexSpec`):
#        - Mutual exclusion safety:  `□%(Not%(pc1 = "cs" And% pc2 = "cs"))`
#        - Starvation freedom for P1: `(pc1 = "wait") ↝% (pc1 = "cs")`
#        - Starvation freedom for P2: `(pc2 = "wait") ↝% (pc2 = "cs")`
#   3. Imperative `Assignable(Nat)` counter action with `new`, `+:=`, and
#      Algol 68 implicit dereferencing (`Assignable(Nat) convertsTo Nat`).

%^import wombat.spec.temporal

# ===========================================================================
# 1. Bounded Counter (from docs/techSpec.typ §8.3)
# ===========================================================================

`CounterState = < : `n : Nat; `done : Bool; >;

`CounterVars = { CounterState`s =>> Nat * Bool : (s.n, s.done) };

`CounterInit : StateProp(CounterState) =
  { CounterState`s =>> Prop : (s.n =% 0) And% (s.done =% Bool.false) };

`CounterStep : StepProp(CounterState) =
  { CounterState`s * CounterState`s' =>> Prop :
    ((s.n <% 10) And% (s'.n =% s.n + 1) And% (s'.done =% Bool.false))
    Or%
    ((s.n =% 10) And% (s'.n =% s.n) And% (s'.done =% Bool.true))
  };

`CounterSpec : TempProp(CounterState) =
  CounterInit And% □%[CounterStep]_CounterVars And% WF%(CounterVars, CounterStep);

`CounterSafe% = CounterSpec Implies% □%{ CounterState`s =>> Prop : s.n <=% 10 };
`CounterLive% = CounterSpec Implies% ◇□%{ CounterState`s =>> Prop : s.done =% Bool.true };


# ===========================================================================
# 2. Peterson's 2-Process Mutual Exclusion Algorithm
# ===========================================================================

`MutexState = < :
  `pc1 : String;
  `pc2 : String;
  `flag1 : Bool;
  `flag2 : Bool;
  `turn : Nat;
>;

`MutexVars = { MutexState`s =>> String * String * Bool * Bool * Nat :
  (s.pc1, s.pc2, s.flag1, s.flag2, s.turn)
};

`MutexInit : StateProp(MutexState) =
  { MutexState`s =>> Prop :
    (s.pc1 =% "idle") And% (s.pc2 =% "idle")
    And% (s.flag1 =% Bool.false) And% (s.flag2 =% Bool.false)
    And% (s.turn =% 1)
  };

# Process 1 transitions: idle -> req -> wait -> cs -> idle
`P1Req : StepProp(MutexState) =
  { MutexState`s * MutexState`s' =>> Prop :
    (s.pc1 =% "idle") And% (s'.pc1 =% "req") And% (s'.flag1 =% Bool.true)
    And% (s'.pc2 =% s.pc2) And% (s'.flag2 =% s.flag2) And% (s'.turn =% s.turn)
  };

`P1SetTurn : StepProp(MutexState) =
  { MutexState`s * MutexState`s' =>> Prop :
    (s.pc1 =% "req") And% (s'.pc1 =% "wait") And% (s'.turn =% 2)
    And% (s'.pc2 =% s.pc2) And% (s'.flag1 =% s.flag1) And% (s'.flag2 =% s.flag2)
  };

`P1Enter : StepProp(MutexState) =
  { MutexState`s * MutexState`s' =>> Prop :
    (s.pc1 =% "wait") And% ((s.flag2 =% Bool.false) Or% (s.turn =% 1))
    And% (s'.pc1 =% "cs")
    And% (s'.pc2 =% s.pc2) And% (s'.flag1 =% s.flag1) And% (s'.flag2 =% s.flag2) And% (s'.turn =% s.turn)
  };

`P1Exit : StepProp(MutexState) =
  { MutexState`s * MutexState`s' =>> Prop :
    (s.pc1 =% "cs") And% (s'.pc1 =% "idle") And% (s'.flag1 =% Bool.false)
    And% (s'.pc2 =% s.pc2) And% (s'.flag2 =% s.flag2) And% (s'.turn =% s.turn)
  };

`P1Progress : StepProp(MutexState) =
  { MutexState`s * MutexState`s' =>> Prop :
    P1SetTurn(s, s') Or% P1Enter(s, s') Or% P1Exit(s, s')
  };

# Process 2 transitions: idle -> req -> wait -> cs -> idle
`P2Req : StepProp(MutexState) =
  { MutexState`s * MutexState`s' =>> Prop :
    (s.pc2 =% "idle") And% (s'.pc2 =% "req") And% (s'.flag2 =% Bool.true)
    And% (s'.pc1 =% s.pc1) And% (s'.flag1 =% s.flag1) And% (s'.turn =% s.turn)
  };

`P2SetTurn : StepProp(MutexState) =
  { MutexState`s * MutexState`s' =>> Prop :
    (s.pc2 =% "req") And% (s'.pc2 =% "wait") And% (s'.turn =% 1)
    And% (s'.pc1 =% s.pc1) And% (s'.flag1 =% s.flag1) And% (s'.flag2 =% s.flag2)
  };

`P2Enter : StepProp(MutexState) =
  { MutexState`s * MutexState`s' =>> Prop :
    (s.pc2 =% "wait") And% ((s.flag1 =% Bool.false) Or% (s.turn =% 2))
    And% (s'.pc2 =% "cs")
    And% (s'.pc1 =% s.pc1) And% (s'.flag1 =% s.flag1) And% (s'.flag2 =% s.flag2) And% (s'.turn =% s.turn)
  };

`P2Exit : StepProp(MutexState) =
  { MutexState`s * MutexState`s' =>> Prop :
    (s.pc2 =% "cs") And% (s'.pc2 =% "idle") And% (s'.flag2 =% Bool.false)
    And% (s'.pc1 =% s.pc1) And% (s'.flag1 =% s.flag1) And% (s'.turn =% s.turn)
  };

`P2Progress : StepProp(MutexState) =
  { MutexState`s * MutexState`s' =>> Prop :
    P2SetTurn(s, s') Or% P2Enter(s, s') Or% P2Exit(s, s')
  };

`MutexNext : StepProp(MutexState) =
  { MutexState`s * MutexState`s' =>> Prop :
    P1Req(s, s') Or% P1Progress(s, s') Or% P2Req(s, s') Or% P2Progress(s, s')
  };

`MutexSpec : TempProp(MutexState) =
  MutexInit
  And% □%[MutexNext]_MutexVars
  And% WF%(MutexVars, P1Progress)
  And% WF%(MutexVars, P2Progress);

# Safety: P1 and P2 are NEVER simultaneously in the critical section!
`MutexSafe% =
  MutexSpec Implies% □%{ MutexState`s =>> Prop : Not%((s.pc1 =% "cs") And% (s.pc2 =% "cs")) };

# Liveness (Starvation Freedom): Waiting always leads to entering the critical section!
`P1Waiting : StateProp(MutexState) = { MutexState`s =>> Prop : s.pc1 =% "wait" };
`P1InCS    : StateProp(MutexState) = { MutexState`s =>> Prop : s.pc1 =% "cs" };
`P2Waiting : StateProp(MutexState) = { MutexState`s =>> Prop : s.pc2 =% "wait" };
`P2InCS    : StateProp(MutexState) = { MutexState`s =>> Prop : s.pc2 =% "cs" };

`P1NoStarve% = MutexSpec Implies% (P1Waiting ↝% P1InCS);
`P2NoStarve% = MutexSpec Implies% (P2Waiting ↝% P2InCS);


# ===========================================================================
# 3. Imperative Assignable(Nat) Counter Realization
# ===========================================================================

`runThreeSteps = { Unit ~>> Nat :
  `c = new Nat 0;
  c +:= 1;
  c +:= 1;
  c +:= 1;
  c
};
