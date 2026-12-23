---- MODULE ClaimWaits ----
\* A claim on another log's money waits in the log that pays (docs/specs/06-COMPOSITION-AND-MINIMAL-CORE.md).
\*
\* The claim shows an entry in a batch of the other log, under one of its steps. That log's orderer can be
\* replaced once, by step 1, and either orderer's key can be stolen. A thief shows a branch that its
\* own log's people don't have. The paying log counts by its own dates, and takes two objections: the step, and
\* two different batches of one height under the same step. Somebody who follows both logs brings them within Watch.
\* The entry can be in the other log's chain under step 0 and missing under step 1: it was given up.
EXTENDS Integers

CONSTANTS MaxNow, Wait, Watch,
  Fault  \* "none", or the rule that is left out

VARIABLES
  now,
  in0, in1,  \* whether the entry is in the other log's own chain, under each step
  stolen,    \* the steps whose orderer's key is stolen
  stepAt,    \* when the other log changed its orderer (-1: not yet)
  told,      \* the last step the paying log was shown
  state,     \* "none", "waits", "held" or "paid"
  under,     \* the step the claim shows its entry under
  since,     \* from when it waits
  shownAt,   \* when it was shown under that step
  waits,     \* how often its wait began
  wrong      \* it was paid, and somebody had the time to object

vars == <<now, in0, in1, stolen, stepAt, told, state, under, since, shownAt, waits, wrong>>

Init ==
  /\ now = 0 /\ in0 \in BOOLEAN /\ in1 \in BOOLEAN /\ stolen \in SUBSET {0, 1}
  /\ stepAt = -1 /\ told = 0 /\ state = "none" /\ under = 0 /\ since = 0 /\ shownAt = 0 /\ waits = 0 /\ wrong = FALSE

In(t) == IF t = 0 THEN in0 ELSE in1
Real == IF stepAt >= 0 THEN 1 ELSE 0
Later(a, b) == IF a > b THEN a ELSE b

\* What somebody who follows both logs has to object to, and since when
FalseBranch == ~In(under)
OldStep == told < Real /\ ~in1
Tick ==
  /\ now < MaxNow
  /\ (state = "waits" /\ FalseBranch /\ Fault # "onebatch") => now < shownAt + Watch
  /\ (state = "waits" /\ OldStep /\ Fault # "nostep") => now < Later(shownAt, stepAt) + Watch
  /\ now' = now + 1
  /\ UNCHANGED <<in0, in1, stolen, stepAt, told, state, under, since, shownAt, waits, wrong>>

Step ==
  /\ stepAt = -1 /\ stepAt' = now
  /\ UNCHANGED <<now, in0, in1, stolen, told, state, under, since, shownAt, waits, wrong>>

\* Under a step the paying log has not gone past. Showing it under a later step brings the step along
Show(t) ==
  /\ t <= Real /\ t >= told
  /\ In(t) \/ t \in stolen
  /\ state = "none" \/ (state \in {"waits", "held"} /\ (t > under \/ (Fault = "within" /\ t = under)))
  /\ told' = t /\ under' = t /\ shownAt' = now /\ state' = "waits"
  /\ since' = IF Fault = "goeson" /\ waits > 0 THEN since ELSE now
  /\ waits' = waits + 1
  /\ UNCHANGED <<now, in0, in1, stolen, stepAt, wrong>>

ObjectStep ==
  /\ told < Real /\ told' = Real
  /\ state' = IF state = "waits" THEN "held" ELSE state
  /\ UNCHANGED <<now, in0, in1, stolen, stepAt, under, since, shownAt, waits, wrong>>

\* A thief can also make a second batch to hold up a true claim
ObjectTwo ==
  /\ state = "waits" /\ (~In(under) \/ under \in stolen)
  /\ state' = "held"
  /\ UNCHANGED <<now, in0, in1, stolen, stepAt, told, under, since, shownAt, waits, wrong>>

Pay ==
  /\ state = "waits" /\ now - since >= Wait
  /\ state' = "paid"
  /\ wrong' = (~In(under) \/ (under < Real /\ ~in1 /\ now - stepAt > Watch))
  /\ UNCHANGED <<now, in0, in1, stolen, stepAt, told, under, since, shownAt, waits>>

Next == Tick \/ Step \/ (\E t \in {0, 1} : Show(t)) \/ ObjectStep \/ ObjectTwo \/ Pay

\* Nothing is paid that somebody had the time to object to
OnlyTrue == ~wrong
\* The wait begins once for each step and never within one, so nobody puts a payout off with objections alone
OncePerStep == waits <= told + 1
\* A true claim whose steps' keys are safe is held up by nothing but a step
OnlyAStepHolds == (state = "held" /\ in0 /\ in1 /\ stolen = {}) => told > under
====
