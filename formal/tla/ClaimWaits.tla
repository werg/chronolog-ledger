---- MODULE ClaimWaits ----
\* A claim on another log's money waits in the log that pays (docs/specs/06-COMPOSITION-AND-MINIMAL-CORE.md).
\*
\* The claim shows an entry in a batch of the other log, under one of its terms. That log's orderer can be
\* replaced once, by a step to term 1, and either orderer's key can be stolen. A thief shows a branch that its
\* own log's people don't have. The paying log counts by its own dates, and takes two objections: the step, and
\* two different batches of one term. Somebody who follows both logs brings them within Watch.
\* The entry can be in the other log's chain under term 0 and missing under term 1: it was given up.
EXTENDS Integers

CONSTANTS MaxNow, Wait, Watch,
  Fault  \* "none", or the rule that is left out

VARIABLES
  now,
  in0, in1,  \* whether the entry is in the other log's own chain, under each term
  stolen,    \* the terms whose ordering key is stolen
  stepAt,    \* when the other log changed its orderer (-1: not yet)
  told,      \* the last term the paying log was shown
  state,     \* "none", "waits", "held" or "paid"
  term,      \* the term the claim shows its entry under
  since,     \* from when it waits
  shownAt,   \* when it was shown under that term
  waits,     \* how often its wait began
  wrong      \* it was paid, and somebody had the time to object

vars == <<now, in0, in1, stolen, stepAt, told, state, term, since, shownAt, waits, wrong>>

Init ==
  /\ now = 0 /\ in0 \in BOOLEAN /\ in1 \in BOOLEAN /\ stolen \in SUBSET {0, 1}
  /\ stepAt = -1 /\ told = 0 /\ state = "none" /\ term = 0 /\ since = 0 /\ shownAt = 0 /\ waits = 0 /\ wrong = FALSE

In(t) == IF t = 0 THEN in0 ELSE in1
Real == IF stepAt >= 0 THEN 1 ELSE 0
Later(a, b) == IF a > b THEN a ELSE b

\* What somebody who follows both logs has to object to, and since when
FalseBranch == ~In(term)
OldTerm == told < Real /\ ~in1
Tick ==
  /\ now < MaxNow
  /\ (state = "waits" /\ FalseBranch /\ Fault # "onebatch") => now < shownAt + Watch
  /\ (state = "waits" /\ OldTerm /\ Fault # "nostep") => now < Later(shownAt, stepAt) + Watch
  /\ now' = now + 1
  /\ UNCHANGED <<in0, in1, stolen, stepAt, told, state, term, since, shownAt, waits, wrong>>

Step ==
  /\ stepAt = -1 /\ stepAt' = now
  /\ UNCHANGED <<now, in0, in1, stolen, told, state, term, since, shownAt, waits, wrong>>

\* Under a term the paying log has not gone past. Showing it under a later term brings the step along
Show(t) ==
  /\ t <= Real /\ t >= told
  /\ In(t) \/ t \in stolen
  /\ state = "none" \/ (state \in {"waits", "held"} /\ (t > term \/ (Fault = "within" /\ t = term)))
  /\ told' = t /\ term' = t /\ shownAt' = now /\ state' = "waits"
  /\ since' = IF Fault = "goeson" /\ waits > 0 THEN since ELSE now
  /\ waits' = waits + 1
  /\ UNCHANGED <<now, in0, in1, stolen, stepAt, wrong>>

ObjectStep ==
  /\ told < Real /\ told' = Real
  /\ state' = IF state = "waits" THEN "held" ELSE state
  /\ UNCHANGED <<now, in0, in1, stolen, stepAt, term, since, shownAt, waits, wrong>>

\* A thief can also make a second batch to hold up a true claim
ObjectTwo ==
  /\ state = "waits" /\ (~In(term) \/ term \in stolen)
  /\ state' = "held"
  /\ UNCHANGED <<now, in0, in1, stolen, stepAt, told, term, since, shownAt, waits, wrong>>

Pay ==
  /\ state = "waits" /\ now - since >= Wait
  /\ state' = "paid"
  /\ wrong' = (~In(term) \/ (term < Real /\ ~in1 /\ now - stepAt > Watch))
  /\ UNCHANGED <<now, in0, in1, stolen, stepAt, told, term, since, shownAt, waits>>

Next == Tick \/ Step \/ (\E t \in {0, 1} : Show(t)) \/ ObjectStep \/ ObjectTwo \/ Pay

\* Nothing is paid that somebody had the time to object to
OnlyTrue == ~wrong
\* The wait begins once for each term and never within one, so nobody puts a payout off with objections alone
OncePerTerm == waits <= told + 1
\* A true claim whose terms' keys are safe is held up by nothing but a step
OnlyAStepHolds == (state = "held" /\ in0 /\ in1 /\ stolen = {}) => told > term
====
