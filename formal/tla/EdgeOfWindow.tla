---------------------------- MODULE EdgeOfWindow ----------------------------
(* One entry that comes at the edge of its window (docs/specs/10-MEMBER-CONSENSUS.md). Nobody votes on closing:    *)
(* each validator signs its chain, and whoever passed the window without the entry on its list has refused it.     *)
(* With Extra steps of more time, an entry counts as seen in time in step r if r validators have listed it. A      *)
(* listing hands on those it rests on. A step is as long as word between honest validators may take (Timely).      *)
(* The liars list what they like, show it to whom they like, and vote one way here and another there.              *)
EXTENDS Naturals, FiniteSets, TLC

CONSTANTS Honest, Liars,
  Extra,      \* steps of more time after the window; the design has one more than the liars it reckons with
  Reckoned,   \* the liars the two quorums reckon with
  Timely      \* word between honest validators arrives within a step

VARIABLES step, listed, known, first   \* `first`: who had it in time at the start
vars == <<step, listed, known, first>>

N == Cardinality(Honest) + Cardinality(Liars)
Accept == (N + Reckoned) \div 2 + 1
Refuse == N - Accept + 1 + Reckoned

Init == /\ step = 0 /\ listed \in SUBSET Honest /\ known = [h \in Honest |-> IF h \in listed THEN {h} ELSE {}]
        /\ first = listed

(* What must have arrived: the word of every honest validator that listed it before. *)
Due(h) == IF Timely THEN UNION {known[g] : g \in listed} ELSE {}
Step ==
  /\ step < Extra /\ step' = step + 1 /\ UNCHANGED first
  /\ \E shown \in [Honest -> SUBSET Liars], late \in IF Timely THEN {[h \in Honest |-> {}]} ELSE [Honest -> SUBSET listed] :
       LET has(h) == known[h] \cup Due(h) \cup shown[h] \cup UNION {known[g] : g \in late[h]}
              new == {h \in Honest \ listed : Cardinality(has(h)) >= step'}
           IN /\ listed' = listed \cup new
              /\ known' = [h \in Honest |-> has(h) \cup (IF h \in new THEN {h} ELSE {})]
Next == Step
Spec == Init /\ [][Next]_vars

(* The members of each kind are alike, so TLC need not tell them apart. *)
Alikes == Permutations(Honest) \cup Permutations(Liars)
Yes == Cardinality(listed)
No == Cardinality(Honest \ listed)
Done == step = Extra
(* Two people never get different results, whatever the network does. *)
OneResult == Done => ~(Yes + Cardinality(Liars) >= Accept /\ No + Cardinality(Liars) >= Refuse)
(* The honest ones alone decide it, whatever the liars do or leave undone. *)
Decided == Done => (Yes >= Accept \/ No >= Refuse)
(* What one honest validator had in time gets in: the rest cannot keep it out. *)
OneIsEnough == Done /\ first # {} => Yes >= Accept
Alike == Done => listed \in {{}, Honest}
=============================================================================
