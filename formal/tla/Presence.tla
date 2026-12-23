------------------------------ MODULE Presence ------------------------------
(* Who counts as present (docs/specs/10-MEMBER-CONSENSUS.md). Presence is for one period and has to be renewed; the set for   *)
(* the next period is settled by those of this one, before it begins. At most MostLiars lie, and they are always awake.      *)
(* A quorum is more than half of (present + MostLiars). An honest member settles one next set for each history it has.       *)
(* The network may fall apart in any way, so honest members see any part of the others.                                      *)
EXTENDS Naturals, FiniteSets, Sequences

CONSTANTS Honest, Liars, MostLiars, Periods,
  ByTheNext,   \* wrong: the quorum is counted over the set that is to come
  Plain        \* wrong: more than half of those present, without reckoning with liars

VARIABLES settled, signed      \* the histories that have a quorum; who signed which
vars == <<settled, signed>>
All == Honest \cup Liars
Quorum(s) == (IF Plain THEN Cardinality(s) \div 2 ELSE (Cardinality(s) + MostLiars) \div 2) + 1

Init == settled = {<<All>>} /\ signed = [h \in Honest |-> {}]
Last(v) == v[Len(v)]
Sign(h, v, next) ==
  /\ v \in settled /\ Len(v) <= Periods /\ h \in Last(v)
  /\ \A w \in signed[h] : SubSeq(w, 1, Len(w) - 1) # v
  /\ signed' = [signed EXCEPT ![h] = @ \cup {Append(v, next)}] /\ UNCHANGED settled
Settle(v, next) ==
  LET w == Append(v, next)
      voters == {h \in Honest \cap Last(v) : w \in signed[h]} \cup (Liars \cap Last(v))
  IN /\ v \in settled /\ w \notin settled
     /\ Cardinality(IF ByTheNext THEN voters \cap next ELSE voters) >= Quorum(IF ByTheNext THEN next ELSE Last(v))
     /\ settled' = settled \cup {w} /\ UNCHANGED signed
Sets == {s \in SUBSET All : Liars \subseteq s}
Next == \E v \in settled, next \in Sets : (\E h \in Honest : Sign(h, v, next)) \/ (\E g \in Honest : g \in Last(v) /\ Settle(v, next))
Spec == Init /\ [][Next]_vars

OneHistory == \A v, w \in settled : Len(v) = Len(w) => v = w
=============================================================================
