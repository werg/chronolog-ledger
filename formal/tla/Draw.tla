-------------------------------- MODULE Draw --------------------------------
(* Who shows the numbers that the next seed comes from (docs/specs/10-MEMBER-CONSENSUS.md section 6; Chronolog,            *)
(* member-draw.ts). Each seed draws who opens the next one, and with the numbers they show comes the next seed (`made`      *)
(* counts seeds made with numbers, not quiet hours). An honest number is known only once it is shown. Where all openers     *)
(* lie, the liars know the next seed as soon as they know this one, and so see ahead, draw after draw, for as long as       *)
(* chance draws liars.                                                                                                       *)
(* One opener stands here for the sixteen (`OPENERS`), all of whom would have to lie. The liars do all together what serves *)
(* them. Whom a seed draws is chance: any person may come up. What must not be is a grip: that liars pick whom a seed       *)
(* draws, or a chain (`stands`) by which they can try out seeds without end. This shows how many liars in a row chance has  *)
(* to draw before they have one.                                                                                             *)
EXTENDS Integers

CONSTANTS Honest, Liars,
  Aged,    \* a chain takes part so many hours after its first one
  ByKey,   \* seeds draw keys, which anybody can make, and not people
  Need,    \* so many liars in a row have to be drawn by chance before they have a grip
  End      \* the last hour looked at

VARIABLES hour,   \* the draw that comes next
  first, knew,    \* of each person's chain: its first hour, and the last seed that its owner knew when it began
  ahead,          \* the last seed the liars know: hour - 1, or later ones
  drawn,          \* whom that seed draws for the hour after it
  row,            \* so many draws up to that seed were opened by liars, one after another
  busy,           \* liars who open an hour that they have seen already: with a new chain they would give that up
  grip    \* how many liars in a row had been drawn when they first had one, or 0
vars == <<hour, first, knew, ahead, drawn, row, busy, grip>>

People == Honest \cup Liars
Able(p, h) == first[p] + Aged <= h
Init ==
  /\ hour = 1 /\ ahead = 0 /\ row = 0 /\ busy = {} /\ grip = 0
  /\ first = [p \in People |-> -Aged] /\ knew = [p \in People |-> -Aged]
  /\ drawn \in People

\* A liar begins a new chain, with another device say. Where keys are drawn it picks one that the last seed it knows puts first
Begin(l) ==
  /\ l \notin busy /\ first[l] < hour
  /\ first' = [first EXCEPT ![l] = hour] /\ knew' = [knew EXCEPT ![l] = ahead]
  /\ IF ByKey /\ hour + Aged <= ahead + 1 THEN drawn' = l /\ grip' = (IF grip = 0 THEN row ELSE grip) ELSE UNCHANGED <<drawn, grip>>
  /\ UNCHANGED <<hour, ahead, row, busy>>

\* The liars know the number for the next hour already, and with it the next seed. If they knew this seed when the chain began they had any number to choose from
SeeAhead ==
  /\ drawn \in Liars /\ Able(drawn, ahead + 1) /\ ahead < End
  /\ ahead' = ahead + 1 /\ row' = row + 1 /\ busy' = busy \cup {drawn}
  /\ grip' = (IF grip = 0 /\ knew[drawn] >= ahead THEN row' ELSE grip)
  /\ drawn' \in People
  /\ UNCHANGED <<hour, first, knew>>

\* Whoever is drawn and has no chain that is old enough is passed over
PassOver == ~Able(drawn, ahead + 1) /\ drawn' \in {p \in People : Able(p, ahead + 1)} /\ UNCHANGED <<hour, first, knew, ahead, row, busy, grip>>

\* An hour goes by: what the liars saw before, or an honest number that nobody knew
Hour ==
  /\ hour < End /\ hour' = hour + 1
  /\ \/ ahead >= hour /\ UNCHANGED <<ahead, drawn, row>> /\ busy' = (IF ahead = hour THEN {} ELSE busy)
     \/ ahead = hour - 1 /\ drawn \in Honest /\ ahead' = hour /\ row' = 0 /\ busy' = {} /\ drawn' \in People
  /\ UNCHANGED <<first, knew, grip>>
Next == SeeAhead \/ PassOver \/ Hour \/ \E l \in Liars : Begin(l)
Spec == Init /\ [][Next]_vars

OnlyByChance == grip = 0 \/ grip >= Need
=============================================================================
