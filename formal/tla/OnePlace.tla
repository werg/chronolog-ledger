------------------------------ MODULE OnePlace ------------------------------
(* The fast way (docs/specs/10-MEMBER-CONSENSUS.md §7). Validators sign a history for each topic and only add to    *)
(* its end. This is one place in one history, which two entries want, p and q. An honest validator votes for one    *)
(* of them, once. Fast votes make it final at once. If that does not come about, each validator looks at the votes  *)
(* of all but MostLiars others and picks one; Accept picks make it final. Messages may be as late as they like.     *)
(* The liars vote and pick one way here and another there.                                                          *)
EXTENDS Naturals, FiniteSets, TLC

CONSTANTS Honest, Liars,
  MostLiars,    \* the liars reckoned with
  Fast,         \* the votes that make a payment final at once
  Blind         \* wrong: whoever picks does not look at the votes

VARIABLES vote, pick
vars == <<vote, pick>>
Two == {"p", "q"}
N == Cardinality(Honest) + Cardinality(Liars)
Accept == (N + MostLiars) \div 2 + 1

Init == vote = [h \in Honest |-> "open"] /\ pick = [h \in Honest |-> "open"]
Vote(h) == vote[h] = "open" /\ \E x \in Two : vote' = [vote EXCEPT ![h] = x] /\ UNCHANGED pick
(* Asked how it voted before it has: it says so, and does not vote any more. *)
Shut(h) == vote[h] = "open" /\ vote' = [vote EXCEPT ![h] = "none"] /\ UNCHANGED pick
Pick(h) ==
  /\ pick[h] = "open"
  /\ \E seen \in SUBSET {g \in Honest : vote[g] # "open"}, lp, lq, ln \in 0..Cardinality(Liars) :
       LET votes(x) == Cardinality({g \in seen : vote[g] = x}) + (IF x = "p" THEN lp ELSE lq)
           \* so many votes that the payment may be final already
           bound == {x \in Two : votes(x) + 2 * MostLiars >= Fast}
       IN /\ lp + lq + ln <= Cardinality(Liars)
          /\ Cardinality(seen) + lp + lq + ln >= N - MostLiars
          /\ \E x \in (IF Blind \/ bound = {} THEN Two ELSE bound) : pick' = [pick EXCEPT ![h] = x]
  /\ UNCHANGED vote
Next == \E h \in Honest : Vote(h) \/ Shut(h) \/ Pick(h)
Spec == Init /\ [][Next]_vars

Alikes == Permutations(Honest)
Final(x) == \/ Cardinality({h \in Honest : vote[h] = x}) + Cardinality(Liars) >= Fast
            \/ Cardinality({h \in Honest : pick[h] = x}) + Cardinality(Liars) >= Accept
OneEntry == ~(Final("p") /\ Final("q"))
=============================================================================
