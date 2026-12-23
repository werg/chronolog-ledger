------------------------------ MODULE OnePlace ------------------------------
(* The fast way (docs/specs/10-MEMBER-CONSENSUS.md §7). Validators sign a history for each topic and only add to    *)
(* its end. This is one place in one history, which two entries want, p and q. In round 1 an honest validator votes *)
(* for the first it sees, or says that it did not vote. In each later round it looks at the votes of all but        *)
(* MostLiars from the round before and votes again. Fast votes of one round make an entry final. Messages may be as *)
(* late as they like, unless Timely: then the votes are handed on by the steps of §4 before round 2, so all honest  *)
(* validators see the same ones. The liars vote one way here and another there.                                     *)
EXTENDS Naturals, FiniteSets, TLC

CONSTANTS Honest, Liars, Rounds,
  MostLiars,    \* the liars reckoned with
  Fast,         \* the votes of one round that make an entry final
  Timely,       \* before round 2 everybody has the same votes
  Blind         \* wrong: a later vote does not look at the earlier ones

VARIABLES vote, same      \* same: what the liars said to everybody alike, where Timely
vars == <<vote, same>>
Two == {"p", "q"}
L == Cardinality(Liars)
N == Cardinality(Honest) + L
Said == {c \in [Two -> 0..L] : c["p"] + c["q"] <= L}

Init == vote = [r \in 1..Rounds |-> [h \in Honest |-> "open"]] /\ same \in (IF Timely THEN Said ELSE {[x \in Two |-> 0]})
First(h) == vote[1][h] = "open" /\ \E x \in Two \cup {"none"} : vote' = [vote EXCEPT ![1][h] = x] /\ UNCHANGED same
Later(r, h) ==
  /\ vote[r][h] = "open" /\ vote[r - 1][h] # "open"
  /\ \E seen \in SUBSET {g \in Honest : vote[r - 1][g] # "open"}, said \in Said, silent \in 0..L :
       LET all == Timely /\ r = 2
           votes(x) == Cardinality({g \in seen : vote[r - 1][g] = x}) + said[x]
           \* so many votes that the entry may be final already
           bound == {x \in Two : votes(x) + 2 * MostLiars >= Fast}
       IN /\ said["p"] + said["q"] + silent <= L
          /\ Cardinality(seen) + L - silent >= N - MostLiars
          /\ all => seen = Honest /\ said = same /\ silent = 0
          /\ \E x \in (IF Blind THEN Two ELSE IF bound # {} THEN bound ELSE IF all THEN {"p"} ELSE Two) :
               /\ all /\ ~Blind => x = (IF "p" \in bound \/ bound = {} THEN "p" ELSE "q")
               /\ vote' = [vote EXCEPT ![r][h] = x]
  /\ UNCHANGED same
Next == \E h \in Honest : First(h) \/ \E r \in 2..Rounds : Later(r, h)
Spec == Init /\ [][Next]_vars

Alikes == Permutations(Honest)
Has(r, x) == Cardinality({h \in Honest : vote[r][h] = x})
Final(x) == \E r \in 1..Rounds : Has(r, x) + L >= Fast
(* Two people never see two entries final for one place. *)
OneEntry == ~(Final("p") /\ Final("q"))
(* Once everybody has seen the same votes, the honest ones alone finish it. *)
Ends == (Rounds >= 2 /\ \A h \in Honest : vote[2][h] # "open") => \E x \in Two : Has(2, x) >= Fast
=============================================================================
