----------------------------- MODULE FastAndCut -----------------------------
(* The fast way and the cut say the same (docs/specs/10-MEMBER-CONSENSUS.md §7). Two entries want the same place in *)
(* a topic's history: q is dated earlier, p later. Seats validate at q's date. If After is not empty, p is dated    *)
(* after a change of the validators, and After validates there.                                                     *)
(* An honest validator votes for the first of the two it sees, and that is also its listing for the cut. Fast votes *)
(* make an entry final at once, Accept listings let it in at the cut. Then the votes are handed on, so that all     *)
(* honest validators see the same ones, and the place is chosen from them.                                          *)
EXTENDS Naturals, FiniteSets, TLC

CONSTANTS Seats, After,    \* the honest validators of each stretch
  L,                       \* the liars in each, as many as are reckoned with
  ListsBoth,               \* wrong: who voted for p lists q as well when it comes
  Later,                   \* wrong: of two that may be final, the later one is chosen
  Early                    \* wrong: After votes before the cut has closed the time of Seats

VARIABLES vote, said       \* said: how many liars are on record for each when the votes are handed on
vars == <<vote, said>>
N == Cardinality(Seats) + L
M == Cardinality(After) + L
Fast(n) == (n + 3 * L) \div 2 + 1
Accept(n) == (n + L) \div 2 + 1
Votes(S, x) == Cardinality({h \in S : vote[h] = x})

Init == vote = [h \in Seats \cup After |-> "open"] /\ said \in {c \in [{"p", "q"} -> 0..L] : c["p"] + c["q"] <= L}

OneSet == After = {}
Closed == \A h \in Seats : vote[h] # "open"
MayBeFinal(x) == Votes(Seats, x) + said[x] + 2 * L >= Fast(N)
Seen(x) == Votes(Seats, x) + said[x] > 0
Chosen ==
  LET bound == {x \in {"p", "q"} : MayBeFinal(x)}
      from == IF bound # {} THEN bound ELSE {x \in {"p", "q"} : Seen(x)}
  IN IF from = {} THEN "none" ELSE IF Later THEN (IF "p" \in from THEN "p" ELSE "q") ELSE (IF "q" \in from THEN "q" ELSE "p")

VoteSeat(h) == h \in Seats /\ vote[h] = "open" /\ \E x \in (IF OneSet THEN {"p", "q", "none"} ELSE {"q", "none"}) : vote' = [vote EXCEPT ![h] = x]
VoteAfter(h) == h \in After /\ vote[h] = "open" /\ (Early \/ (Closed /\ Chosen # "q")) /\ \E x \in {"p", "none"} : vote' = [vote EXCEPT ![h] = x]
Next == \E h \in Seats \cup After : (VoteSeat(h) \/ VoteAfter(h)) /\ UNCHANGED said
Spec == Init /\ [][Next]_vars
Alikes == Permutations(Seats) \cup Permutations(After)

(* What somebody may have been shown, with all liars on that side. *)
FinalFast(x) == IF OneSet \/ x = "q" THEN Votes(Seats, x) + L >= Fast(N) ELSE Votes(After, x) + L >= Fast(M)
InAtCut == Votes(Seats, "q") + (IF ListsBoth THEN Votes(Seats, "p") ELSE 0) + L >= Accept(N)
(* If p is final, q is neither final nor let in before it. *)
OneFirst == FinalFast("p") => ~FinalFast("q") /\ ~InAtCut
(* The choice keeps to what somebody may already rely on. *)
KeepsTo == Closed => /\ (FinalFast("q") \/ InAtCut) => Chosen = "q"
                     /\ (OneSet /\ FinalFast("p")) => Chosen = "p"
=============================================================================
