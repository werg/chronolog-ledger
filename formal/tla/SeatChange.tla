------------------------------- MODULE SeatChange -------------------------------
(* Who decides next, where nobody stands above those who do: the accounts of several parties, or the
   members of a ledger (docs/specs/10-MEMBER-CONSENSUS.md section 2). Who orders the log is changed by
   other keys than their own and needs none of this (09-LEAST-WORK.md section 4). One
   seat a person, each of weight 1. A change of seats is an entry only with enough signatures of seats.
   Some seats never sign: a mistyped key, a lost phone. Liars and their friends sign anything. An
   honest seat may sign any change that keeps those under a third. It cannot tell which seats sleep. *)
EXTENDS Integers, FiniteSets

CONSTANTS First, New,     \* the seats of the first committee, and of people who may join
  Asleep, Liars,          \* seats that never sign; dishonest ones, with their friends
  PresentSign,            \* a change needs a quorum of the present committee
  NextSign,               \* and a quorum of the next one
  NewSign                 \* and every seat that is new

VARIABLE seats

Seats == First \cup New
Awake == Seats \ Asleep
Quorum(q, c) == 3 * Cardinality(q \cap c) > 2 * Cardinality(c)
Safe(c) == 3 * Cardinality(c \cap Liars) < Cardinality(c)
ASSUME Safe(First) /\ Quorum(Awake, First)

Init == seats = First
Change ==
  \E next \in (SUBSET Seats) \ {{}, seats}, agree \in SUBSET (Awake \ Liars) :
    LET signed == agree \cup (Liars \cap Awake) IN
    /\ agree # {} => Safe(next)
    /\ PresentSign => Quorum(signed, seats)
    /\ NextSign => Quorum(signed, next)
    /\ NewSign => (next \ seats) \subseteq signed
    /\ seats' = next
Spec == Init /\ [][Change]_seats

\* The committee can always go on: its waking seats are a quorum
CanGoOn == Quorum(Awake, seats)
\* Liars and their friends never reach a third
NoTakeover == Safe(seats)
\* No sleeping seat is ever added
NoneDeadAdded == (seats \cap Asleep) \subseteq First
=============================================================================
