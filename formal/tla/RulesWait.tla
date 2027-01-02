------------------------------- MODULE RulesWait -------------------------------
(* A change of a ledger's rules waits (docs/specs/12-CHANGING-THE-PROGRAM.md §4), as Chronolog carries it out (its docs/AUTHORITY_MODEL.md §2.9): what the voters
   decided stands in the log, anybody carries it out once its notice is over, and until then it falls once too few of them still agree. Several may wait at once. If what a change is
   about is different by the time it is due, it is judged anew by the rules in force then, and waits again.

   The notice is a rule like the others. With `SelfCover = FALSE` (RulesWait-short.cfg) a shorter one covers itself, and nobody can rely on any. *)
EXTENDS Integers

CONSTANTS
  MaxTime,   \* the last moment there is
  Longest,   \* the longest notice, in force at first
  Ids,       \* changes
  SelfCover

VARIABLES
  now,
  notice,    \* the one in force
  waiting,   \* for each change: when it was decided, when it is due, and the notice after it. `None`: it isn't decided
  since,     \* when the rules in force began to hold
  held       \* whether each change came as it was promised

vars == <<now, notice, waiting, since, held>>
None == [at |-> -1, due |-> -1, next |-> -1]

ASSUME MaxTime \in Nat /\ Longest \in Nat /\ SelfCover \in BOOLEAN

Init == now = 0 /\ notice = Longest /\ waiting = [i \in Ids |-> None] /\ since = 0 /\ held = TRUE

Waits(next) == IF SelfCover \/ next > notice THEN notice ELSE next
Decided(next) == [at |-> now, due |-> now + Waits(next), next |-> next]

Decide(i) ==
  /\ waiting[i] = None
  /\ \E next \in 0..Longest : waiting' = [waiting EXCEPT ![i] = Decided(next)]
  /\ UNCHANGED <<now, notice, since, held>>

Withdraw(i) ==
  /\ waiting[i] # None
  /\ waiting' = [waiting EXCEPT ![i] = None]
  /\ UNCHANGED <<now, notice, since, held>>

\* Whoever looked at any moment since these rules hold, no longer ago than their notice, saw this change wait
Seen(w) == w.at <= IF now - notice > since THEN now - notice ELSE since

CarryOut(i) ==
  /\ waiting[i] # None
  /\ now >= waiting[i].due
  /\ notice' = waiting[i].next
  /\ since' = now
  /\ held' = (held /\ Seen(waiting[i]))
  /\ waiting' = [waiting EXCEPT ![i] = None]
  /\ UNCHANGED now

\* Another change came first where this one changes something
Anew(i) ==
  /\ waiting[i] # None
  /\ now >= waiting[i].due
  /\ waiting[i].at < since
  /\ waiting' = [waiting EXCEPT ![i] = Decided(waiting[i].next)]
  /\ UNCHANGED <<now, notice, since, held>>

Tick == now < MaxTime /\ now' = now + 1 /\ UNCHANGED <<notice, waiting, since, held>>

Next == Tick \/ \E i \in Ids : Decide(i) \/ Withdraw(i) \/ CarryOut(i) \/ Anew(i)

Spec == Init /\ [][Next]_vars

\* No rules come into force that somebody didn't see wait who looks once in each notice
NoticeHeld == held

\* Of a change that waits, neither the day nor what it says can change, except by deciding anew
Promised == [][\A i \in Ids : (waiting[i] # None /\ waiting'[i] # None /\ waiting'[i] # waiting[i]) => now >= waiting[i].due]_vars
================================================================================
