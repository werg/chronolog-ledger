----------------------------- MODULE StandingTasks -----------------------------
(* Paid standing tasks (Spec 32, crates/contracts/tasks), for what goes over several slots, seats and entries. What one bill comes to, and the money over any
   order of steps, is proved in Lean over the Rust (crates/contracts/tasks_base/proof).

   A task has an executor (seat 0) and a standby (seat 1). Slot n is due at time n, and time goes by beats. The owner, both seats and whoever asks or challenges
   do anything that the contract lets them do, alone or agreed with each other: they make a run up, write a beat without it, keep its output back, bill what they
   like, ask for anything, answer or not, challenge what is right, take their bond out, or sleep. The judges answer with the truth or not at all: fewer of them lie
   than their account needs. So each law speaks of whoever did their part, whatever the others did. But for the beats a time has no number: it is over whenever
   whoever had it did nothing.

   Each constant that is FALSE, SilencePays, a grace below two beats, and a challenger's bond below the pay leave one rule out. *)
EXTENDS Integers, FiniteSets

CONSTANTS
  Slots,              \* 1..n
  Grace,              \* in beats: when the standby may begin
  ChallengeBond,
  OwnLock,            \* each bill locks a bond for itself alone. FALSE: one bond for all that are open
  SilencePays,        \* TRUE: if the judges say nothing the executor is paid
  Bounded,            \* only slots that were due, and for which the seat has a beat, can be billed
  InOrder,            \* a seat is paid only where no earlier one has a beat
  DeclaresFile        \* the entry of a beat declares the file with the outputs, so it is there for everybody

Seats == {0, 1}
Pay == 2
Lock == 3
Last == Cardinality(Slots) + Grace + 2
Open == {"billed", "asked", "answered", "challenged"}

VARIABLES clock, beat, item, note, bond, locked, paid, began, bad
vars == <<clock, beat, item, note, bond, locked, paid, began, bad>>

Init ==
  /\ clock = 0
  \* What stands in a seat's beat for a slot: "none", no beat; "empty", a beat without this slot; a run that is "right" or "wrong"; or "kept", right, but its output isn't to be had
  /\ beat = [j \in Seats |-> [n \in Slots |-> "none"]]
  /\ item = [j \in Seats |-> [n \in Slots |-> "none"]]
  /\ note = [j \in Seats |-> [n \in Slots |-> FALSE]]
  /\ bond = [j \in Seats |-> Cardinality(Slots) * Lock]
  /\ locked = [j \in Seats |-> 0]
  /\ paid = [n \in Slots |-> {}]
  /\ began = {}
  /\ bad = {}

\* The period in whose beat a run stands. That beat is written in the next one
Place(j, n) == n + j * Grace
Closed(j, n) == clock >= Place(j, n) + 2
Free(j) == bond[j] - locked[j]
OpenOf(j) == {n \in Slots : item[j][n] \in Open}

-----------------------------------------------------------------------------
(* What people do *)
Tick ==
  /\ clock < Last
  /\ clock' = clock + 1
  /\ UNCHANGED <<beat, item, note, bond, locked, paid, began, bad>>
Write(j, n, what) ==
  /\ clock = Place(j, n) + 1 /\ beat[j][n] = "none"
  /\ what = "kept" => ~DeclaresFile
  /\ beat' = [beat EXCEPT ![j][n] = what]
  /\ UNCHANGED <<clock, item, note, bond, locked, paid, began, bad>>
\* A standby that does its part runs a slot once it is its turn and no beat of the executor's is there
StepIn(n) ==
  /\ clock >= n + Grace /\ beat[0][n] = "none" /\ n \notin began
  /\ began' = began \cup {n}
  /\ UNCHANGED <<clock, beat, item, note, bond, locked, paid, bad>>

First(j, n) == \A i \in Seats : i < j => beat[i][n] = "none"
Bill(j, n) ==
  /\ item[j][n] = "none"
  /\ Bounded => /\ \A i \in Seats : i <= j => Closed(i, n)
                /\ beat[j][n] # "none"
                /\ InOrder => First(j, n)
  /\ IF OwnLock \/ OpenOf(j) = {}
       THEN Free(j) >= Lock /\ locked' = [locked EXCEPT ![j] = @ + Lock]
       ELSE UNCHANGED locked
  /\ item' = [item EXCEPT ![j][n] = "billed"]
  /\ bad' = bad \cup (IF clock < n THEN {"future"} ELSE {})
  /\ UNCHANGED <<clock, beat, note, bond, paid, began>>
Ask(j, n) ==
  /\ item[j][n] = "billed"
  /\ item' = [item EXCEPT ![j][n] = "asked"]
  /\ UNCHANGED <<clock, beat, note, bond, locked, paid, began, bad>>
Answer(j, n) ==
  /\ item[j][n] = "asked" /\ beat[j][n] \in {"right", "wrong", "kept"}
  /\ item' = [item EXCEPT ![j][n] = "answered"]
  /\ UNCHANGED <<clock, beat, note, bond, locked, paid, began, bad>>
Challenge(j, n) ==
  /\ item[j][n] = "answered"
  /\ item' = [item EXCEPT ![j][n] = "challenged"]
  /\ UNCHANGED <<clock, beat, note, bond, locked, paid, began, bad>>
\* They record what is right, whatever the leaf says
Judge(j, n) ==
  /\ item[j][n] = "challenged" /\ ~note[j][n]
  /\ note' = [note EXCEPT ![j][n] = TRUE]
  /\ UNCHANGED <<clock, beat, item, bond, locked, paid, began, bad>>
Withdraw(j) ==
  /\ Free(j) >= Lock
  /\ bond' = [bond EXCEPT ![j] = @ - Lock]
  /\ UNCHANGED <<clock, beat, item, note, locked, paid, began, bad>>

-----------------------------------------------------------------------------
(* What time does, with anybody who settles *)
Right(j, n) == beat[j][n] \in {"right", "kept"}
Fate(j, n) ==
  CASE item[j][n] = "asked" -> "struck"
    [] item[j][n] = "challenged" -> IF ~note[j][n] THEN "silent" ELSE IF Right(j, n) THEN "upheld" ELSE "refuted"
    [] OTHER -> "stands"
Gets(f) == IF f \in {"stands", "upheld"} \/ (f = "silent" /\ SilencePays) THEN Pay ELSE 0
Lost(f) == f \in {"struck", "refuted"}
Least(a, b) == IF a < b THEN a ELSE b
Broken(j, n, f, costs) ==
  {l \in {"madeup", "uncovered", "robbed", "unpaid", "cheap", "withheld", "twice"} :
     CASE l = "madeup" -> ~Right(j, n) /\ item[j][n] \in {"asked", "challenged"} /\ Gets(f) > 0
       [] l = "uncovered" -> Lost(f) /\ costs < Lock
       [] l = "robbed" -> Right(j, n) /\ f # "struck" /\ costs > 0
       [] l = "unpaid" -> Right(j, n) /\ f \notin {"struck", "silent"} /\ Gets(f) = 0
       [] l = "cheap" -> Right(j, n) /\ f = "silent" /\ Gets(f) + ChallengeBond < Pay
       [] l = "withheld" -> beat[j][n] = "kept" /\ Gets(f) > 0
       [] l = "twice" -> Gets(f) > 0 /\ paid[n] \ {j} # {}}
Settle(j, n) ==
  LET f == Fate(j, n)
      costs == IF Lost(f) THEN Least(Lock, bond[j]) ELSE 0
  IN /\ item[j][n] \in Open
     /\ item' = [item EXCEPT ![j][n] = "done"]
     /\ bond' = [bond EXCEPT ![j] = @ - costs]
     /\ locked' = [locked EXCEPT ![j] = IF OwnLock \/ OpenOf(j) = {n} THEN @ - Lock ELSE @]
     /\ paid' = [paid EXCEPT ![n] = IF Gets(f) > 0 THEN @ \cup {j} ELSE @]
     /\ bad' = bad \cup Broken(j, n, f, costs)
     /\ UNCHANGED <<clock, beat, note, began>>

ByItself == \E j \in Seats, n \in Slots : Settle(j, n)
Next ==
  \/ Tick
  \/ ByItself
  \/ \E j \in Seats : Withdraw(j)
  \/ \E n \in Slots : StepIn(n)
  \/ \E j \in Seats, n \in Slots :
       \/ \E what \in {"empty", "right", "wrong", "kept"} : Write(j, n, what)
       \/ Bill(j, n)
       \/ Ask(j, n)
       \/ Answer(j, n)
       \/ Challenge(j, n)
       \/ Judge(j, n)
Spec == Init /\ [][Next]_vars /\ WF_vars(ByItself)

-----------------------------------------------------------------------------
\* Each bond holds a lock for every bill that is open, whatever was taken out between
LocksAddUp == \A j \in Seats : locked[j] = Lock * Cardinality(OpenOf(j)) /\ locked[j] <= bond[j]
\* Whatever is lost costs a whole lock, however many are lost at once
LossIsCovered == "uncovered" \notin bad
\* What isn't there, or was made up, earns nothing once somebody has asked or said so, not even while the judges sleep
MadeUpEarnsNothing == "madeup" \notin bad
\* Who ran it and shows it is paid, unless the judges were needed and slept, and loses no bond, whoever lies or sleeps
WorkIsPaid == "unpaid" \notin bad
WorkerKeepsBond == "robbed" \notin bad
\* and where they slept, the challenger's bond is no less than the pay
NoFreeRun == "cheap" \notin bad
\* Nothing is billed before it was due
NothingAhead == "future" \notin bad
\* A slot is paid to one seat at most
OnePaid == "twice" \notin bad
\* Nothing is paid whose output the owner can't have
DeliveredOrNotPaid == "withheld" \notin bad
\* A standby that waits for its turn and sees no beat is not overtaken by one
NotInVain == \A n \in began : beat[0][n] = "none"
\* Every bill ends, if somebody settles
AllEnd == \A j \in Seats, n \in Slots : item[j][n] \in Open ~> item[j][n] = "done"
================================================================================
