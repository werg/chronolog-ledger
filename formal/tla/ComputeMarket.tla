----------------------------- MODULE ComputeMarket -----------------------------
(* The market for computation (Spec 23, crates/contracts/compute), for what goes over several jobs and entries. What one job comes to is proved in Lean over the
   Rust (crates/contracts/compute_sla/proof).

   The buyer, the executor, those who are drawn and whoever challenges do anything that the contract lets them do: they make something up, lie about another, show
   nothing, keep an opening or the coin back, or sleep. The judges answer with the truth or not at all: fewer of them lie than their account needs. So each law
   below speaks of whoever did their part in a job, whatever the others did. Time has no number: a time is over whenever whoever had it did nothing.

   Each constant that is FALSE, and a bond below the pay, leaves one rule out. *)
EXTENDS Integers, FiniteSets

CONSTANTS
  Jobs,               \* 1..n, asked for in this order, all for the same request
  Peers,              \* who stands in the list of those who check
  Openings,           \* what an opening may be like: "good", or "bad", which doesn't open
  Sayings,            \* what a peer may report: "right", "wrong", or "ee", that it couldn't open it
  ChallengeBond,
  ByNumber,           \* a job is named by the buyer's next number, and not by its request
  NamesNote,          \* whoever settles has to name the judges' note
  SilencePays,        \* TRUE: if the judges say nothing the executor is paid
  CoinAfterClaim,
  ClaimAfterReports,
  OpeningOrLoss,      \* who gives those who were drawn no opening loses the bond
  PeersLook           \* they open the output before they show their report

Pay == 2              \* the escrow, all of which the job costs
CheckPay == 1
Fee == 1
Stake == CheckPay + Fee
Lock == 3             \* the executor's bond for one job
Miss == 1             \* what of a bond or a stake it costs not to be there

VARIABLES job, bond, locked, notes, bad
vars == <<job, bond, locked, notes, bad>>

Who == Peers \cup {"executor"}
Blank == [ph |-> "none", claim |-> "right", good |-> TRUE, coin |-> FALSE, tossed |-> FALSE, drawn |-> {}, opened |-> "no", early |-> FALSE,
          said |-> [p \in Peers |-> "none"], told |-> [p \in Peers |-> "none"], chal |-> FALSE]
Over == [Blank EXCEPT !.ph = "done"]
NoNote == [v |-> "none", of |-> 0]

Init ==
  /\ job = [j \in Jobs |-> Blank]
  /\ bond = [w \in Who |-> Cardinality(Jobs) * (IF w = "executor" THEN Lock ELSE Stake)]
  /\ locked = [w \in Who |-> 0]
  /\ notes = [j \in Jobs |-> NoNote]
  /\ bad = {}

Free(w) == bond[w] - locked[w]
Name(j) == IF ByNumber THEN j ELSE 1
Reported(x) == {p \in x.drawn : x.said[p] # "none"}
Told(x) == {p \in x.drawn : x.told[p] # "none"}

-----------------------------------------------------------------------------
(* What people do *)
\* `coin`: whether it will say that the job is checked. Nobody but the buyer knows it
Ask(j, coin) ==
  /\ job[j].ph = "none"
  /\ \A i \in Jobs : i < j => job[i].ph # "none"
  /\ Free("executor") >= Lock
  /\ job' = [job EXCEPT ![j] = [Blank EXCEPT !.ph = "open", !.coin = coin]]
  /\ locked' = [locked EXCEPT !["executor"] = @ + Lock]
  /\ UNCHANGED <<bond, notes, bad>>
CoinTooSoon(j) ==
  /\ ~CoinAfterClaim
  /\ job[j].ph = "open" /\ ~job[j].tossed
  /\ job' = [job EXCEPT ![j].tossed = TRUE]
  /\ UNCHANGED <<bond, locked, notes, bad>>
\* `good`: the output that it will show is there and opens
Claim(j, claim, good) ==
  /\ job[j].ph = "open"
  /\ job' = [job EXCEPT ![j] = [@ EXCEPT !.ph = "claimed", !.claim = claim, !.good = good]]
  /\ bad' = bad \cup (IF job[j].tossed THEN {"foresaw"} ELSE {})
  /\ UNCHANGED <<bond, locked, notes>>
Toss(j) ==
  /\ job[j].ph = "claimed"
  /\ LET fit == IF job[j].coin THEN {p \in Peers : Free(p) >= Stake} ELSE {} IN
     /\ job' = [job EXCEPT ![j] = [@ EXCEPT !.ph = IF fit = {} THEN "ready" ELSE "drawn", !.coin = FALSE, !.tossed = TRUE, !.drawn = fit]]
     /\ locked' = [w \in Who |-> IF w \in fit THEN locked[w] + Stake ELSE locked[w]]
  /\ UNCHANGED <<bond, notes, bad>>
Open(j, how) ==
  /\ job[j].ph = "drawn" /\ job[j].opened = "no"
  /\ job' = [job EXCEPT ![j].opened = how]
  /\ UNCHANGED <<bond, locked, notes, bad>>
\* A hash, so whoever reports learns nothing from those who did before
Report(j, p, v) ==
  /\ job[j].ph = "drawn" /\ p \in job[j].drawn /\ job[j].said[p] = "none"
  /\ LET x == [job[j] EXCEPT !.said[p] = v]
         all == Reported(x) = x.drawn
     IN job' = [job EXCEPT ![j] = [x EXCEPT !.ph = IF ~all THEN "drawn" ELSE IF x.early THEN "seen" ELSE "ready"]]
  /\ bad' = bad \cup (IF job[j].early THEN {"copied"} ELSE {})
  /\ UNCHANGED <<bond, locked, notes>>
Show(j) ==
  /\ job[j].ph = "ready"
  /\ job' = [job EXCEPT ![j].ph = IF Reported(job[j]) = {} THEN "shown" ELSE "seen"]
  /\ UNCHANGED <<bond, locked, notes, bad>>
ShowTooSoon(j) ==
  /\ ~ClaimAfterReports
  /\ job[j].ph = "drawn" /\ ~job[j].early
  /\ job' = [job EXCEPT ![j].early = TRUE]
  /\ UNCHANGED <<bond, locked, notes, bad>>
\* `there`: whether the output could be had and opened
Tell(j, p, there) ==
  /\ job[j].ph = "seen" /\ job[j].said[p] # "none" /\ job[j].told[p] = "none"
  /\ PeersLook \/ there = "yes"
  /\ LET x == [job[j] EXCEPT !.told[p] = there] IN
     job' = [job EXCEPT ![j] = [x EXCEPT !.ph = IF Told(x) = Reported(x) THEN "heard" ELSE "seen"]]
  /\ UNCHANGED <<bond, locked, notes, bad>>
Challenge(j) ==
  /\ job[j].ph = "shown"
  /\ job' = [job EXCEPT ![j] = [@ EXCEPT !.ph = "heard", !.chal = TRUE]]
  /\ UNCHANGED <<bond, locked, notes, bad>>
Withdraw ==
  /\ Free("executor") >= Lock
  /\ bond' = [bond EXCEPT !["executor"] = @ - Lock]
  /\ UNCHANGED <<job, locked, notes, bad>>

Contested(x) == x.chal \/ \E p \in Told(x) : x.said[p] # x.claim \/ x.told[p] = "no"
\* They run it, and then look whether what was claimed rightly can be had
Truth(x) == IF x.claim = "right" /\ ~x.good THEN "ff" ELSE "right"
Judge(j) ==
  /\ job[j].ph = "heard" /\ Contested(job[j]) /\ notes[Name(j)] = NoNote
  /\ notes' = [notes EXCEPT ![Name(j)] = [v |-> Truth(job[j]), of |-> j]]
  /\ UNCHANGED <<job, bond, locked, bad>>

-----------------------------------------------------------------------------
(* What time does, with anybody who settles *)
TimeUp(j) ==
  LET x == job[j]
      to == CASE x.ph = "claimed" -> "ready"
              [] x.ph = "drawn" -> "ready"
              [] x.ph = "seen" -> IF Told(x) = {} THEN "shown" ELSE "heard"
              [] OTHER -> "none"
  IN /\ x.ph \in {"claimed", "seen"} \/ (x.ph = "drawn" /\ x.opened # "no")
     /\ job' = [job EXCEPT ![j] = [x EXCEPT !.ph = to, !.coin = FALSE]]
     /\ UNCHANGED <<bond, locked, notes, bad>>

\* How it ends, with what the note says: "none" if there is none
Fate(x, v) ==
  CASE x.ph = "open" -> "late"
    [] x.ph = "drawn" -> "closed"
    [] x.ph = "ready" -> "unshown"
    [] x.ph = "shown" -> "stands"
    [] x.ph = "heard" -> IF ~Contested(x) THEN "stands" ELSE IF v = "none" THEN "silent" ELSE IF v = x.claim THEN "upheld" ELSE "refuted"
    [] OTHER -> "none"
Escrow(f) == IF f \in {"stands", "upheld"} \/ (f = "silent" /\ SilencePays) THEN Pay ELSE 0
Lost(f) == CASE f = "late" -> Miss
             [] f = "closed" -> IF OpeningOrLoss THEN Lock ELSE 0
             [] f \in {"unshown", "refuted"} -> Lock
             [] OTHER -> 0
Meant(x, p) == IF x.told[p] = "no" /\ x.said[p] = x.claim THEN "ff" ELSE x.said[p]
Seat(x, f, v, p) ==
  CASE x.said[p] = "none" -> IF f = "closed" THEN "paid" ELSE "missed"
    [] x.said[p] # "none" /\ x.told[p] = "none" -> IF f \in {"closed", "unshown"} THEN "paid" ELSE "missed"
    [] x.told[p] # "none" /\ x.said[p] = "ee" -> "garbled"
    [] OTHER -> IF f \in {"upheld", "refuted"} /\ Meant(x, p) # v THEN "wrong" ELSE "paid"
StakeLost(s) == CASE s = "missed" -> Miss [] s = "wrong" -> Stake [] OTHER -> 0

\* Ran it, said what came out, and looked at the output as far as peers do
Ran(x, p) == x.opened = "good" /\ x.said[p] = "right" /\ x.told[p] = (IF x.good \/ ~PeersLook THEN "yes" ELSE "no")
DidTheirPart(x, f, p) ==
  \/ f = "closed"
  \/ f = "unshown" /\ x.said[p] # "none"
  \/ Ran(x, p)
  \/ x.opened = "bad" /\ x.said[p] = "ee" /\ x.told[p] # "none"
\* The laws that this end breaks. `note`: what the judges have recorded under its name, whether whoever settles names it or not
Broken(j, x, f, note) ==
  LET slept == Contested(x) /\ note = NoNote
      worked == x.claim = "right" /\ x.good /\ (x.drawn = {} \/ x.opened = "good") /\ f \notin {"late", "closed", "unshown"}
      seen == \E p \in x.drawn : Ran(x, p)
  IN {l \in {"robbed", "unpaid", "peer", "madeup", "uncaught", "undelivered", "freerun", "other"} :
       CASE l = "robbed" -> worked /\ Lost(f) > 0
         [] l = "unpaid" -> worked /\ ~slept /\ Escrow(f) = 0
         [] l = "peer" -> (\E p \in x.drawn : DidTheirPart(x, f, p) /\ (StakeLost(Seat(x, f, note.v, p)) > 0 \/ (x.said[p] # "ee" /\ Seat(x, f, note.v, p) # "paid")))
         [] l = "madeup" -> x.claim = "wrong" /\ (seen \/ x.chal) /\ Escrow(f) > 0
         [] l = "uncaught" -> x.claim = "wrong" /\ ((seen /\ ~slept) \/ (x.opened = "no" /\ Reported(x) # x.drawn)) /\ Lost(f) < Lock
         [] l = "undelivered" -> ~x.good /\ seen /\ Escrow(f) > 0
         [] l = "freerun" -> x.claim = "right" /\ x.good /\ x.chal /\ slept /\ Pay > ChallengeBond
         [] l = "other" -> f \in {"upheld", "refuted"} /\ note.of # j}
Settle(j, named) ==
  LET x == job[j]
      note == notes[Name(j)]
      v == IF named THEN note.v ELSE "none"
      f == Fate(x, v)
      back == [p \in Peers |-> IF p \in x.drawn THEN Stake ELSE 0]
  IN /\ named \/ ~NamesNote
     /\ x.ph \in {"open", "ready", "shown", "heard"} \/ (x.ph = "drawn" /\ x.opened = "no")
     /\ job' = [job EXCEPT ![j] = Over]
     /\ locked' = [w \in Who |-> locked[w] - (IF w = "executor" THEN Lock ELSE back[w])]
     /\ bond' = [w \in Who |-> bond[w] - (IF w = "executor" THEN Lost(f) ELSE IF w \in x.drawn THEN StakeLost(Seat(x, f, v, w)) ELSE 0)]
     /\ bad' = bad \cup Broken(j, x, f, note)
     /\ UNCHANGED notes

ByItself == \E j \in Jobs : TimeUp(j) \/ \E named \in BOOLEAN : Settle(j, named)
Next ==
  \/ ByItself
  \/ Withdraw
  \/ \E j \in Jobs :
       \/ \E coin \in BOOLEAN : Ask(j, coin)
       \/ CoinTooSoon(j)
       \/ \E claim \in {"right", "wrong"}, good \in BOOLEAN : Claim(j, claim, good)
       \/ Toss(j)
       \/ \E how \in Openings : Open(j, how)
       \/ \E p \in Peers, v \in Sayings : Report(j, p, v)
       \/ Show(j)
       \/ ShowTooSoon(j)
       \/ \E p \in Peers, there \in {"yes", "no"} : Tell(j, p, there)
       \/ Challenge(j)
       \/ Judge(j)
Spec == Init /\ [][Next]_vars /\ WF_vars(ByItself)

-----------------------------------------------------------------------------
Alive(j) == job[j].ph \notin {"none", "done"}
\* Each bond holds just the locks of the jobs that are open, and none of them twice, whatever was taken out between
LocksAddUp ==
  /\ locked["executor"] = Lock * Cardinality({j \in Jobs : Alive(j)})
  /\ \A p \in Peers : locked[p] = Stake * Cardinality({j \in Jobs : p \in job[j].drawn})
  /\ \A w \in Who : locked[w] <= bond[w]
\* Who ran it, showed it in time and delivered it is paid, unless the judges were needed and slept
WorkIsPaid == "unpaid" \notin bad
\* and loses no bond, whoever lies or sleeps
WorkerKeepsBond == "robbed" \notin bad
\* Who was drawn and did their part is paid and has the stake back. Who couldn't open it has the stake back
PeerKeepsStake == "peer" \notin bad
\* Something made up earns nothing of the escrow once somebody has said so, not even while the judges sleep
MadeUpEarnsNothing == "madeup" \notin bad
\* and costs the bond where one of those drawn ran it, or never got to
CaughtLosesBond == "uncaught" \notin bad
DeliveredOrNotPaid == "undelivered" \notin bad
\* A challenge that nobody answers leaves the buyer with no more than if they had paid
NoFreeRun == "freerun" \notin bad
OwnVerdict == "other" \notin bad
\* Whether a job is checked is open until its claim is final
NobodyForesees == "foresaw" \notin bad
\* and what was claimed until all reports are
NobodyCopies == "copied" \notin bad
\* Every job ends, if somebody settles
AllEnd == \A j \in Jobs : Alive(j) ~> job[j].ph = "done"
================================================================================
