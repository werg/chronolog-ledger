------------------------------ MODULE Messages ------------------------------
(* Messages between two logs (Chronolog's docs/ANSWERS_PLAN.md): a row in the sender's state, a bit in the    *)
(* receiver's, `until`, the way back, and clearing up. Anybody brings any point there ever was, as   *)
(* old as they like. A log closes up to a time; an entry counts at a time after that. `counted` is   *)
(* the batch's time in an agreed order, and the entry's own in authored order.                      *)
EXTENDS Naturals, FiniteSets

CONSTANTS Msgs, Until, MaxTime,
  ByOwnTime,     \* wrong: in an agreed order the entry's own time is held against `until`
  EarlyReturns,  \* wrong: the sender takes a point that is not closed yet for the way back
  TooSoon,       \* wrong: any closed point will do for the way back
  BitsGo,        \* wrong: the receiver forgets the bits of a block that is done
  Recovers       \* the receiver goes back to an earlier state, and the sender goes on as before

VARIABLES now,
  sent, returned, cleared, sPoints,       \* the sender: rows, given back, block gone, its closed states
  taken, bits, closed, rPoints, times     \* the receiver: how often each took effect, its bits, closed up to, its points

vars == <<now, sent, returned, cleared, sPoints, taken, bits, closed, rPoints, times>>
Never == MaxTime + 1

Init == /\ now = 0 /\ sent = {} /\ returned = {} /\ cleared = FALSE /\ sPoints = {}
        /\ taken = [m \in Msgs |-> 0] /\ bits = {} /\ closed = 0 /\ rPoints = {} /\ times = [m \in Msgs |-> Never]

Tick == now < MaxTime /\ now' = now + 1 /\ UNCHANGED <<sent, returned, cleared, sPoints, taken, bits, closed, rPoints, times>>

Send(m) == /\ m \notin sent /\ ~cleared /\ sent' = sent \cup {m}
           /\ UNCHANGED <<now, returned, cleared, sPoints, taken, bits, closed, rPoints, times>>

SignSender == /\ sPoints' = sPoints \cup {IF cleared THEN {} ELSE sent}
              /\ UNCHANGED <<now, sent, returned, cleared, taken, bits, closed, rPoints, times>>

(* An entry counts at `t`, after what is closed. `own` is what it says itself, any time up to now. *)
Take(m, t, own) ==
  /\ \E p \in sPoints : m \in p
  /\ m \notin bits /\ t > closed /\ t <= now /\ own <= t
  /\ (IF ByOwnTime THEN own ELSE t) <= Until[m]
  /\ bits' = bits \cup {m} /\ taken' = [taken EXCEPT ![m] = @ + 1] /\ times' = [times EXCEPT ![m] = t]
  /\ UNCHANGED <<now, sent, returned, cleared, sPoints, closed, rPoints>>

(* A closed point: everything up to `c` is decided. An early one says how things stand now. *)
Close(c) == /\ c > closed /\ c <= now /\ closed' = c
            /\ rPoints' = rPoints \cup {[at |-> c, bits |-> {m \in bits : times[m] <= c}, early |-> FALSE]}
            /\ UNCHANGED <<now, sent, returned, cleared, sPoints, taken, bits, times>>
Early == /\ rPoints' = rPoints \cup {[at |-> now, bits |-> bits, early |-> TRUE]}
         /\ UNCHANGED <<now, sent, returned, cleared, sPoints, taken, bits, closed, times>>

GiveBack(m, p) ==
  /\ m \in sent \ returned /\ ~cleared /\ m \notin p.bits
  /\ (p.early => EarlyReturns) /\ (TooSoon \/ p.at >= Until[m])
  /\ returned' = returned \cup {m}
  /\ UNCHANGED <<now, sent, cleared, sPoints, taken, bits, closed, rPoints, times>>

Clear(p) == /\ ~cleared /\ sent = Msgs /\ ~p.early /\ sent \subseteq (p.bits \cup returned) /\ cleared' = TRUE
            /\ UNCHANGED <<now, sent, returned, sPoints, taken, bits, closed, rPoints, times>>

Forget == /\ BitsGo /\ cleared /\ bits' = {}
          /\ UNCHANGED <<now, sent, returned, cleared, sPoints, taken, closed, rPoints, times>>

(* What it had taken since is undone at the receiver; a value that lay there is gone with it. *)
Recover(p) == /\ Recovers /\ ~p.early /\ bits' = p.bits
              /\ taken' = [m \in Msgs |-> IF m \in p.bits THEN taken[m] ELSE 0]
              /\ UNCHANGED <<now, sent, returned, cleared, sPoints, closed, rPoints, times>>

Next == \/ Tick \/ SignSender \/ Early \/ Forget
        \/ \E m \in Msgs : Send(m)
        \/ \E m \in Msgs, t, own \in 0..MaxTime : Take(m, t, own)
        \/ \E c \in 1..MaxTime : Close(c)
        \/ \E m \in Msgs, p \in rPoints : GiveBack(m, p)
        \/ \E p \in rPoints : Clear(p) \/ Recover(p)

Bringing == /\ WF_vars(Tick) /\ WF_vars(SignSender) /\ WF_vars(\E c \in 1..MaxTime : c = now /\ Close(c))
            /\ \A m \in Msgs : WF_vars(\E p \in rPoints : GiveBack(m, p))
Spec == Init /\ [][Next]_vars /\ Bringing

Once == \A m \in Msgs : taken[m] <= 1
OneOfTwo == \A m \in Msgs : ~(taken[m] > 0 /\ m \in returned)
(* Cleared only when all is done: taken there or back here, one of the two. *)
ClearedDone == cleared => \A m \in Msgs : taken[m] > 0 \/ m \in returned
OnlySent == \A m \in Msgs : taken[m] > 0 => m \in sent
(* What the sender shows as taken by a closed point stays taken. *)
Settles == \A m \in Msgs : (m \in sent /\ Until[m] <= MaxTime) ~> (taken[m] > 0 \/ m \in returned)
=============================================================================
