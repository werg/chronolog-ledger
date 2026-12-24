------------------------------ MODULE Presence ------------------------------
(* Who votes in the next period (docs/specs/10-MEMBER-CONSENSUS.md section 5; Chronolog, member-call.ts, member-draw.ts).   *)
(* Only those drawn are asked; whoever is there shows their chain number at the call (0 here), and one voter writes an      *)
(* entry (`present`) with a bit for each who did. The voters of now list it only if they heard everybody it has, and if it  *)
(* leaves out nobody they heard longer than Margin before its date.                                                         *)
(* One member is looked at, whom the entry has or leaves out: one who is there, one who is away, or a liar who tells whom it  *)
(* likes, when it likes. Whatever an honest voter heard the others hear within Delay. A liar dates its entry as it likes from *)
(* Answer on, also back. That the voters come to one decision on an entry is a matter of EdgeOfWindow.                        *)
EXTENDS Naturals, FiniteSets

CONSTANTS Honest, Liars, Delay,
  Margin,   \* so long before its date an entry must have heard whom others heard
  Answer,   \* the earliest date of an entry
  Slack     \* so long after its date voters may still list it

VARIABLES now, kind, heard, entry, listed
vars == <<now, kind, heard, entry, listed>>
End == Answer + 2 * Slack
Never == End + 1
None == [at |-> Never, has |-> FALSE, fair |-> FALSE]
Accept == (Cardinality(Honest) + 4 * Cardinality(Liars)) \div 2 + 1

Init == now = 0 /\ kind \in {"there", "away", "sly"} /\ heard = [v \in Honest |-> Never] /\ entry = None /\ listed = {}

\* One who is away can't be heard: nobody else knows the next number of their chain
Hear(v) == kind # "away" /\ heard[v] = Never /\ heard' = [heard EXCEPT ![v] = now] /\ UNCHANGED <<now, kind, entry, listed>>
\* An honest voter writes what it heard; a liar what it likes
Write(v) == entry = None /\ now >= Answer /\ entry' = [at |-> now, has |-> heard[v] # Never, fair |-> TRUE] /\ UNCHANGED <<now, kind, heard, listed>>
Forge == entry = None /\ \E at \in Answer..now, has \in BOOLEAN : entry' = [at |-> at, has |-> has, fair |-> FALSE] /\ UNCHANGED <<now, kind, heard, listed>>
Rightly(v) == IF entry.has THEN heard[v] # Never ELSE heard[v] = Never \/ heard[v] + Margin > entry.at
MayList(v) == entry # None /\ v \notin listed /\ now <= entry.at + Slack /\ Rightly(v)
List(v) == MayList(v) /\ listed' = listed \cup {v} /\ UNCHANGED <<now, kind, heard, entry>>

\* Time goes on once everybody has what must have come by then, and once it is written what is to be written now
Tick ==
  /\ now < End
  /\ kind = "there" /\ now >= Delay => \A v \in Honest : heard[v] # Never
  /\ \A v, w \in Honest : heard[v] + Delay <= now => heard[w] # Never
  /\ \A v \in Honest : now = entry.at + Slack => ~MayList(v)
  /\ now' = now + 1 /\ UNCHANGED <<kind, heard, entry, listed>>
Next == Tick \/ Forge \/ \E v \in Honest : Hear(v) \/ Write(v) \/ List(v)
Spec == Init /\ [][Next]_vars

\* The liars list whatever they like
In == entry # None /\ Cardinality(listed) + Cardinality(Liars) >= Accept
NobodyKeptOut == In /\ kind = "there" => entry.has
NobodyBroughtIn == In /\ kind = "away" => ~entry.has
\* Whatever a sly one does: what an honest voter writes every honest voter lists in time
GoesThrough == entry.fair /\ now > entry.at + Slack => listed = Honest
=============================================================================
