---------------------------- MODULE SequencedAuthority ----------------------------
(* What an act of the authority or a payment counts for, where the authority stands in the ledger's own
   sequence (docs/specs/09-LEAST-WORK.md, section 3): everything is judged at its place in the chain, a fact
   names the batch its author had seen, and an act of the authority names the last change it saw.

   The ledger can get another orderer, whose first batch goes on from an earlier one. What stood after that is
   given up. Who may do that, and how far a reader follows by itself, is Chronolog's model OrderTerms.tla. Here
   every reader follows. One batch holds at most one fact, and a chain stands for its own hash. *)
EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS
  Facts,           \* the facts that can be written: "grant" and "remove" set the role, "pay" needs it
  Readers, MaxH,
  MaxTerm,         \* how often the orderer can change. All but the first are honest
  Forks,           \* the first orderer shows each reader what it likes
  \* The rules under test; a fault switches one off
  NamesHead,       \* a fact stands only above the very batch its author had seen; FALSE: only above its height
  NamesChange,     \* an act of the authority names the last change it saw; FALSE: only the height
  RefusesStale

VARIABLES
  made,   \* fact -> what its author had seen when writing it, or None
  own,    \* term -> the chain that its honest orderer has made
  begun,  \* the terms whose orderer has begun
  chain   \* reader -> the chain it holds as final

vars == <<made, own, begun, chain>>

None == [none |-> TRUE]
Terms == 0..MaxTerm
Front(x) == SubSeq(x, 1, Len(x) - 1)
Last(x) == x[Len(x)]
Prefix(x, y) == Len(x) <= Len(y) /\ SubSeq(y, 1, Len(x)) = x
Term(x) == IF x = <<>> THEN 0 ELSE Last(x).t

\* The height a fact counts as having seen, at the end of chain x: what was given up since doesn't count
Seen(f, x) == LET kept == Len(SelectSeq(x, LAMBDA b : b.t <= made[f].t)) IN
  IF Term(x) > made[f].t /\ Len(made[f].at) > kept THEN kept ELSE Len(made[f].at)

\* The role after a chain, the fact that set it last, and the height
Holds(f, st, x) ==
  IF f = "pay" THEN st.v = "yes"
  ELSE ~RefusesStale \/ (IF NamesChange THEN made[f].saw = st.by ELSE st.at <= Seen(f, x))
RECURSIVE Role(_)
Role(x) ==
  IF x = <<>> THEN [v |-> "no", by |-> "genesis", at |-> 0] ELSE
  LET f == Last(x).f st == Role(Front(x)) IN
  IF f \in {"-", "pay"} \/ ~Holds(f, st, Front(x)) THEN st ELSE [v |-> IF f = "grant" THEN "yes" ELSE "no", by |-> f, at |-> Len(x)]

\* What may stand after chain p: any fact written and not yet in it, or nothing
Allowed(p, f) ==
  f = "-" \/ (/\ made[f] # None
              /\ \A i \in 1..Len(p) : p[i].f # f
              /\ IF NamesHead THEN Term(p) > made[f].t \/ Prefix(made[f].at, p) ELSE Seen(f, p) <= Len(p))
After(p, t) == IF Len(p) >= MaxH THEN {} ELSE {Append(p, [t |-> t, f |-> f]) : f \in {g \in Facts \cup {"-"} : Allowed(p, g)}}

Init == made = [f \in Facts |-> None] /\ own = [t \in Terms |-> <<>>] /\ begun = {0} /\ chain = [r \in Readers |-> <<>>]

\* A reader writes a fact, naming what it has seen
Write(f, r) ==
  /\ made[f] = None
  /\ made' = [made EXCEPT ![f] = [t |-> Term(chain[r]), at |-> chain[r], saw |-> Role(chain[r]).by]]
  /\ UNCHANGED <<own, begun, chain>>

\* An honest orderer makes one chain. The first batch of a new one goes on from any earlier batch
Order(t) ==
  /\ ~(t = 0 /\ Forks)
  /\ \E p \in IF t \in begun THEN {own[t]}
             ELSE UNION {{SubSeq(x, 1, n) : n \in 0..Len(x)} : x \in {y \in {own[u] : u \in 0..(t - 1)} \cup {chain[r] : r \in Readers} : Term(y) < t}} :
       \E x \in After(p, t) : own' = [own EXCEPT ![t] = x]
  /\ begun' = begun \cup {t}
  /\ UNCHANGED <<made, chain>>

Settle(r) ==
  /\ \/ Forks /\ Term(chain[r]) = 0 /\ \E x \in After(chain[r], 0) : chain' = [chain EXCEPT ![r] = x]
     \/ \E t \in Terms : /\ t \in begun /\ ~(t = 0 /\ Forks)
                         /\ t > Term(chain[r]) \/ (t = Term(chain[r]) /\ Len(own[t]) > Len(chain[r]))
                         /\ \E n \in 1..Len(own[t]) :
                              /\ own[t][n].t = t /\ (t = Term(chain[r]) => n > Len(chain[r]))
                              /\ chain' = [chain EXCEPT ![r] = SubSeq(own[t], 1, n)]
  /\ UNCHANGED <<made, own, begun>>

Next == (\E f \in Facts, r \in Readers : Write(f, r)) \/ (\E t \in Terms : Order(t)) \/ (\E r \in Readers : Settle(r))
Spec == Init /\ [][Next]_vars
Symmetry == Permutations(Readers)

-----------------------------------------------------------------------------
\* What an author had seen stands before its fact, unless a change of orderer gave it up
SeenBefore == \A r \in Readers : \A i \in 1..Len(chain[r]) :
  LET f == chain[r][i].f IN (f # "-" /\ chain[r][i].t = made[f].t) => Prefix(made[f].at, SubSeq(chain[r], 1, i - 1))
\* An act of the authority has effect only on what its author saw
NothingStale == \A r \in Readers : \A i \in 1..Len(chain[r]) :
  LET f == chain[r][i].f p == SubSeq(chain[r], 1, i - 1) IN
  (f \in {"grant", "remove"} /\ Role(SubSeq(chain[r], 1, i)).by = f) => made[f].saw = Role(p).by
===============================================================================
