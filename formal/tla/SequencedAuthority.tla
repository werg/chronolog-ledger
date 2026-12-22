---------------------------- MODULE SequencedAuthority ----------------------------
(* A ledger whose authority is ordered in its own sequence (docs/specs/09-LEAST-WORK.md, sections 3
   and 4): who may do what and who signs change by place in the chain, and a recovery quorum
   replaces signers that are gone or dishonest.

   One batch holds at most one fact. A chain stands for its own hash. Agreement inside a committee is
   taken as given: an honest committee certifies one batch for each recovery number and height, a
   dishonest one certifies whatever the rules let stand. The recovery keys are modelled one by one.
   Dates are heights. *)
EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS
  Dishonest,   \* committees whose signatures anyone can have
  Facts,       \* the facts that can be written, a subset of AllFacts
  Nexts,       \* the committees a recovery may name
  Readers,
  Keys, BadKeys, KeyQuorum,   \* the recovery quorum, and its dishonest keys
  MaxH, MaxRec, Span,
  \* The rules under test; a fault switches one off
  NewSignersSign,  \* a change of signers is signed by the new ones before it is ordered
  NamesHead,       \* a fact names the head its author had seen, and stands only above that head; FALSE: only its height
  NamesChange,     \* an act of the authority names the last change it saw; FALSE: only the height
  RefusesStale,
  OneStartEach,    \* a recovery key signs one start for each number
  KeepsHead,       \* a recovery never goes below the head of the one before
  SpanHeld,        \* a replica goes back at most Span by itself
  TakesReports     \* the quorum names a head no lower than any reported to it

VARIABLES
  made,      \* fact -> what its author had seen when writing it, or None
  certs,     \* batches certified by honest committees
  chain,     \* reader -> the chain it holds as final
  ended,     \* reader -> the highest recovery whose end act it has seen
  stopped,   \* readers that stopped and wait for their person
  ends,      \* the highest recovery whose end act is out
  reported,  \* chains reported to the quorum
  signed,    \* key -> the start acts it signed
  early      \* recovery -> chains reported before the first honest key signed its start (for the property only)

vars == <<made, certs, chain, ended, stopped, ends, reported, signed, early>>

None == [none |-> TRUE]
\* A fact and what it does: it sets a role, sets the signers, or is a payment that needs the role
AllFacts == {"grant", "remove", "toC2", "toDead", "pay"}
Entry(f) == CASE f \in {"grant", "remove"} -> "role" [] f \in {"toC2", "toDead"} -> "signers" [] OTHER -> "none"
Value(f) == CASE f = "grant" -> "yes" [] f = "remove" -> "no" [] f = "toC2" -> "C2" [] f = "toDead" -> "Dead"
\* "Dead" is a mistyped key: nobody can sign for it. C2 and C3 are honest unless listed in Dishonest
CanSign(c) == c # "Dead"
Recs == 1..MaxRec

Front(x) == SubSeq(x, 1, Len(x) - 1)
Last(x) == x[Len(x)]
Prefix(x, y) == Len(x) <= Len(y) /\ SubSeq(y, 1, Len(x)) = x
\* How many batches of x are not in y: counted from where the two part, which may be below the head
Lost(x, y) == Len(x) - Cardinality({i \in 1..Len(x) : i <= Len(y) /\ SubSeq(x, 1, i) = SubSeq(y, 1, i)})
Rec(x) == IF x = <<>> THEN 0 ELSE Last(x).r

\* The part of x that stood before any recovery later than number n
Before(x, n) == SelectSeq(x, LAMBDA b : b.r <= n)
\* The height a fact counts as having seen, at the end of chain x
Seen(f, x) == LET kept == Len(Before(x, made[f].r)) IN
  IF Rec(x) > made[f].r /\ made[f].h > kept THEN kept ELSE made[f].h

(* The state after a chain: for each entry its value, the fact that set it last, and the height. *)
Genesis == [role |-> [v |-> "no", by |-> "genesis", at |-> 0], signers |-> [v |-> "C1", by |-> "genesis", at |-> 0]]
Holds(f, st, x) ==
  IF Entry(f) = "none" THEN st.role.v = "yes"
  ELSE \/ ~RefusesStale
       \/ IF NamesChange THEN made[f].saw[Entry(f)] = st[Entry(f)].by ELSE st[Entry(f)].at <= Seen(f, x)
RECURSIVE State(_)
State(x) ==
  IF x = <<>> THEN Genesis ELSE
  LET b == Last(x) p == Front(x) st0 == State(p)
      \* the first batch after a recovery stands under the signers its start act names
      st == IF b.r > Rec(p) THEN [st0 EXCEPT !.signers = [v |-> b.c, by |-> <<"start", b.r>>, at |-> Len(x)]] ELSE st0
  IN IF b.f = "-" \/ Entry(b.f) = "none" \/ ~Holds(b.f, st, p) THEN st
     ELSE [st EXCEPT ![Entry(b.f)] = [v |-> Value(b.f), by |-> b.f, at |-> Len(x)]]
Signers(x) == State(x).signers.v

Starts == UNION {signed[k] : k \in Keys \ BadKeys}
Certified(s) == Cardinality({k \in Keys \ BadKeys : s \in signed[k]}) + Cardinality(BadKeys) >= KeyQuorum
Started(n) == {s \in Starts : s.n = n /\ Certified(s)}

(* What may stand after chain p: any fact written and not yet in it, or nothing. *)
Allowed(p, f) ==
  \/ f = "-"
  \/ /\ made[f] # None
     /\ \A i \in 1..Len(p) : p[i].f # f
     /\ IF NamesHead THEN Rec(p) > made[f].r \/ Prefix(made[f].at, p) ELSE Seen(f, p) <= Len(p)
     /\ (NewSignersSign /\ Entry(f) = "signers") => CanSign(Value(f))
Next1(p) == {Append(p, [r |-> Rec(p), c |-> Signers(p), f |-> f]) : f \in {g \in Facts \cup {"-"} : Allowed(p, g)}}
Next2(p) == UNION {{Append(p, [r |-> s.n, c |-> s.next, f |-> f]) : f \in {g \in Facts \cup {"-"} : Allowed(p, g)}}
                   : s \in {t \in Starts : t.head = p /\ t.n > Rec(p) /\ Certified(t)}}
NextBatches(p) == {x \in Next1(p) \cup Next2(p) : CanSign(Last(x).c)}
IsCert(x) == x = <<>> \/ x \in certs \/ Last(x).c \in Dishonest

Init ==
  /\ made = [f \in Facts |-> None] /\ certs = {} /\ chain = [r \in Readers |-> <<>>]
  /\ ended = [r \in Readers |-> 0] /\ stopped = {} /\ ends = 0 /\ reported = {}
  /\ signed = [k \in Keys \ BadKeys |-> {}] /\ early = [n \in Recs |-> {}]

(* A reader writes a fact, naming what it has seen. *)
Write(f, r) ==
  /\ made[f] = None /\ r \notin stopped
  /\ made' = [made EXCEPT ![f] = [r |-> Rec(chain[r]), h |-> Len(chain[r]), at |-> chain[r],
       saw |-> [e \in {"role", "signers"} |-> State(chain[r])[e].by]]]
  /\ UNCHANGED <<certs, chain, ended, stopped, ends, reported, signed, early>>

(* An honest committee certifies one batch for each number and height, on a certified chain. Its
   members stop when they see an end act; they may see it late. *)
Heads == certs \cup {<<>>} \cup {chain[r] : r \in Readers} \cup {s.head : s \in Starts}
Certify ==
  \E p \in Heads : Len(p) < MaxH /\ \E x \in NextBatches(p) :
    /\ Last(x).c \notin Dishonest
    /\ \A y \in certs : ~(Rec(y) = Rec(x) /\ Len(y) = Len(x))
    /\ certs' = certs \cup {x}
    /\ UNCHANGED <<made, chain, ended, stopped, ends, reported, signed, early>>

Settle(r) ==
  /\ r \notin stopped /\ Len(chain[r]) < MaxH
  /\ \E x \in NextBatches(chain[r]) :
       /\ IsCert(x) /\ Rec(x) >= ended[r]
       /\ chain' = [chain EXCEPT ![r] = x]
  /\ UNCHANGED <<made, certs, ended, stopped, ends, reported, signed, early>>

(* The quorum ends the signers of all recoveries before n. *)
End ==
  /\ ends < MaxRec /\ ends' = ends + 1
  /\ UNCHANGED <<made, certs, chain, ended, stopped, reported, signed, early>>

(* A reader sees the end act, takes no more of the old signers, and reports its chain. *)
SeeEnd(r) ==
  /\ r \notin stopped /\ ended[r] < ends
  /\ ended' = [ended EXCEPT ![r] = ends]
  /\ reported' = reported \cup {chain[r]}
  /\ UNCHANGED <<made, certs, chain, stopped, ends, signed, early>>

(* An honest key signs a start: a certified head no lower than any reported, and signers that can sign. *)
SignStart(k, n) ==
  /\ n <= ends
  /\ OneStartEach => \A s \in signed[k] : s.n # n
  /\ \E head \in {x \in Heads : Rec(x) < n}, next \in Nexts :
       /\ TakesReports => \A x \in reported : Rec(x) < Rec(head) \/ (Rec(x) = Rec(head) /\ Len(x) <= Len(head)) \/ Rec(x) >= n
       /\ KeepsHead => \A s \in UNION {Started(m) : m \in 1..(n - 1)} : Prefix(s.head, head)
       /\ signed' = [signed EXCEPT ![k] = @ \cup {[n |-> n, head |-> head, next |-> next]}]
  /\ early' = IF \E s \in Starts : s.n = n THEN early ELSE [early EXCEPT ![n] = reported]
  /\ UNCHANGED <<made, certs, chain, ended, stopped, ends, reported>>

(* A reader meets the first batch of new signers whose head is not simply ahead of it: it goes back to
   the head by itself, or stops if that is further than Span. *)
Follow(r) ==
  /\ r \notin stopped
  /\ \E x \in certs \cup {y \in UNION {Next2(s.head) : s \in Starts} : IsCert(y)} :
       /\ Rec(x) > Rec(chain[r]) /\ Rec(x) >= ended[r] /\ Len(x) > 0 /\ Rec(Front(x)) < Rec(x)
       /\ IF Prefix(chain[r], Front(x)) \/ ~SpanHeld \/ Lost(chain[r], Front(x)) <= Span
          THEN chain' = [chain EXCEPT ![r] = x] /\ UNCHANGED stopped
          ELSE stopped' = stopped \cup {r} /\ UNCHANGED chain
       /\ ended' = [ended EXCEPT ![r] = Rec(x)]
  /\ UNCHANGED <<made, certs, ends, reported, signed, early>>

Next ==
  \/ \E f \in Facts, r \in Readers : Write(f, r)
  \/ Certify
  \/ \E r \in Readers : Settle(r) \/ SeeEnd(r) \/ Follow(r)
  \/ End
  \/ \E k \in Keys \ BadKeys, n \in Recs : SignStart(k, n)
Spec == Init /\ [][Next]_vars
Symmetry == Permutations(Readers) \cup Permutations(Keys \ BadKeys)

-----------------------------------------------------------------------------
\* No two readers hold different histories under one recovery number, if its signers are honest
Agreement == \A r, q \in Readers :
  (Rec(chain[r]) = Rec(chain[q]) /\ (Dishonest = {} \/ Rec(chain[r]) > 0))
    => Prefix(chain[r], chain[q]) \/ Prefix(chain[q], chain[r])
\* A number has at most one start act
OneStart == \A n \in Recs : Cardinality(Started(n)) <= 1
\* The chain is never handed to signers that cannot sign
NeverDead == \A r \in Readers : CanSign(Signers(chain[r]))
\* An honest recovery keeps every batch that was reported in time, if the old signers did not fork
ReportedStays == Dishonest = {} => \A n \in Recs : \A s \in Started(n) : \A x \in early[n] : Rec(x) < n => Prefix(x, s.head)
\* What an author had seen stands before its fact, unless a recovery gave it up
SeenBefore == \A r \in Readers : \A i \in 1..Len(chain[r]) :
  LET f == chain[r][i].f IN (f # "-" /\ chain[r][i].r = made[f].r) => Prefix(made[f].at, SubSeq(chain[r], 1, i - 1))
\* An act of the authority has effect only on what its author saw
NothingStale == \A r \in Readers : \A i \in 1..Len(chain[r]) :
  LET f == chain[r][i].f p == SubSeq(chain[r], 1, i - 1) IN
  (f # "-" /\ Entry(f) # "none" /\ State(SubSeq(chain[r], 1, i))[Entry(f)].by = f)
    => \/ chain[r][i].r > Rec(p) /\ Entry(f) = "signers"
       \/ made[f].saw[Entry(f)] = State(p)[Entry(f)].by
\* What is final stays, but for a recovery, and then at most Span is given up
FinalStays == [][\A r \in Readers : LET l == Lost(chain[r], chain'[r]) IN l = 0 \/ (Rec(chain'[r]) > Rec(chain[r]) /\ l <= Span)]_vars
\* What stood below the head of a recovery is never given up by a later one
HeadStays == [][\A r \in Readers : LET kept == Before(chain[r], Rec(chain[r]) - 1) IN Rec(chain[r]) > 0 => Prefix(kept, chain'[r])]_vars
===============================================================================
