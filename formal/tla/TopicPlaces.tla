---- MODULE TopicPlaces ----
\* Bounded model of the one decision of a member-run ledger: what comes next in the history of each topic (docs/specs/10-MEMBER-CONSENSUS.md section 3).
\*
\* A place is a topic and its history so far. Each signer names one entry there, once (the first exchange of Bosco, by Song and van Renesse).
\* An entry is final in the place for whoever holds more than (n + 3 L) / 2 votes for it, at any time. Otherwise the same signers settle
\* the place with an agreement that never comes to two results, however late messages are (Malachite). A proposal there carries the first
\* votes of exactly n - L signers, and these say what it must be: an entry with more than half of them, or else the earliest one named that
\* can come next in the place. What is settled is final too.
\*
\* An entry counts once it is final in every topic it writes, and is out as soon as one of these has gone past its date without it. A
\* closing is an entry that writes every topic.
\*
\* Entries are numbers in the order of their dates, and histories go up, so a history is the set of what is in it. Votes reach everybody at
\* any time and in any order, or never. A liar names whatever suits it, to everybody something else and at any time, also long after a
\* place is settled. So `May` is what some reader could hold to be final, and each reader's history is a chain of such places. Malachite is
\* modelled by what it promises.
\*
\* A change of who may write goes before other entries, a strong one before a weak one, and only then the date decides. An entry can be dated
\* ahead. A signer names it only when its own clock allows it, and in the second part it counts an entry among those named only then, unless
\* it has more than half. No clock is modelled: each signer allows an entry of `Ahead` at some time of its own, or never if it is not in `Comes`.
\* So clocks may differ by anything.
\*
\* An entry may also add to topics it does not write, such as a row that tells somebody to pay something out. It has no place there. Whoever
\* reads the final state may act on the row, so it must not show before the entry is final in every topic it writes.

EXTENDS Naturals, FiniteSets, TLC

CONSTANTS
  Honest, LiarCount,
  Topics, Entries, Writes,
  Strength,    \* entry -> 0, or as a change of who may write: 1 with one key, 2 with two
  Unjudged,    \* entries of which no honest signer can say whether they may come there
  Ahead, Comes, \* entries dated ahead, and those of them whose time comes while anybody looks
  Fitting,     \* only an entry that can come next is proposed, and a vote for another counts as one for none
  Evidence,    \* a proposal needs the votes; otherwise any entry that fits is good
  Earliest,    \* without more than half for one, it is the first of those named; otherwise the proposer's choice
  ChangesFirst, \* what "the first" means: a change before other entries; otherwise the date alone
  AsksClock,   \* an entry that a signer's clock does not allow yet is not among those named
  HalfAsksToo, \* the same for an entry with more than half
  ShownWhole,  \* an added row shows once its entry is final in all topics it writes; otherwise in one of them
  Own,         \* entry -> the topic of its signer, or "none": it comes next in the others only once it is final there
  Held,        \* entries that every honest signer holds before the time of any closing
  LeavesOut,   \* a closing gets no vote in a topic while an entry held for it, and judged, is not decided in its own topic
  AnyHolds     \* fault: also while one is held that nobody can judge

None == 0
Silent == 99
Voices == Cardinality(Honest) + LiarCount
Enough == (Voices + 3 * LiarCount) \div 2 + 1

Of(t) == {e \in Entries : t \in Writes[e]}
Last(h) == IF h = {} THEN 0 ELSE CHOOSE e \in h : \A f \in h : f <= e
Places == UNION {{<<t, h>> : h \in SUBSET Of(t)} : t \in Topics}
CanFollow(p, e) == e \in Of(p[1]) /\ e > Last(p[2])

VARIABLES
  named,     \* place -> honest signer -> the entry it names, or Silent while it has not voted
  settled,   \* place -> what the second part settled, or None
  allowed    \* entry of `Ahead` -> the honest signers whose clock allows it
vars == <<named, settled, allowed>>

Init ==
  /\ named = [p \in Places |-> [s \in Honest |-> Silent]] /\ settled = [p \in Places |-> None]
  /\ allowed = [e \in Ahead |-> {}]

First(e, f) == Strength[e] > Strength[f] \/ (Strength[e] = Strength[f] /\ e <= f)
Closing(e) == Writes[e] = Topics /\ Own[e] = "none"
Allows(s, e) == e \in Ahead => s \in allowed[e]
Pass(s, e) == e \in Comes /\ s \notin allowed[e] /\ allowed' = [allowed EXCEPT ![e] = @ \cup {s}] /\ UNCHANGED <<named, settled>>

For(p, who, e) == Cardinality({s \in who : named[p][s] = e})
May(p, e) == settled[p] = e \/ For(p, Honest, e) + LiarCount >= Enough

RECURSIVE Grown(_, _)
Grown(t, hs) ==
  LET more == {g \cup {e} : g \in hs, e \in Entries}
      right == hs \cup {h \in more : \E g \in hs, e \in Entries : e \notin g /\ h = g \cup {e} /\ May(<<t, g>>, e)}
  IN IF right = hs THEN hs ELSE Grown(t, right)
Histories(t) == Grown(t, {{}})

\* In its signer's topic: final for somebody, or passed over
Paid(e) == \E h \in Histories(Own[e]) : e \in h
Passed(e) == \E h \in Histories(Own[e]) : e \notin h /\ Last(h) > e
Foreign(t, e) == Own[e] \notin {"none", t}
Open(t, e) == Foreign(t, e) /\ ~Paid(e) /\ ~Passed(e)
Fits(p, e) == CanFollow(p, e) /\ (Foreign(p[1], e) => ~Passed(e))
\* A held entry keeps a closing from a vote until it is passed over in its own topic. A signer names the earliest it holds, so also in that topic.
Keeps(p, z) == \E f \in Held : f < z /\ Fits(p, f) /\ (f \in Unjudged => AnyHolds) /\ (LeavesOut \/ ~Open(p[1], f))

\* Which entries an honest signer holds is open, so it may name any that can come next. It may do so after the place is settled.
Name(p, s) ==
  /\ named[p][s] = Silent /\ p[2] \in Histories(p[1])
  /\ \E e \in {f \in Entries : Fits(p, f) /\ Allows(s, f) /\ f \notin Unjudged /\ ~Open(p[1], f) /\ (Closing(f) => ~Keeps(p, f))} : named' = [named EXCEPT ![p][s] = e]
  /\ UNCHANGED <<settled, allowed>>

\* Votes of exactly `Voices - LiarCount` signers. `lies`: how many of them are liars' votes for each entry, or for none.
Shown(p, who, lies) ==
  /\ who \subseteq {s \in Honest : named[p][s] # Silent}
  /\ LET sum[es \in SUBSET (Entries \cup {None})] == IF es = {} THEN 0 ELSE LET e == CHOOSE x \in es : TRUE IN lies[e] + sum[es \ {e}]
         liars == sum[Entries \cup {None}]
     IN liars <= LiarCount /\ Cardinality(who) + liars = Voices - LiarCount
\* Whether `e` is good to propose with these votes for a signer that does not allow the entries `not` yet.
Good(p, who, lies, e, not) ==
  LET counts(f) == For(p, who, f) + lies[f]
      half(f) == 2 * counts(f) > Voices - LiarCount /\ (HalfAsksToo => f \notin not)
      named_ == {f \in Entries : counts(f) > 0 /\ (Fitting => Fits(p, f)) /\ (AsksClock => f \notin not)}
      follows(f) == Fitting => Fits(p, f)
      unsure == Unjudged \cup {f \in Entries : Open(p[1], f)}
  IN /\ \A f \in Entries \ {e} : follows(f) => ~half(f)
     /\ half(e) \/ \A f \in unsure : follows(f) => counts(f) = 0                  \* else nobody can say which goes first
     /\ e \notin unsure
     /\ (Earliest /\ ~half(e)) => e \in named_ /\ \A f \in named_ : IF ChangesFirst THEN First(e, f) ELSE e <= f
Lies == [Entries \cup {None} -> 0..LiarCount]

\* More than (n + L) / 2 have to accept a proposal. Each asks its own clock, some of them earlier than others: so any entries may still have been
\* ahead for it that are not for all signers from the start.
Accepts == (Voices + LiarCount) \div 2 + 1 - LiarCount
CanSettle(p, e) ==
  /\ settled[p] = None /\ p[2] \in Histories(p[1])
  /\ Fitting => CanFollow(p, e)
  /\ Evidence => \E who \in SUBSET Honest, lies \in Lies : Shown(p, who, lies) /\
       Cardinality({s \in Honest : \E early \in SUBSET Ahead : (\A f \in Ahead : ~Allows(s, f) => f \in early) /\ Good(p, who, lies, e, early)}) >= Accepts
Settle(p, e) ==
  /\ CanSettle(p, e)
  /\ settled' = [settled EXCEPT ![p] = e]
  /\ UNCHANGED <<named, allowed>>

Next ==
  \/ \E p \in Places : (\E s \in Honest : Name(p, s)) \/ \E e \in Entries : Settle(p, e)
  \/ \E s \in Honest, e \in Ahead : Pass(s, e)

\* ---- Invariants ----

\* 1. In a place at most one entry can be final, whoever looks and whenever, and it is one that can come next there. So late votes change
\*    nothing, and the order of the dates is one serial order that fits every topic's history.
OneNext == \A p \in Places : p[2] \in Histories(p[1]) =>
  /\ Cardinality({e \in Entries : May(p, e)}) <= 1
  /\ \A e \in Entries : May(p, e) => CanFollow(p, e)

\* 2. Of the histories that readers can hold of a topic, one is always the beginning of the other.
OneHistory == \A t \in Topics : \A g, h \in Histories(t) : g \subseteq h \/ h \subseteq g

\* 3. No entry counts for one reader and is out for another, in whatever topics each of them looked.
In(e) == \A t \in Writes[e] : \E h \in Histories(t) : e \in h
Out(e) == \E t \in Writes[e] : \E h \in Histories(t) : e \notin h /\ Last(h) > e
NeverBoth == \A e \in Entries : ~(In(e) /\ Out(e))

\* A topic is closed up to z once z or anything dated after it is final there.
ClosedIn(t, h, z) == h \in Histories(t) /\ Last(h) >= z

\* 4. Whoever sees every topic closed up to a time knows of each entry dated before it whether it counts.
ClosingDecides ==
  \A z \in Entries : Writes[z] = Topics =>
    \A h \in [Topics -> UNION {Histories(t) : t \in Topics}] :
      (\A t \in Topics : ClosedIn(t, h[t], z)) =>
        \A e \in Entries : e < z => (\A t \in Writes[e] : e \in h[t]) \/ (\E t \in Writes[e] : e \notin h[t] /\ Last(h[t]) > e)

\* 4b. A root with a cut: the rows in the state of whoever has every topic closed up to a time. Each comes from an entry that is in, never from one that is out
\*     for anybody, and all of them have the same rows. Signers sign such a root from their own state. With liars alone it has too few.
Rows(z, h) == {e \in Entries : e < z /\ IF ShownWhole THEN \A t \in Writes[e] : e \in h[t] ELSE \E t \in Writes[e] : e \in h[t]}
Closed(z) == {h \in [Topics -> UNION {Histories(t) : t \in Topics}] : \A t \in Topics : ClosedIn(t, h[t], z)}
RowsUnderACut == \A z \in Entries : Writes[z] = Topics => \A h, g \in Closed(z) :
  Rows(z, h) = Rows(z, g) /\ \A e \in Rows(z, h) : In(e) /\ ~Out(e)

\* 5. Whichever votes a proposer holds, as soon as they are enough, the clocks agree and all named can be judged, some entry is good to propose. With
\*    one that can't be, there is none, but the votes of the honest signers alone are enough too. So no place stands still while the second part
\*    gets on, which takes more than two thirds of the signers and messages that arrive in the end.
ClocksAgree == \A e \in Ahead : allowed[e] \in {{}, Honest}
NotYet == {e \in Ahead : allowed[e] = {}}
GetsOn == ClocksAgree => \A p \in Places : p[2] \in Histories(p[1]) /\ (\E e \in Entries : CanFollow(p, e)) =>
  \A who \in SUBSET Honest, lies \in Lies : Shown(p, who, lies) /\ (\A f \in Unjudged : lies[f] = 0) =>
    \E e \in Entries : CanFollow(p, e) /\ Good(p, who, lies, e, NotYet)

\* 6. An entry, such as a closing, is settled before others that go first, are in time and that more than `LiarCount` honest signers named, only if
\*    it has more than half of the votes that its proposer shows. So whoever proposes has no choice, and no change waits behind other entries.
NotPushedOut == \A p \in Places, e \in Entries : CanSettle(p, e) =>
  \/ Cardinality({s \in Honest : named[p][s] \in Entries \ (Ahead \cup {e}) /\ First(named[p][s], e)}) <= LiarCount
  \/ 2 * (For(p, Honest, e) + LiarCount) > Voices - LiarCount

\* 7. Where all honest signers name the same, their votes are enough without the second part (needs n > 5 L).
OneRound == \A p \in Places, e \in Entries : For(p, Honest, e) = Cardinality(Honest) => Cardinality(Honest) >= Enough

\* 8. An entry for which no honest signer's time has come is final nowhere. So a change dated a year ahead puts nothing out.
NotBeforeItsTime == \A p \in Places, e \in Ahead : p[2] \in Histories(p[1]) /\ May(p, e) => allowed[e] # {}

\* What nobody can judge is final nowhere, and holds nothing up in the second part (GetsOn). How long it holds up a vote is in HeldUp.tla.
OnlyJudged == \A p \in Places, e \in Unjudged : p[2] \in Histories(p[1]) => ~May(p, e)

\* 9. Nobody acts on a row of an entry that is out in the end.
Shows(e) == IF ShownWhole THEN In(e) ELSE \E t \in Writes[e] : \E h \in Histories(t) : e \in h
NobodyPaysForNothing == \A e \in Entries : ~(Shows(e) /\ Out(e))

\* 10. A payment that all honest signers hold before the closing's time is out only if it is passed over in its signer's topic.
NotOvertaken == \A e \in Held \ Unjudged : Out(e) => Passed(e)

\* 11. When nothing more can happen, though no liar has said anything, every closing is final in every topic. So nobody holds one up.
Still == ~\E p \in Places : (\E s \in Honest, e \in Entries : named[p][s] = Silent /\ p[2] \in Histories(p[1]) /\ Fits(p, e) /\ Allows(s, e)
    /\ e \notin Unjudged /\ ~Open(p[1], e) /\ (Closing(e) => ~Keeps(p, e))) \/ \E e \in Entries : CanSettle(p, e)
ClosesInTheEnd == Still => \A z \in Entries : Closing(z) => \A t \in Topics : \E h \in Histories(t) : z \in h

NoOwn == [e \in Entries |-> "none"]
FirstOwn == [e \in Entries |-> IF e = Cardinality(Entries) THEN "none" ELSE "A"]
WOne == (1 :> {"A"}) @@ (2 :> {"A"}) @@ (3 :> {"A"})
WTwo == (1 :> {"A", "B"}) @@ (2 :> {"A"}) @@ (3 :> {"A", "B"})
WThree == (1 :> {"A", "B"}) @@ (2 :> {"A", "B"}) @@ (3 :> {"A", "B"})
WBoth == (1 :> {"A", "B"}) @@ (2 :> {"A", "B"})
None3 == (1 :> 0) @@ (2 :> 0) @@ (3 :> 0)
None2 == (1 :> 0) @@ (2 :> 0)
ThirdStrong == (1 :> 0) @@ (2 :> 0) @@ (3 :> 2)
SecondStrong == (1 :> 0) @@ (2 :> 2)
Mixed == (1 :> 0) @@ (2 :> 1) @@ (3 :> 2)
Same == Permutations(Honest)
====
