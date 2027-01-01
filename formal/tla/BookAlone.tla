---- MODULE BookAlone ----
\* A vault that goes by the money book alone (docs/specs/28-WHAT-IS-LEFT-TO-BUILD.md §3, 07-DISPUTES.md §8).
\*
\* The vault took in one coin of Ann's and one of a thief's. Away, all who sign work with the thief: they write the rules, they say anything, they say nothing, and they show a state only
\* when they like. What binds them is the book, and that Ann or somebody for her asks at home about what doesn't follow by it. So a post that stands is true of SOME steps that the book
\* takes, in an order and with dates that they chose. That a false one is struck is proved of the Rust (`dispute`).
\*
\* The one thing that can take Ann's coin from her away is another program in the contract where it lies, and that has to have stood announced for its whole notice. Ann looks after her
\* money: she asks for her exit once an announcement stands at home, and when nothing has stood for `Patience` she also begins to close the vault.
EXTENDS Integers

CONSTANTS
  Ask,       \* from a post to when it stands, with its questions
  Include,   \* how soon a request has to be dealt with, and how old a state may be when it is posted
  Wait,      \* how long a vault waits before it is closed
  Notice,    \* how long a change of a contract's program stands announced
  Patience,  \* how long Ann waits while nothing stands
  End,       \* when the model ends
  Fault      \* "none", or the rule that is left out

None == -1
VARIABLES
  now,
  tip,      \* the state that stands at home: whose claims (a, t), exits (oa, ot), since when it has stood announced, whether it holds, its last step, and up to when it has everything
  pend,     \* a post that will stand, and when it was made
  stood,    \* when one last stood
  want,     \* since when Ann's exit has been asked for at home
  hard,     \* the rules over there refuse for good what was asked for
  gave,     \* Ann signed her coin away to the thief over there. They can use that whenever they like
  seen,     \* the last state that the vault was shown
  closing,  \* since when the vault has been closing
  paid,     \* how often the vault paid Ann
  marks     \* what it has a mark for: her exit, and that she left

vars == <<now, tip, pend, stood, want, hard, gave, seen, closing, paid, marks>>
Nobody == [st |-> None, at |-> None]

Init ==
  /\ now = 0 /\ tip = [a |-> 1, t |-> 1, oa |-> 0, ot |-> 0, told |-> None, bad |-> FALSE, last |-> 0, through |-> 0]
  /\ pend = <<>> /\ stood = 0 /\ want = None /\ hard = FALSE /\ gave \in BOOLEAN
  /\ seen = tip /\ closing = None /\ paid = 0 /\ marks = {}

Dates == 0..End
\* The steps of a claim are dated from here on: a state has everything that is dated up to its time
From == IF Fault = "backdates" THEN tip.last + 1 ELSE tip.through + 1

\* What the book lets become of the coins: the thief leaves, Ann leaves if she signed that, hers goes to the thief if she signed that or if the program of her contract is another
Coins(bad) ==
  LET lost == tip.a = 1 /\ (bad \/ gave)
      mine == {<<tip.a, tip.oa>>} \cup (IF tip.a = 1 /\ want # None THEN {<<0, 1>>} ELSE {}) \cup (IF lost THEN {<<0, 0>>} ELSE {})
  IN {[a |-> m[1], oa |-> m[2], t |-> u, ot |-> 2 - m[1] - m[2] - u] : m \in mine, u \in 0..2}
\* What has left stays so, and the thief leaves with all that is the thief's or with nothing
Takes(c) == c.ot >= tip.ot /\ (c.t = 0 \/ c.ot = tip.ot)

\* All that the signers can post now and have stand
Posts ==
  {st \in UNION {
      {[a |-> c.a, t |-> c.t, oa |-> c.oa, ot |-> c.ot, told |-> told, bad |-> bad, last |-> last, through |-> through] : c \in Coins(bad)} :
        told \in {None} \cup Dates, bad \in BOOLEAN, last \in (IF Fault = "backdates" THEN {tip.last, now} ELSE {0}), through \in (IF now < Include THEN 0 ELSE now - Include)..now} :
    /\ st.through >= tip.through
    /\ Takes(st)
    \* An announcement stays, or is made by a step of this claim
    /\ IF tip.told # None THEN st.told = tip.told ELSE (st.told = None \/ st.told \in From..st.through)
    /\ tip.bad => st.bad
    /\ (st.bad /\ ~tip.bad) => (Fault = "atonce" \/ (st.told # None /\ st.through >= st.told + Notice))
    /\ LET same == <<st.a, st.t, st.oa, st.ot, st.told, st.bad>> = <<tip.a, tip.t, tip.oa, tip.ot, tip.told, tip.bad>>
       IN st.last = (IF Fault # "backdates" THEN 0 ELSE IF same THEN tip.last ELSE now)
    \* What was asked for is carried out, or the book says no to it: the coin isn't there
    /\ (want # None /\ now - want >= Include /\ Fault # "saysno") => st.a = 0}
\* If nobody has to show the steps, any state stands
Lies == {[tip EXCEPT !.a = 0, !.t = 2 - tip.ot - tip.oa + 1, !.through = now]}

Post ==
  /\ pend = <<>>
  /\ \E st \in Posts \cup (IF Fault = "hidden" THEN Lies ELSE {}) : pend' = <<[st |-> st, at |-> now]>>
  /\ UNCHANGED <<now, tip, stood, want, hard, gave, seen, closing, paid, marks>>
Closed == closing # None /\ now - closing >= Wait
\* Somebody shows it to the vault at once. One from after closing began opens it again. A vault that is closed stays so, and goes by the last state that it was shown
Stand ==
  /\ pend # <<>> /\ now - pend[1].at >= Ask
  /\ tip' = pend[1].st /\ pend' = <<>> /\ stood' = now
  /\ IF Closed THEN UNCHANGED <<seen, closing>> ELSE seen' = tip' /\ closing' = (IF closing # None /\ tip'.through >= closing THEN None ELSE closing)
  /\ UNCHANGED <<now, want, hard, gave, paid, marks>>

\* What home takes as a request an honest ledger can carry out whenever it likes
Request ==
  /\ want = None /\ want' = now /\ hard' \in (IF Fault = "anyrequest" THEN BOOLEAN ELSE {FALSE})
  /\ UNCHANGED <<now, tip, pend, stood, gave, seen, closing, paid, marks>>
Begin == closing = None /\ closing' = now /\ UNCHANGED <<now, tip, pend, stood, want, hard, gave, seen, paid, marks>>
\* By which state the vault pays. As long as it isn't closed that is the one that stands
Basis == IF Fault = "twostates" THEN {seen, tip} ELSE {seen}
PayAnn ==
  /\ \E s \in Basis : s.oa = 1
  /\ ("exit" \notin marks \/ (Fault = "unmarked" /\ paid < 2))
  /\ paid' = paid + 1 /\ marks' = marks \cup {"exit"}
  /\ UNCHANGED <<now, tip, pend, stood, want, hard, gave, seen, closing>>
LeaveAnn ==
  /\ Closed /\ "ann" \notin marks /\ \E s \in Basis : s.a = 1
  /\ paid' = paid + 1 /\ marks' = marks \cup {"ann"}
  /\ UNCHANGED <<now, tip, pend, stood, want, hard, gave, seen, closing>>
\* The thief has been paid all that could be had so far: every exit that the vault was shown, and what was left once it closed
Thiefs == seen.ot + (IF Closed THEN seen.t ELSE 0)

\* Time stands still for Ann, who does at once what she can: she asks, closes, is paid and leaves
Hers ==
  \/ pend # <<>> /\ now - pend[1].at >= Ask
  \/ want = None /\ (tip.told # None \/ now - stood >= Patience)
  \/ closing = None /\ now - stood >= Patience /\ paid = 0
  \/ paid = 0 /\ (\E s \in Basis : s.oa = 1 \/ (Closed /\ s.a = 1))
Tick == now < End /\ ~Hers /\ now' = now + 1 /\ UNCHANGED <<tip, pend, stood, want, hard, gave, seen, closing, paid, marks>>

Next == Post \/ Stand \/ Request \/ Begin \/ PayAnn \/ LeaveAnn \/ Tick
Spec == Init /\ [][Next]_vars

\* The vault pays no more than it took in, and nobody twice
Solvent == paid + Thiefs <= 2
Once == paid <= 1
\* As long as she signed her coin to nobody it is hers: she was paid, or a state that she can still go by has it
NotRobbed == ~gave /\ paid = 0 => seen.a + seen.oa = 1
\* Once she asked she is paid, or was shown that the book refuses it since she gave it away
InTime == want # None /\ now - want >= Include + Patience + 2 * Wait => paid = 1 \/ gave
\* Whatever is asked for, an honest ledger has something to post, so nobody can close the vault for all others
CanGoOn == ~(hard /\ want # None /\ now - want >= Include /\ tip.a = 1)
====
