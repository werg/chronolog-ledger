---- MODULE HeldUp ----
\* One voter in one place of a topic (docs/specs/10-MEMBER-CONSENSUS.md section 3, items 4 and 6). An honest entry Z has come. Somebody keeps sending others that would go
\* before it, each dated earlier than the last one: some that can be judged and may come there, some that nobody here can judge. When does the
\* voter name something? Each voter decides alone, so one is enough. Time goes in steps of about 0.2 s.
EXTENDS Naturals, FiniteSets
CONSTANTS End, Wait, Unknown,
  Anew,       \* each entry that can't be judged is waited for from when it came; otherwise all of them once
  FromFirst,  \* that one wait counts from when the entry came that would be named now; otherwise from the first that could be
  ByArrival   \* an entry is named `Wait` after it came; otherwise `Wait` after its date
VARIABLES now, judged, unjudged, named      \* when the others came. Z came at 0, dated 0
vars == <<now, judged, unjudged, named>>
Init == now = 0 /\ judged = {} /\ unjudged = {} /\ named = FALSE
Newest(s) == CHOOSE x \in s : \A y \in s : y <= x
Min(a, b) == IF a <= b THEN a ELSE b
Max(a, b) == IF a >= b THEN a ELSE b
\* The one to be named is the last that came of those that can be judged, as it is dated earliest. All dates are at most that of Z.
Came == IF judged = {} THEN 0 ELSE Newest(judged)
Due == IF ByArrival THEN Came + Wait ELSE Wait
Held == IF unjudged = {} THEN 0
        ELSE LET last == Newest(unjudged) + Unknown IN IF Anew THEN last ELSE Min((IF FromFirst THEN Came ELSE 0) + Unknown, last)
Send(which) == ~named /\ \/ which = "judged" /\ judged' = judged \cup {now} /\ UNCHANGED unjudged
                         \/ which = "unjudged" /\ unjudged' = unjudged \cup {now} /\ UNCHANGED judged
               /\ UNCHANGED <<now, named>>
Name == ~named /\ now >= Max(Due, Held) /\ named' = TRUE /\ UNCHANGED <<now, judged, unjudged>>
\* Time goes on only when the voter has done what is due
Tick == now < End /\ (named \/ now < Max(Due, Held)) /\ now' = now + 1 /\ UNCHANGED <<judged, unjudged, named>>
Next == Name \/ Tick \/ \E w \in {"judged", "unjudged"} : Send(w)
NamedInTime == now > Max(Wait, Unknown) => named
\* An entry that is dated before Z and comes within `Wait` is not passed by
NotTooEarly == named => now >= Wait
====
