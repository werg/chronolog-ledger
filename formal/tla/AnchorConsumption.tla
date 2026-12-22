------------------------- MODULE AnchorConsumption -------------------------
\* Bounded model of ledger replicas consuming Chronolog anchor finality with a
\* weighted committee (CR-7 committeePolicy; Chronolog main's model is
\* specs/tla/AnchorFinality.tla, whose shape this follows). Facts carry author
\* times. Each signer keeps a hash chain of anchor statements; a statement lists
\* facts. A signer's vote on a fact is fixed by its chain and never changes once
\* cast: accept if listed no later than its first statement dated >= at + Slack
\* (its deadline), veto if not listed by then. The roster is one signer Big of
\* weight 4 and the signers Small of weight 1 (Weight = [4,1,1,1], W = 7). A
\* replica accepts a fact once the accepting weight reaches Q and refuses it once
\* the vetoing weight reaches RefuseAt. Chronolog's cut FT is the last time t
\* such that every u <= t is sealed (RefuseAt weight has a statement dated
\* >= u + Slack) and complete (every fact at or before u is decided, or unlisted
\* and not held, and every listed fact is held), so it stops before the first
\* undecided fact. Each replica folds ("executes") the final prefix: the accepted
\* facts at or before its ledger cut, in authored order (authorTime, factId).
\*
\* Byzantine signers (Byz \subseteq Small, total weight <= F) equivocate: each
\* keeps one fork per replica, may backdate (any atMs not below its last one)
\* and list any fact id, created or not. Replica r is shown fork r and never the
\* other, so the equivocation is never detected (the worst case for agreement).
\* Honest signers have one chain (stored identically under every fork), stamp
\* statements with real time and list every fact injected so far; a fact that
\* reaches signers at different times is a fact injected between their
\* statements, possibly after its window closed (backdating). Each replica
\* receives facts and the next statement of a chain in its own order, and folds
\* after each delivery.
\*
\* Chronolog's FT (decideDomain in log-anchors.ts; `Listed => held` in
\* AnchorFinality.tla) is NOT monotone: a listing of an id the replica does not
\* hold blocks the cut even when that fact is already refused, so a late
\* minority listing (honest or Byzantine) moves FT back until the replica
\* fetches the fact. The ledger ratchets: its cut is max(last cut, FT). That is
\* sound because every fact at or before a cut FT once reached is decided and
\* decisions never change (CutDecided, DecisionsStable). Ratchet = FALSE folds
\* through the raw FT instead.
\*
\* Two quorums of a decision meet in an honest signer iff Q + RefuseAt > W + F.
\* Under the fault bound 2Q > W + F the smallest safe threshold is
\*   RefuseAt = W - Q + F + 1   ("refuse once vetoing weight > W - q + f"),
\* which is <= Q. With F = 0 it is the CR-7 rule "refuse once vetoing weight
\* > W - q". With F > 0 that rule is NOT safe: an honest split (Big accepts, the
\* honest small signers veto) plus one equivocating small signer gives one
\* replica accepting weight >= Q and another vetoing weight > W - Q.
\*
\* Configurations (two replicas, Q = 5, MaxStmts = 1, Ratchet = TRUE unless
\* noted; SYMMETRY over the honest small signers and over the replicas):
\*   AnchorConsumption.cfg         Byz = {s4}, F = 1, RefuseAt = 4 (= W-Q+F+1),
\*                                 one fact, Slack = 1, Tmax = 2. Passes.
\*   AnchorConsumption-honest.cfg  Byz = {}, F = 0, RefuseAt = 3 (the CR-7 rule),
\*                                 two facts with fact 2 authored first (AT =
\*                                 [2, 1], so time orders before id), Slack = 0,
\*                                 Tmax = 2. Passes. (Slack = 0: a statement dated
\*                                 >= at is the deadline and may still list the
\*                                 fact; Slack = 1 with Tmax = 3 is too large here.)
\*   AnchorConsumption-mutant.cfg  as AnchorConsumption.cfg with RefuseAt = 3: the
\*                                 CR-7 rule under equivocation (Q + RefuseAt =
\*                                 W + F). Must FAIL: FullViewAgreement at depth
\*                                 10 (checked alone, DecisionAgreement fails
\*                                 too: one replica accepts, the other refuses).
\*   AnchorConsumption-rawcut.cfg  as AnchorConsumption-honest.cfg with Ratchet =
\*                                 FALSE. Must FAIL: CutMonotone.
\* VetoByMember = TRUE counts vetoes (for refusal and sealing) per member
\* instead of by weight. With positive integer weights a member count never
\* exceeds the weight, so at the same threshold it only refuses less: it can
\* stall the cut (Big alone can no longer refuse) but cannot split a decision.
\* AnchorConsumption-member.cfg records that it passes the safety invariants;
\* it is a liveness mutation, not a safety one.
EXTENDS Naturals, Sequences, FiniteSets, TLC

CONSTANTS
  Big, Small,    \* The roster: Big has weight 4, each of Small weight 1
  Byz,           \* Equivocating signers
  F,             \* Fault bound (weight)
  Q,             \* Accept once accepting weight >= Q
  RefuseAt,      \* Refuse once vetoing weight >= RefuseAt
  VetoByMember,  \* Mutation: count vetoes per member, not by weight
  Ratchet,       \* The ledger never folds through a cut below its last one
  Replicas,      \* Ledger replicas; Byzantine fork r is shown to replica r
  NFacts, AT1,   \* Facts 1..NFacts; fact 1 is authored at AT1, the others at 1
  Tmax, Slack, MaxStmts

Signers == {Big} \cup Small
Weight(s) == IF s = Big THEN 4 ELSE 1
SumW(S) == Cardinality(S) + (IF Big \in S THEN 3 ELSE 0)   \* the sum of Weight over S
W == SumW(Signers)
\* The weight a set of vetoing (or sealing) signers counts for
VetoW(S) == IF VetoByMember THEN Cardinality(S) ELSE SumW(S)

Facts == 1..NFacts
AT == [f \in Facts |-> IF f = 1 THEN AT1 ELSE 1]
Before(f, g) == AT[f] < AT[g] \/ (AT[f] = AT[g] /\ f < g)
Votes == {"none", "accept", "veto"}

ASSUME /\ Cardinality(Small) = 3 /\ Big \notin Small
       /\ Byz \subseteq Small /\ SumW(Byz) <= F

\* Honest small signers are interchangeable, and so are replicas (with their forks)
Symmetry == Permutations(Small \ Byz) \cup Permutations(Replicas)

VARIABLES
  now,      \* Real time (no replica reads it; honest signers stamp statements with it)
  created,  \* Facts injected so far
  nstmt,    \* Statements on each fork of each signer
  stmtAt,   \* The atMs of each fork's i-th statement
  vote,     \* Each fork's vote on each fact, as its chain fixes it
  vidx,     \* The statement that cast it (0: none)
  held,     \* Facts each replica holds
  seen,     \* How many statements of its fork of each chain each replica holds (a prefix)
  cut,      \* Each replica's ledger cut: the final time its last fold used
  exec      \* Each replica's executed ledger: the fact ids its folds applied, in order

vars == <<now, created, nstmt, stmtAt, vote, vidx, held, seen, cut, exec>>
chainVars == <<nstmt, stmtAt, vote, vidx>>

Init ==
  /\ now = 1
  /\ created = {}
  /\ nstmt = [s \in Signers |-> [k \in Replicas |-> 0]]
  /\ stmtAt = [s \in Signers |-> [k \in Replicas |-> [i \in 1..MaxStmts |-> 0]]]
  /\ vote = [s \in Signers |-> [k \in Replicas |-> [f \in Facts |-> "none"]]]
  /\ vidx = [s \in Signers |-> [k \in Replicas |-> [f \in Facts |-> 0]]]
  /\ held = [r \in Replicas |-> {}]
  /\ seen = [r \in Replicas |-> [s \in Signers |-> 0]]
  /\ cut = [r \in Replicas |-> 0]
  /\ exec = [r \in Replicas |-> <<>>]

Last(s, k) == IF nstmt[s][k] = 0 THEN 0 ELSE stmtAt[s][k][nstmt[s][k]]

Tick ==
  /\ now < Tmax
  /\ now' = now + 1
  /\ UNCHANGED <<created, chainVars, held, seen, cut, exec>>

\* An author injects a fact, possibly long after its author time
Inject(f) ==
  /\ f \notin created
  /\ AT[f] <= now
  /\ created' = created \cup {f}
  /\ UNCHANGED <<now, chainVars, held, seen, cut, exec>>

\* The next vote of fork k of s after a statement dated `at` listing L
NewVote(s, k, at, L, f) ==
  IF vote[s][k][f] # "none" THEN vote[s][k][f]
  ELSE IF f \in L THEN (IF Last(s, k) >= AT[f] + Slack THEN "veto" ELSE "accept")
  ELSE IF at >= AT[f] + Slack THEN "veto"
  ELSE "none"

\* Append a statement dated `at` listing L to the forks K of signer s. The votes
\* it fixes follow the anchor rule; earlier votes never change.
Append1(s, K, at, L) ==
  /\ \A k \in K : nstmt[s][k] < MaxStmts /\ Last(s, k) <= at
  /\ nstmt' = [nstmt EXCEPT ![s] = [k \in Replicas |-> IF k \in K THEN nstmt[s][k] + 1 ELSE nstmt[s][k]]]
  /\ stmtAt' = [stmtAt EXCEPT ![s] = [k \in Replicas |->
       IF k \in K THEN [stmtAt[s][k] EXCEPT ![nstmt[s][k] + 1] = at] ELSE stmtAt[s][k]]]
  /\ vote' = [vote EXCEPT ![s] = [k \in Replicas |->
       IF k \in K THEN [f \in Facts |-> NewVote(s, k, at, L, f)] ELSE vote[s][k]]]
  /\ vidx' = [vidx EXCEPT ![s] = [k \in Replicas |->
       IF k \in K THEN [f \in Facts |->
         IF vote[s][k][f] = "none" /\ NewVote(s, k, at, L, f) # "none" THEN nstmt[s][k] + 1 ELSE vidx[s][k][f]]
       ELSE vidx[s][k]]]
  /\ UNCHANGED <<now, created, held, seen, cut, exec>>

\* An honest signer signs one chain (every fork the same) at real time, listing every injected fact
SignHonest(s) == s \notin Byz /\ Append1(s, Replicas, now, created)
\* A Byzantine signer extends one fork with any date and any listed ids
SignByz(s, k, at, L) == s \in Byz /\ Append1(s, {k}, at, L)

\* ---- What replica r can tell from what it holds ----
VoteSeen(r, s, f) == IF vidx[s][r][f] # 0 /\ vidx[s][r][f] <= seen[r][s] THEN vote[s][r][f] ELSE "none"
LastSeen(r, s) == IF seen[r][s] = 0 THEN 0 ELSE stmtAt[s][r][seen[r][s]]
Accepted(r, f) == SumW({s \in Signers : VoteSeen(r, s, f) = "accept"}) >= Q
Refused(r, f) == VetoW({s \in Signers : VoteSeen(r, s, f) = "veto"}) >= RefuseAt
Decided(r, f) == Accepted(r, f) \/ Refused(r, f)
Listed(r, f) == \E s \in Signers : VoteSeen(r, s, f) = "accept"
Sealed(r, t) == VetoW({s \in Signers : LastSeen(r, s) >= t + Slack}) >= RefuseAt
Complete(r, t) == \A f \in Facts : AT[f] <= t =>
  /\ (Decided(r, f) \/ (~Listed(r, f) /\ f \notin held[r]))
  /\ (Listed(r, f) => f \in held[r])
\* Chronolog's final cut (0: none): the times are final from 1 on without a gap
RECURSIVE FTFrom(_, _)
FTFrom(r, t) == IF t < Tmax /\ Sealed(r, t + 1) /\ Complete(r, t + 1) THEN FTFrom(r, t + 1) ELSE t
FT(r) == FTFrom(r, 0)

RECURSIVE AuthoredSeq(_)
AuthoredSeq(S) == IF S = {} THEN <<>>
              ELSE LET m == CHOOSE m \in S : \A g \in S \ {m} : Before(m, g)
                   IN <<m>> \o AuthoredSeq(S \ {m})
AcceptedSet(r) == {f \in Facts : Accepted(r, f)}
\* The accepted facts at or before t, in authored order
PrefixAt(r, t) == AuthoredSeq({f \in AcceptedSet(r) : AT[f] <= t})

\* The final fold, run by the replica after each delivery (in the same step, on
\* the new view): its cut is FT, ratcheted unless Ratchet = FALSE, and it
\* executes the accepted facts through that cut. The other variables' next
\* values are fixed before it.
Fold(r) ==
  \E ft \in {FT(r)'} : \E c \in {IF Ratchet /\ cut[r] > ft THEN cut[r] ELSE ft} :
     /\ cut' = [cut EXCEPT ![r] = c]
     /\ \E final \in {{f \in Facts : AT[f] <= c /\ Accepted(r, f)'}} : exec' = [exec EXCEPT ![r] = AuthoredSeq(final)]

\* Replica r receives a fact, or the next statement of its fork of a chain
Hold(r, f) ==
  /\ f \in created \ held[r]
  /\ held' = [held EXCEPT ![r] = held[r] \cup {f}]
  /\ UNCHANGED <<now, created, chainVars, seen>>
  /\ Fold(r)

See(r, s) ==
  /\ seen[r][s] < nstmt[s][r]
  /\ seen' = [seen EXCEPT ![r][s] = seen[r][s] + 1]
  /\ UNCHANGED <<now, created, chainVars, held>>
  /\ Fold(r)

Next ==
  \/ Tick
  \/ \E f \in Facts : Inject(f)
  \/ \E s \in Signers : SignHonest(s)
  \/ \E s \in Byz, k \in Replicas, at \in 1..Tmax, L \in SUBSET Facts : SignByz(s, k, at, L)
  \/ \E r \in Replicas, f \in Facts : Hold(r, f)
  \/ \E r \in Replicas, s \in Signers : See(r, s)

Spec == Init /\ [][Next]_vars

\* ---- What a full view of fork k decides (every view a replica shown k can reach) ----
FullAccepted(k, f) == SumW({s \in Signers : vote[s][k][f] = "accept"}) >= Q
FullRefused(k, f) == VetoW({s \in Signers : vote[s][k][f] = "veto"}) >= RefuseAt

IsPrefix(a, b) == Len(a) <= Len(b) /\ SubSeq(b, 1, Len(a)) = a
Range(sq) == {sq[i] : i \in DOMAIN sq}
\* Provisional: past the ledger cut, or not yet decided
Provisional(r, f) == ~(AT[f] <= cut[r] /\ Decided(r, f))

\* ---- Invariants ----
TypeOK ==
  /\ now \in 1..Tmax
  /\ created \subseteq Facts
  /\ \A s \in Signers, k \in Replicas :
       /\ nstmt[s][k] \in 0..MaxStmts
       /\ \A f \in Facts : vote[s][k][f] \in Votes /\ vidx[s][k][f] \in 0..MaxStmts
  /\ \A r \in Replicas :
       /\ held[r] \subseteq created
       /\ \A s \in Signers : seen[r][s] \in 0..nstmt[s][r]
       /\ cut[r] \in 0..Tmax
       /\ exec[r] \in Seq(Facts)

\* No fact is accepted on one replica and refused on another (or on the same one)
DecisionAgreement == \A a, b \in Replicas, f \in Facts : ~(Accepted(a, f) /\ Refused(b, f))
\* Nor contradicted by a full view of any fork, whatever is delivered later
FullViewAgreement == \A r, k \in Replicas, f \in Facts :
  ~(Accepted(r, f) /\ FullRefused(k, f)) /\ ~(Refused(r, f) /\ FullAccepted(k, f))
\* Any two replicas' executed ledgers are prefix-comparable
ExecPrefixAgreement == \A a, b \in Replicas : IsPrefix(exec[a], exec[b]) \/ IsPrefix(exec[b], exec[a])
\* The executed ledger holds only accepted facts at or before the cut, strictly in authored order
ExecAcceptedInOrder == \A r \in Replicas :
  /\ \A i \in DOMAIN exec[r] : Accepted(r, exec[r][i]) /\ AT[exec[r][i]] <= cut[r]
  /\ \A i, j \in DOMAIN exec[r] : i < j => Before(exec[r][i], exec[r][j])
\* The executed ledger is still exactly the final prefix through the ledger cut
\* (no fact at or before the cut is accepted after the fold that passed it)
ExecIsFinalPrefix == \A r \in Replicas : exec[r] = PrefixAt(r, cut[r])
\* Every fact at or before the ledger cut is decided (so the ratchet is sound)
CutDecided == \A r \in Replicas, f \in Facts : AT[f] <= cut[r] => Decided(r, f)
\* A provisional fact (undecided, or past the cut) is never executed
NoProvisionalExecuted == \A r \in Replicas, f \in Facts : Provisional(r, f) => f \notin Range(exec[r])
\* Every accepted fact at or before the ledger cut is held
FinalHeld == \A r \in Replicas, f \in Facts : (AT[f] <= cut[r] /\ Accepted(r, f)) => f \in held[r]

\* ---- Action properties ----
CutMonotone == [][\A r \in Replicas : cut'[r] >= cut[r]]_vars
ExecAppendOnly == [][\A r \in Replicas : IsPrefix(exec[r], exec'[r])]_vars
DecisionsStable == [][\A r \in Replicas, f \in Facts :
  /\ (Accepted(r, f) => Accepted(r, f)')
  /\ (Refused(r, f) => Refused(r, f)')]_vars
\* Chronolog's own cut. Not a property of the design (see the header); a
\* config may check it to show the regression.
RawCutMonotone == [][\A r \in Replicas : FT(r)' >= FT(r)]_vars
=============================================================================
