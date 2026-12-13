----------------------------- MODULE EpochRollover --------------------------
EXTENDS Naturals, FiniteSets, Sequences
CONSTANTS Outgoing, Incoming, Faulty
VARIABLES commits, readiness, installed, successors
vars == <<commits,readiness,installed,successors>>
Replicas == {"A","B"}
Candidates == {"blue","green"}
\* Members have distinct identities in the two rosters. The lowest index is heavy.
Weight(roster,signers) ==
  Cardinality(signers) + (IF \E i \in signers : \A j \in roster : i <= j THEN 3 ELSE 0)
Quorum(roster,s) == s \subseteq roster /\ 3*Weight(roster,s) > 2*Weight(roster,roster)
ASSUME /\ Cardinality(Outgoing) = 4 /\ Cardinality(Incoming) = 4
       /\ \A r \in {Outgoing,Incoming} : 3*Weight(r,Faulty \cap r) < Weight(r,r)
Transition(c) == <<"log", "escrow", "old", c, Incoming, 2, 2, <<"transition",1,c>>>>
Available(votes,c,s) == \A other \in Candidates \ {c} : s \cap votes[other] \subseteq Faulty
EmptyVotes == [c \in Candidates |-> {}]

Init == /\ commits = EmptyVotes /\ readiness = EmptyVotes
        /\ installed = [r \in Replicas |-> <<>>] /\ successors = EmptyVotes

\* A QC step aggregates signatures, allowing Byzantine members to sign both candidates.
OutgoingCommit(c) ==
  /\ commits[c] = {}
  /\ \E s \in SUBSET Outgoing :
       /\ Quorum(Outgoing,s) /\ Available(commits,c,s)
       /\ commits' = [commits EXCEPT ![c] = s]
  /\ UNCHANGED <<readiness,installed,successors>>

ReadinessQC(c) ==
  /\ readiness[c] = {}
  /\ \E s \in SUBSET Incoming :
       /\ Quorum(Incoming,s) /\ Available(readiness,c,s)
       /\ readiness' = [readiness EXCEPT ![c] = s]
  /\ UNCHANGED <<commits,installed,successors>>

Activate(r,c) ==
  /\ installed[r] = <<>>
  /\ Quorum(Outgoing,commits[c]) /\ Quorum(Incoming,readiness[c])
  /\ installed' = [installed EXCEPT ![r] = Transition(c)]
  /\ UNCHANGED <<commits,readiness,successors>>

SuccessorCommit(r,c) ==
  /\ installed[r] = Transition(c) /\ successors[c] = {}
  /\ \E s \in SUBSET Incoming :
       /\ Quorum(Incoming,s) /\ Available(successors,c,s)
       /\ successors' = [successors EXCEPT ![c] = s]
  /\ UNCHANGED <<commits,readiness,installed>>

Next == \E c \in Candidates :
          OutgoingCommit(c) \/ ReadinessQC(c) \/
          (\E r \in Replicas : Activate(r,c) \/ SuccessorCommit(r,c))
Spec == Init /\ [][Next]_vars
        /\ \A r \in Replicas : \A c \in Candidates : WF_vars(Activate(r,c))

WeightedIntersection ==
  \A roster \in {Outgoing,Incoming} :
    \A a,b \in SUBSET roster : (Quorum(roster,a) /\ Quorum(roster,b)) =>
                                (a \cap b) \ Faulty # {}
ReadinessBeforeActivation ==
  \A r \in Replicas : installed[r] # <<>> =>
    \E c \in Candidates : installed[r] = Transition(c) /\ Quorum(Outgoing,commits[c])
                          /\ Quorum(Incoming,readiness[c])
NoSplitBrain ==
  /\ Cardinality({installed[r] : r \in Replicas} \ {<<>>}) <= 1
  /\ Cardinality({c \in Candidates : successors[c] # {}}) <= 1
  /\ \A c \in Candidates : successors[c] # {} =>
       (Quorum(Outgoing,commits[c]) /\ Quorum(Incoming,readiness[c]) /\ Quorum(Incoming,successors[c]))
HandoffProgress ==
  \A c \in Candidates : (Quorum(Outgoing,commits[c]) /\ Quorum(Incoming,readiness[c]))
                          ~> (\A r \in Replicas : installed[r] = Transition(c))
=============================================================================
