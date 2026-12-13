------------------- MODULE TwoReplicaRecoveryAndPrefixSafety -----------------
EXTENDS Naturals, Sequences, FiniteSets
CONSTANTS ReplicaA, ReplicaB
Replicas == {ReplicaA,ReplicaB}
VARIABLES tracker, localDispatchedEffects, inFlightCerts, verifierClock,
          fence, execution, missing, batchCursor, checkpoint, conflicts
vars == <<tracker,localDispatchedEffects,inFlightCerts,verifierClock,fence,
          execution,missing,batchCursor,checkpoint,conflicts>>
\* Certificates are broadcast asynchronously. A fence competes with the old
\* committee's second certificate, even if neither reader has seen it yet.
Old(h) == [epoch |-> 1, height |-> h, time |-> h, value |-> h]
New == [epoch |-> 2, height |-> 2, time |-> 2, value |-> 3]
Start == [epoch |-> 1, history |-> <<>>, recoveryFence |-> 0,
          revokedStandbys |-> {}, halted |-> FALSE, deposedEquivocations |-> {}]
EF(h,v) == [height |-> h, root |-> v, fuel |-> IF h = 0 THEN 0 ELSE 2]
Empty == [height |-> 0, staged |-> 0, remaining |-> 2]
Tip(r) == Len(tracker[r].history)
Heights(r) == 1..Tip(r)
Replayed(r,h) == IF h = 0 THEN EF(0,0) ELSE IF h = 1 THEN EF(1,2)
                 ELSE EF(2,2 + 2*tracker[r].history[2].value)
Init ==
  /\ tracker = [r \in Replicas |-> Start]
  /\ localDispatchedEffects = [r \in Replicas |-> {}]
  /\ verifierClock = [r \in Replicas |-> 0]
  /\ inFlightCerts = {Old(1)} /\ fence = FALSE /\ conflicts = {}
  /\ execution = [r \in Replicas |-> EF(0,0)]
  /\ batchCursor = [r \in Replicas |-> Empty]
  /\ missing = [r \in Replicas |-> TRUE]
  /\ checkpoint = [r \in Replicas |-> FALSE]

DelayCert ==
  /\ ~fence /\ Old(2) \notin inFlightCerts
  /\ inFlightCerts' = inFlightCerts \cup {Old(2)}
  /\ UNCHANGED <<tracker,localDispatchedEffects,verifierClock,fence,
                execution,missing,batchCursor,checkpoint,conflicts>>

AdvanceClock(r) ==
  /\ verifierClock[r] = 0
  /\ verifierClock' = [verifierClock EXCEPT ![r] = 1]
  /\ UNCHANGED <<tracker,localDispatchedEffects,inFlightCerts,fence,
                execution,missing,batchCursor,checkpoint,conflicts>>

AcceptNormalStatement(r,c) ==
  /\ ~tracker[r].halted /\ c \in inFlightCerts
  /\ c.epoch = tracker[r].epoch /\ c.height = Tip(r) + 1
  /\ c.time <= verifierClock[r] + 1
  /\ tracker' = [tracker EXCEPT ![r].history = Append(@,c)]
  /\ UNCHANGED <<localDispatchedEffects,inFlightCerts,verifierClock,fence,
                execution,missing,batchCursor,checkpoint,conflicts>>
DeliverDelayedCert(r) == \E c \in inFlightCerts : AcceptNormalStatement(r,c)

\* The outgoing fence QC and incoming readiness QC bind the same old prefix.
\* A delayed old decision must be covered by the fence, never overwritten.
FormHandoffFenceQC ==
  /\ ~fence /\ conflicts = {} /\ fence' = TRUE
  /\ inFlightCerts' = IF Old(2) \in inFlightCerts THEN inFlightCerts ELSE inFlightCerts \cup {New}
  /\ UNCHANGED <<tracker,localDispatchedEffects,verifierClock,execution,missing,batchCursor,checkpoint,conflicts>>
Anchor == IF Old(2) \in inFlightCerts THEN 2 ELSE 1
ApplyFencedHandoff(r) ==
  /\ fence /\ tracker[r].epoch = 1 /\ Tip(r) = Anchor /\ ~tracker[r].halted
  /\ tracker' = [tracker EXCEPT ![r].epoch = 2, ![r].recoveryFence = Anchor]
  /\ UNCHANGED <<localDispatchedEffects,inFlightCerts,verifierClock,fence,
                execution,missing,batchCursor,checkpoint,conflicts>>

DeliverSameEpochEquivocation(r) ==
  /\ ~fence /\ Tip(r) > 0 /\ ~tracker[r].halted
  /\ tracker' = [tracker EXCEPT ![r].halted = TRUE]
  /\ conflicts' = conflicts \cup {r}
  /\ UNCHANGED <<localDispatchedEffects,inFlightCerts,verifierClock,fence,
                execution,missing,batchCursor,checkpoint>>
DeliverOldEpochStatement(r) ==
  /\ tracker[r].epoch = 2 /\ tracker[r].deposedEquivocations = {}
  /\ tracker' = [tracker EXCEPT ![r].deposedEquivocations = {1}]
  /\ UNCHANGED <<localDispatchedEffects,inFlightCerts,verifierClock,fence,
                execution,missing,batchCursor,checkpoint,conflicts>>

\* Both facts add the batch value. Only a completed statement publishes a root.
FoldBatchOrInterrupt(r) ==
  LET h == execution[r].height + 1 IN
  /\ h <= Tip(r) /\ batchCursor[r] = Empty
  /\ LET v == tracker[r].history[h].value
         staged == execution[r].root + v
     IN IF h = 2 /\ missing[r]
        THEN /\ batchCursor' = [batchCursor EXCEPT ![r] = [height |-> h, staged |-> staged, remaining |-> 1]]
             /\ UNCHANGED execution
        ELSE /\ execution' = [execution EXCEPT ![r] = EF(h,staged + v)]
             /\ UNCHANGED batchCursor
  /\ UNCHANGED <<tracker,localDispatchedEffects,inFlightCerts,verifierClock,fence,missing,checkpoint,conflicts>>

FetchCasNode(r) ==
  /\ missing[r] /\ missing' = [missing EXCEPT ![r] = FALSE]
  /\ UNCHANGED <<tracker,localDispatchedEffects,inFlightCerts,verifierClock,fence,
                execution,batchCursor,checkpoint,conflicts>>
ResumeInterruptedBatch(r) ==
  /\ ~missing[r] /\ batchCursor[r].height = 2
  /\ execution' = [execution EXCEPT ![r] = EF(2,batchCursor[r].staged + tracker[r].history[2].value)]
  /\ batchCursor' = [batchCursor EXCEPT ![r] = Empty]
  /\ UNCHANGED <<tracker,localDispatchedEffects,inFlightCerts,verifierClock,fence,missing,checkpoint,conflicts>>

InstallCheckpointV3(r) ==
  /\ execution[r].height = 0 /\ Tip(r) >= 1
  /\ \E peer \in Replicas \ {r} :
       /\ execution[peer].height = 1 /\ tracker[peer].history[1] = tracker[r].history[1]
       /\ execution' = [execution EXCEPT ![r] = execution[peer]]
  /\ checkpoint' = [checkpoint EXCEPT ![r] = TRUE]
  /\ UNCHANGED <<tracker,localDispatchedEffects,inFlightCerts,verifierClock,fence,missing,batchCursor,conflicts>>

DispatchLocalEffect(r) ==
  /\ ~tracker[r].halted /\ execution[r].height = 2 /\ localDispatchedEffects[r] = {}
  /\ localDispatchedEffects' = [localDispatchedEffects EXCEPT ![r] = {execution[r].root}]
  /\ UNCHANGED <<tracker,inFlightCerts,verifierClock,fence,execution,missing,batchCursor,checkpoint,conflicts>>

Next == DelayCert \/ FormHandoffFenceQC \/
  (\E r \in Replicas : AdvanceClock(r) \/ DeliverDelayedCert(r) \/ ApplyFencedHandoff(r)
      \/ DeliverSameEpochEquivocation(r) \/ DeliverOldEpochStatement(r) \/ FoldBatchOrInterrupt(r)
      \/ FetchCasNode(r) \/ ResumeInterruptedBatch(r) \/ InstallCheckpointV3(r) \/ DispatchLocalEffect(r))
Spec == Init /\ [][Next]_vars
        /\ \A r \in Replicas : WF_vars(AdvanceClock(r)) /\ WF_vars(DeliverDelayedCert(r))
             /\ WF_vars(ApplyFencedHandoff(r)) /\ WF_vars(FoldBatchOrInterrupt(r))
             /\ WF_vars(FetchCasNode(r)) /\ WF_vars(ResumeInterruptedBatch(r))

ProtectedEconomicPrefixAgreementUnderDelayedCerts ==
  \A r \in Replicas : \A h \in Heights(r) :
    \A c \in inFlightCerts : c.height = h => tracker[r].history[h] = c
TwoReplicaDispatchIndependence ==
  \A a,b \in Replicas :
    (Tip(a) = Tip(b) /\ tracker[a].epoch = tracker[b].epoch /\ (a \in conflicts) = (b \in conflicts)
     /\ tracker[a].deposedEquivocations = tracker[b].deposedEquivocations) => tracker[a] = tracker[b]
EconomicProfileForbidsTimedTakeover ==
  \A r \in Replicas : tracker[r].epoch = 2 => fence /\ tracker[r].recoveryFence = Anchor
NoFutureDatedDelayBypass ==
  \A r \in Replicas : \A h \in Heights(r) : tracker[r].history[h].time <= verifierClock[r] + 1
DeposedEquivocationNeverHalts == \A r \in Replicas : tracker[r].halted = (r \in conflicts)
CheckpointAndResumeEquivalence ==
  \A r \in Replicas :
    /\ execution[r].height <= Tip(r)
    /\ execution[r] = Replayed(r,execution[r].height)
    /\ batchCursor[r] # Empty => (execution[r].height = 1 /\ batchCursor[r].remaining = 1)
    /\ checkpoint[r] => execution[r].height >= 1
FencedHandoffLiveness == fence ~> (\A r \in Replicas : tracker[r].epoch = 2 /\ execution[r].height = 2)
=============================================================================
