---------------------- MODULE ThreeFrontierProgression ----------------------
EXTENDS Naturals, Sequences
CONSTANT MaxHeight
VARIABLES inputTip, execTip, certInputTip, certExecTip, certExecAncestry,
          missingCasNodes, checkpointBase, batchCursor, executed, certified, cold
vars == <<inputTip,execTip,certInputTip,certExecTip,certExecAncestry,
          missingCasNodes,checkpointBase,batchCursor,executed,certified,cold>>

\* Hashes are injective symbolic terms. Two facts per batch cost one unit each.
InputHash(h) == <<"input", h>>
EF(h, r) == [inputFrontierHash |-> InputHash(h), root |-> r, fuel |-> IF h = 0 THEN 0 ELSE 2]
Replay(h) == EF(h, h * (h + 1))
Ancestry(a,b) == [i \in (a+1)..b |-> <<InputHash(i-1), InputHash(i)>>]
Empty == [height |-> 0, offset |-> 0, staged |-> 0, remaining |-> 2]

Init == /\ inputTip = 0 /\ execTip = 0 /\ certInputTip = 0 /\ certExecTip = 0
        /\ certExecAncestry = Ancestry(0,0) /\ missingCasNodes = {}
        /\ checkpointBase = Replay(0) /\ batchCursor = Empty
        /\ executed = <<Replay(0)>> /\ certified = <<>> /\ cold = <<Replay(0)>>

SettleBatch ==
  /\ inputTip < MaxHeight
  /\ inputTip' = inputTip + 1
  /\ missingCasNodes' \in {missingCasNodes, missingCasNodes \cup {inputTip + 1}}
  /\ UNCHANGED <<execTip,certInputTip,certExecTip,certExecAncestry,
                checkpointBase,batchCursor,executed,certified,cold>>

Publish(r) ==
  /\ execTip' = execTip + 1
  /\ executed' = Append(executed, EF(execTip + 1,r))
  /\ batchCursor' = Empty

FoldBatchOrInterrupt ==
  /\ execTip < inputTip /\ batchCursor = Empty
  /\ LET h == execTip + 1
         staged == executed[h].root + h
     IN IF h \in missingCasNodes
        THEN /\ batchCursor' = [height |-> h, offset |-> 1, staged |-> staged, remaining |-> 1]
             /\ UNCHANGED <<execTip,executed>>
        ELSE Publish(staged + h)
  /\ UNCHANGED <<inputTip,certInputTip,certExecTip,certExecAncestry,
                missingCasNodes,checkpointBase,certified,cold>>

FetchCasNode ==
  /\ \E h \in missingCasNodes : missingCasNodes' = missingCasNodes \ {h}
  /\ UNCHANGED <<inputTip,execTip,certInputTip,certExecTip,certExecAncestry,
                checkpointBase,batchCursor,executed,certified,cold>>

ResumeInterruptedBatch ==
  /\ batchCursor # Empty /\ batchCursor.height \notin missingCasNodes
  /\ Publish(batchCursor.staged + batchCursor.height)
  /\ UNCHANGED <<inputTip,certInputTip,certExecTip,certExecAncestry,
                missingCasNodes,checkpointBase,certified,cold>>

EmitInputCert ==
  /\ certInputTip < inputTip
  /\ certInputTip' = certInputTip + 1
  /\ certExecAncestry' = Ancestry(certExecTip,certInputTip + 1)
  /\ UNCHANGED <<inputTip,execTip,certExecTip,missingCasNodes,
                checkpointBase,batchCursor,executed,certified,cold>>

EmitLaggingExecCert ==
  /\ certExecTip < execTip /\ certExecTip < certInputTip
  /\ certExecTip' = certExecTip + 1
  /\ certified' = Append(certified,executed[certExecTip + 2])
  /\ certExecAncestry' = Ancestry(certExecTip + 1,certInputTip)
  /\ UNCHANGED <<inputTip,execTip,certInputTip,missingCasNodes,
                checkpointBase,batchCursor,executed,cold>>

InstallCheckpointV3 ==
  /\ certExecTip > 0 /\ checkpointBase # certified[certExecTip]
  /\ checkpointBase' = certified[certExecTip]
  /\ UNCHANGED <<inputTip,execTip,certInputTip,certExecTip,certExecAncestry,
                missingCasNodes,batchCursor,executed,certified,cold>>

ColdBootReplica ==
  /\ Len(cold) = 1 /\ checkpointBase # Replay(0)
  /\ cold' = <<checkpointBase>>
  /\ UNCHANGED <<inputTip,execTip,certInputTip,certExecTip,certExecAncestry,
                missingCasNodes,checkpointBase,batchCursor,executed,certified>>

ContinueTail ==
  /\ LET h == cold[Len(cold)].inputFrontierHash[2] + 1
     IN /\ h <= execTip
        /\ cold' = Append(cold,EF(h,cold[Len(cold)].root + 2*h))
  /\ UNCHANGED <<inputTip,execTip,certInputTip,certExecTip,certExecAncestry,
                missingCasNodes,checkpointBase,batchCursor,executed,certified>>

Next == SettleBatch \/ FoldBatchOrInterrupt \/ FetchCasNode \/ ResumeInterruptedBatch
        \/ EmitInputCert \/ EmitLaggingExecCert \/ InstallCheckpointV3 \/ ColdBootReplica \/ ContinueTail
Spec == Init /\ [][Next]_vars

ExecNeverExceedsInput == execTip <= inputTip /\ certExecTip <= execTip
                         /\ certExecTip <= certInputTip /\ certInputTip <= inputTip
LaggingExecCertBoundToExactInputAndAncestry ==
  /\ certExecAncestry = Ancestry(certExecTip,certInputTip)
  /\ Len(certified) = certExecTip
  /\ \A h \in 1..certExecTip : certified[h] = executed[h+1]
FaultNeverCommitsOutcome == \A h \in missingCasNodes : h > execTip
MidBatchResumeEquivalence ==
  /\ Len(executed) = execTip + 1
  /\ \A h \in 0..execTip : executed[h+1] = Replay(h)
  /\ batchCursor # Empty => (batchCursor.height = execTip + 1 /\ batchCursor.remaining = 1
                            /\ batchCursor.staged = Replay(execTip).root + execTip + 1)
ColdBootEquivalence == \A i \in DOMAIN cold : cold[i] = executed[cold[i].inputFrontierHash[2]+1]
Monotone == /\ inputTip' >= inputTip /\ execTip' >= execTip
            /\ certInputTip' >= certInputTip /\ certExecTip' >= certExecTip
            /\ \A i \in DOMAIN certified : certified'[i] = certified[i]
CertifiedPrefixImmutability == [][Monotone]_vars
=============================================================================
