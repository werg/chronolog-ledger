------------------------------ MODULE AgentRunway ------------------------------
(* Autonomous agent treasury constitutional laws (Spec 22, crates/contracts/agent):
   exact balance conservation, subtask encumbrance safety, runway reserve
   protection against non-compute economic spends, and unconditional owner
   kill-switch.

   Omitting the runway reserve guard on economic spends (`EnforceReserve = FALSE`,
   AgentRunway-norunway.cfg) violates `ReserveProtected`. *)
EXTENDS Integers

CONSTANTS
  InitBal,          \* initial treasury balance
  Reserve,          \* minimum unencumbered runway reserve protected from economic spends
  MaxEpochDraw,     \* maximum economic spend + subtask encumbrance per epoch
  MaxCompute,       \* maximum compute-lane refill spend per epoch
  MaxEpochs,        \* maximum modeled epoch index
  EnforceReserve    \* TRUE: enforce runway reserve on economic spends; FALSE: mutant omits check

VARIABLES
  balance,
  encumbered,
  spentOut,
  ownerRecovered,
  epoch,
  econSpent,
  compSpent,
  killed,
  reserveOk

vars == <<balance, encumbered, spentOut, ownerRecovered, epoch,
          econSpent, compSpent, killed, reserveOk>>

ASSUME
  /\ InitBal \in Nat
  /\ Reserve \in 0..InitBal
  /\ MaxEpochDraw \in Nat
  /\ MaxCompute \in Nat
  /\ MaxEpochs \in Nat
  /\ EnforceReserve \in BOOLEAN

Init ==
  /\ balance = InitBal
  /\ encumbered = 0
  /\ spentOut = 0
  /\ ownerRecovered = 0
  /\ epoch = 0
  /\ econSpent = 0
  /\ compSpent = 0
  /\ killed = FALSE
  /\ reserveOk = TRUE

EconomicSpend(amt) ==
  /\ ~killed
  /\ amt <= balance - encumbered
  /\ econSpent + amt <= MaxEpochDraw
  /\ EnforceReserve => (balance - encumbered - amt >= Reserve)
  /\ balance' = balance - amt
  /\ spentOut' = spentOut + amt
  /\ econSpent' = econSpent + amt
  /\ reserveOk' = (reserveOk /\ (balance - amt - encumbered >= Reserve))
  /\ UNCHANGED <<encumbered, ownerRecovered, epoch, compSpent, killed>>

ComputeRefill(amt) ==
  /\ ~killed
  /\ amt <= balance - encumbered
  /\ compSpent + amt <= MaxCompute
  /\ balance' = balance - amt
  /\ spentOut' = spentOut + amt
  /\ compSpent' = compSpent + amt
  /\ UNCHANGED <<encumbered, ownerRecovered, epoch, econSpent, killed, reserveOk>>

PostSubtask(amt) ==
  /\ ~killed
  /\ amt <= balance - encumbered
  /\ econSpent + amt <= MaxEpochDraw
  /\ EnforceReserve => (balance - encumbered - amt >= Reserve)
  /\ encumbered' = encumbered + amt
  /\ econSpent' = econSpent + amt
  /\ reserveOk' = (reserveOk /\ (balance - (encumbered + amt) >= Reserve))
  /\ UNCHANGED <<balance, spentOut, ownerRecovered, epoch, compSpent, killed>>

SettleSubtask(amt) ==
  /\ amt <= encumbered
  /\ balance' = balance - amt
  /\ encumbered' = encumbered - amt
  /\ spentOut' = spentOut + amt
  /\ UNCHANGED <<ownerRecovered, epoch, econSpent, compSpent, killed, reserveOk>>

ReclaimSubtask(amt) ==
  /\ amt <= encumbered
  /\ encumbered' = encumbered - amt
  /\ UNCHANGED <<balance, spentOut, ownerRecovered, epoch, econSpent, compSpent, killed, reserveOk>>

NextEpoch ==
  /\ epoch < MaxEpochs
  /\ epoch' = epoch + 1
  /\ econSpent' = 0
  /\ compSpent' = 0
  /\ UNCHANGED <<balance, encumbered, spentOut, ownerRecovered, killed, reserveOk>>

OwnerKillSwitch ==
  /\ (~killed \/ balance > encumbered)
  /\ LET free == balance - encumbered IN
     /\ balance' = encumbered
     /\ ownerRecovered' = ownerRecovered + free
     /\ killed' = TRUE
     /\ UNCHANGED <<encumbered, spentOut, epoch, econSpent, compSpent, reserveOk>>

Next ==
  \/ \E amt \in 1..InitBal : EconomicSpend(amt)
  \/ \E amt \in 1..MaxCompute : ComputeRefill(amt)
  \/ \E amt \in 1..InitBal : PostSubtask(amt)
  \/ \E amt \in 1..encumbered : SettleSubtask(amt)
  \/ \E amt \in 1..encumbered : ReclaimSubtask(amt)
  \/ NextEpoch
  \/ OwnerKillSwitch

Spec == Init /\ [][Next]_vars

\* Every unit of initial treasury capital is accounted for
Conservation == balance + spentOut + ownerRecovered = InitBal

\* Active subtask encumbrance never exceeds current treasury balance
EncumbranceBound == encumbered <= balance

\* No non-compute economic spend ever reduces free balance below Reserve while alive
ReserveProtected == reserveOk

\* Once the owner has stopped it, nothing more is spent, promised or refilled: what was promised can only be settled or freed
KillSwitchStopsAgent == [][killed => /\ econSpent' <= econSpent
                                     /\ compSpent' <= compSpent
                                     /\ encumbered' <= encumbered]_vars
================================================================================
