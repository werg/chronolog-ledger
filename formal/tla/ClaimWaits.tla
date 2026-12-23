---- MODULE ClaimWaits ----
\* A claim on another log's money waits in the log that pays (docs/specs/06-COMPOSITION-AND-MINIMAL-CORE.md).
\*
\* The claim shows an entry in a batch of the other log. The paying log counts by its own dates since when it holds
\* that batch, and treats it as a device treats a batch it holds:
\*  - A later step that changes who orders the other log begins the wait anew, but only if it is shown within Limit.
\*    A step that keeps the orderer changes nothing.
\*  - A chain under the last step the paying log took, with another batch in that place, ends the claim. It can
\*    be made anew once the other log has the entry in its chain again.
\* The owner of the other log may be hostile and make steps without end, and its orderers may sign anything. Time is
\* counted from the claim. Somebody who follows both logs shows a step, and then the chain under it, within Watch each.
EXTENDS Integers

CONSTANTS Wait, Watch,
  Limit,  \* the waiting time of the other log, as its list had it when the vault was opened
  Fault   \* "none", or the rule that is left out

VARIABLES
  age,     \* how long the paying log has held the batch
  wait,    \* how long the claim has waited since its wait last began
  state,   \* "waits", "paid" or "ended"
  real,    \* whether the batch is in the chain that the other log's people hold
  fresh,   \* how long there has been a change of orderer that the paying log wasn't shown (-1: there is none)
  gone,    \* how long somebody has had a chain to show that the batch isn't in (-1: nobody has one)
  bystep,  \* that chain could be shown only once the paying log had taken a step
  taken,   \* the paying log took a change of orderer
  left,    \* the batch was once not in the other log's chain, or an orderer signed a second one
  wrong    \* it was paid, though somebody could show in time that the batch isn't in the chain

vars == <<age, wait, state, real, fresh, gone, bystep, taken, left, wrong>>
Oldest == Limit + Wait + Watch + 1
Up(x, m) == IF x < 0 \/ x >= m THEN x ELSE x + 1

\* A thief can show a batch that the other log's people don't have. They have another one in its place
Init ==
  /\ age = 0 /\ wait = 0 /\ state = "waits" /\ real \in BOOLEAN /\ fresh = -1
  /\ gone = (IF real THEN -1 ELSE 0) /\ bystep = FALSE /\ taken = FALSE /\ left = ~real /\ wrong = FALSE

InTime == age <= Limit \/ Fault = "nolimit"

\* Time stands still for whoever still has to show something, and for a payout that is due
Tick ==
  /\ state = "waits" /\ wait < Wait
  /\ fresh >= Watch => ~InTime
  /\ gone >= Watch => Fault \in {"noend", "lateend"}
  /\ age' = Up(age, Oldest) /\ wait' = Up(wait, Wait)
  /\ fresh' = Up(fresh, Watch) /\ gone' = Up(gone, Wait)
  /\ UNCHANGED <<state, real, bystep, taken, left, wrong>>

\* The owner names another orderer, whose chain has the batch or not. A chain under that step is of use only once the
\* paying log has taken it
Change ==
  /\ state = "waits" /\ real' \in BOOLEAN
  /\ fresh' = (IF fresh = -1 THEN 0 ELSE fresh) /\ left' = (left \/ ~real')
  /\ UNCHANGED <<age, wait, state, gone, bystep, taken, wrong>>

\* The owner changes something else about who decides
Keep ==
  /\ state = "waits"
  /\ wait' = (IF Fault = "every" THEN 0 ELSE wait)
  /\ UNCHANGED <<age, state, real, fresh, gone, bystep, taken, left, wrong>>

\* The batch falls away without another orderer, which can be shown at once: the orderer signs a second one in its
\* place, or goes on from before it under a step that keeps the orderer, or a stronger step takes the place of the
\* one the batch was made under
Lie ==
  /\ state = "waits" /\ gone = -1
  /\ gone' = 0 /\ bystep' = FALSE /\ left' = TRUE
  /\ UNCHANGED <<age, wait, state, real, fresh, taken, wrong>>

ShowStep ==
  /\ state = "waits" /\ fresh >= 0 /\ InTime
  /\ fresh' = -1 /\ taken' = TRUE /\ wait' = (IF Fault = "goeson" THEN wait ELSE 0)
  /\ gone' = (IF real THEN -1 ELSE 0) /\ bystep' = ~real
  /\ UNCHANGED <<age, state, real, left, wrong>>

ShowChain ==
  /\ state = "waits" /\ gone >= 0 /\ Fault # "noend" /\ (Fault = "lateend" => age <= Limit)
  /\ state' = "ended"
  /\ UNCHANGED <<age, wait, real, fresh, gone, bystep, taken, left, wrong>>

Pay ==
  /\ state = "waits" /\ wait >= Wait
  /\ state' = "paid"
  /\ wrong' = (gone >= Wait \/ (gone >= 0 /\ bystep))
  /\ UNCHANGED <<age, wait, real, fresh, gone, bystep, taken, left>>

Next == Tick \/ Change \/ Keep \/ Lie \/ ShowStep \/ ShowChain \/ Pay
\* Nobody has to hurry but the clock, the payout and those who follow both logs. The owner may act without end
Spec == Init /\ [][Next]_vars /\ WF_vars(Tick) /\ WF_vars(Pay) /\ WF_vars(ShowStep) /\ WF_vars(ShowChain)

\* Nothing is paid that somebody could have shown to be missing for a whole wait, or that a step the paying log took
\* has left out. What happens just before the payout can come too late
OnlyTrue == ~wrong
\* However many steps the owner makes, the claim ends, and by a time known when it is made
Ends == <>(state # "waits")
EndsInTime == state = "waits" => age <= Limit + Wait
\* Only a change of orderer costs a claimant time
KeepingCostsNothing == ~taken => wait = (IF age < Wait THEN age ELSE Wait)
\* A claim whose batch stays in the other log's chain is never refused, whatever steps the owner makes
OnlyTheOtherLogRefuses == state = "ended" => left
====
