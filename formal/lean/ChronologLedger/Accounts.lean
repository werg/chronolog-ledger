import ChronologLedger.Capabilities
import ChronologLedger.Conservation
import ChronologLedger.Order

/-!
# Accounts: balances beside objects (`accounts.ts`)

The table `accounts` maps a principal and a fungible resource to a balance; an account exists while
it holds something. A withdrawal takes from it, an output with identity `account` pays into it. All
withdrawals come before any payment, so none can spend what its own transition pays in.
-/

namespace ChronologLedger

abbrev Accounts := List (AccountKey × U256)

/-- What an account holds; one without a row holds nothing. -/
def balanceOf (a : Accounts) (k : AccountKey) : Nat := ((look a k).map (·.val)).getD 0

/-- Write a balance. An empty account keeps no row. -/
def setBalance (a : Accounts) (k : AccountKey) (n : U256) : Accounts :=
  if n.val = 0 then a.filter (·.1 ≠ k) else put a k n

def maxWithdrawals : Nat := 32

/-! ## Stage 1: shapes -/

def ProposedObject.isPayment (o : ProposedObject) : Bool := o.identity = .account
/-- The datum of what has none: CBOR null. -/
def noDatum : ByteArray := ⟨#[0xf6]⟩

/-- A payment carries amounts to a principal, and nothing else. -/
def paymentShape (o : ProposedObject) : Prop :=
  (match o.ownership with | .ownedByPrincipal _ => True | _ => False) ∧ o.capability = none ∧ o.datum = noDatum ∧
  o.resources ≠ [] ∧ ∀ e ∈ o.resources, match e.holding with | .amount _ => True | .units _ => False
instance (o : ProposedObject) : Decidable (paymentShape o) := by
  unfold paymentShape
  have : ∀ e : ResourceEntry, Decidable (match e.holding with | .amount _ => True | .units _ => False) := by
    intro e; split <;> infer_instance
  have : Decidable (match o.ownership with | .ownedByPrincipal _ => True | _ => False) := by split <;> infer_instance
  infer_instance

/-- Withdrawals are sorted by principal and resource, one for each account. -/
def checkAccountShapes (b : IntentBody) : Result Unit := do
  let code := "account:malformed"
  require ((∀ w ∈ b.withdrawals, 0 < w.amount.val) ∧ sortedIds (b.withdrawals.map fun w => w.principalId ++ w.resourceId)) code
  require (∀ o ∈ b.proposedOutputs, o.isPayment = true → paymentShape o) code

/-! ## Stage 4: balances -/

def withdraw (a : Accounts) (w : Withdrawal) : Result Accounts :=
  if h : w.amount.val ≤ balanceOf a w.account then
    .ok (setBalance a w.account ⟨balanceOf a w.account - w.amount.val, by
      have : balanceOf a w.account < 2^256 := by
        unfold balanceOf; cases look a w.account <;> simp
      omega⟩)
  else .error "account:insufficient"

def payIn (a : Accounts) (p : AccountKey × U256) : Result Accounts :=
  match checkedU256 (balanceOf a p.1 + p.2.val) with
  | some n => .ok (setBalance a p.1 n)
  | none => .error "conservation:u256_overflow"

/-- What one output pays into accounts. -/
def ProposedObject.credits (o : ProposedObject) : List (AccountKey × U256) :=
  match o.isPayment, o.ownership with
  | true, .ownedByPrincipal p => o.resources.filterMap fun e => match e.holding with
    | .amount n => some ((p, e.resourceId), n)
    | .units _ => none
  | _, _ => []

/-- The accounts a transition touches: first each withdrawal's, in order, then the others in the order
    outputs first pay into them. -/
def touchedAccounts (b : IntentBody) : List AccountKey :=
  (b.withdrawals.map (·.account) ++ (b.proposedOutputs.flatMap (·.credits)).map Prod.fst).eraseDups
def maxAccounts : Nat := 64

/-- The balances a transition leaves: withdrawals first, then payments. -/
def settleAccounts (a : Accounts) (b : IntentBody) : Result Accounts := do
  let drawn ← steps withdraw a b.withdrawals
  steps payIn drawn (b.proposedOutputs.flatMap (·.credits))

/-- What a list of withdrawals takes from an account. -/
def withdrawnFrom (ws : List Withdrawal) (k : AccountKey) : Nat :=
  (ws.map fun w => if w.account = k then w.amount.val else 0).sum
/-- What a list of payments puts into an account. -/
def paidInto (ps : List (AccountKey × U256)) (k : AccountKey) : Nat :=
  (ps.map fun p => if p.1 = k then p.2.val else 0).sum

/-- How a balance lies in the state (Spec 14 §3): a freeze, the amount with its lowest byte first, and zeros. -/
def balanceRow (n : U256) : ByteArray :=
  let zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
  zeros 32 ++ ⟨((List.range 16).map fun i => (n.val >>> (8 * i)).toUInt8).toArray⟩ ++ zeros 16

end ChronologLedger
