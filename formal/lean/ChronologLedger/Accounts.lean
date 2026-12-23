import ChronologLedger.Capabilities
import ChronologLedger.Conservation
import ChronologLedger.Order
import ChronologLedger.Topics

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

/-! ## Rows: what somebody has free is one, and so is what was laid (Spec 17 §2) -/

def maxRows : Nat := 32
def maxTakes : Nat := 32
def maxWants : Nat := 16
/-- Every source once, and every take and want of something that there can be. -/
def checkRowShapes (b : IntentBody) : Result Unit :=
  require (b.sources.Nodup ∧ (∀ t ∈ b.takes, 0 < t.amount.val ∧ t.amount.val < 2^128 ∧ t.row < b.sources.length) ∧
    ∀ w ∈ b.wants, 0 < w.amount.val ∧ w.amount.val < 2^128) "row:malformed"

abbrev LaidRows := List (Digest32 × Rows.Row)
def loadRow (a : Accounts) (laid : LaidRows) : RowSource → Result Rows.Row
  | .balance k => .ok (Rows.plain (placeOf k.1) (assetOf k.2) (balanceOf a k))
  | .row id => match laid.lookup id with
    | some r => .ok r
    | none => .error "row:absent"

/-- What takes take out of balances. -/
def RowTake.drawn (b : IntentBody) (t : RowTake) : List Withdrawal := match b.sources[t.row]? with
  | some (.balance k) => [⟨k.1, k.2, t.amount⟩]
  | _ => []
/-- What a take pays into a balance: whatever nothing is attached to. `rows`: those at `sources`. -/
def RowTake.credits (rows : Rows.State) (t : RowTake) : List (AccountKey × U256) := match rows[t.row]?, t.laid with
  | some r, none => [((t.to_, resourceOf r.what), t.amount)]
  | _, _ => []
/-- All that leaves balances, and all that enters them. -/
def IntentBody.drawn (b : IntentBody) : List Withdrawal := b.withdrawals ++ b.takes.flatMap (·.drawn b)

/-- A take as the laws have it. -/
def RowTake.law (t : RowTake) : Rows.Take := {
  who := placeOf t.by_, row := t.row, n := t.amount.val, to := placeOf t.to_
  as_ := t.laid.map fun l => { l.terms with owner := 0, what := 0, n := 0, form := l.form } }
/-- The first reason why a deal isn't one, if it is none: a take that nobody signed, that its row doesn't allow or that is more
    than what is left there; else somebody gets too little. -/
def whyNot (today : Nat) (said : List Rows.Place) (rows : Rows.State) : List Nat → List Rows.Take → String
  | _, [] => "row:underpaid"
  | left, t :: ts =>
    if t.who ∉ said then "row:not_signed" else
    match rows[t.row]?, left[t.row]? with
    | some r, some n =>
      if Rows.may today r t = false then "row:not_allowed"
      else if n < t.n then "row:too_little"
      else whyNot today said rows (left.set t.row (n - t.n)) ts
    | _, _ => "row:malformed"
/-- All takes are carried out, or none. What is let through here is what the laws of `Rows.lean` speak of (`okB_is_ok`). Gives
    the rows there were, with what is left in each, and then those that the takes laid. -/
def deal (effectiveTimeMs : Nat) (b : IntentBody) (rows : Rows.State) : Result Rows.State :=
  let today := effectiveTimeMs / 86400000
  let said := b.requiredSigners.map placeOf
  let wants := b.wants.map fun w => (placeOf w.to_, assetOf w.of_, w.form, w.amount.val)
  let takes := b.takes.map (·.law)
  match Rows.okB today rows said wants takes with
  | some after => .ok after
  | none => .error (whyNot today said rows (rows.map (·.n)) takes)
/-- **What the kernel lets through is what the laws speak of**, on the day of its time and with those who sign as the ones who speak. -/
theorem deal_is_ok {ms b rows after} (h : deal ms b rows = .ok after) :
    ∃ wants, Rows.Ok (ms / 86400000) rows (b.requiredSigners.map placeOf) wants (b.takes.map (·.law)) after := by
  unfold deal at h
  simp only at h
  split at h
  · rename_i s e; cases h; exact Rows.okB_is_ok e
  · cases h
/-- The rows that lie there afterwards. One with nothing left in it is gone. -/
def settleRows (laid : LaidRows) (b : IntentBody) (tx : Digest32) (after : Rows.State) : LaidRows :=
  let old := (b.sources.zip after).filterMap fun (s, r) => match s with | .row id => some (id, r) | .balance _ => none
  let new := (b.takes.zipIdx.zip (after.drop b.sources.length)).filterMap fun ((t, i), r) => if t.laid.isSome then some (rowId tx i, r) else none
  (old ++ new).filter (0 < ·.2.n) ++ laid.filter fun x => x.1 ∉ old.map Prod.fst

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
    outputs first pay into them, then those that each take takes from and gives to. -/
def touchedAccounts (b : IntentBody) (rows : Rows.State) : List AccountKey :=
  (b.withdrawals.map (·.account) ++ (b.proposedOutputs.flatMap (·.credits)).map Prod.fst ++
    b.takes.flatMap fun t => (t.drawn b).map (·.account) ++ (t.credits rows).map Prod.fst).eraseDups
def IntentBody.credits (b : IntentBody) (rows : Rows.State) : List (AccountKey × U256) :=
  b.proposedOutputs.flatMap (·.credits) ++ b.takes.flatMap (·.credits rows)
def maxAccounts : Nat := 64

/-- The balances a transition leaves: withdrawals first, then payments. -/
def settleAccounts (a : Accounts) (b : IntentBody) (rows : Rows.State) : Result Accounts := do
  let drawn ← steps withdraw a b.drawn
  steps payIn drawn (b.credits rows)

/-- What a list of withdrawals takes from an account. -/
def withdrawnFrom (ws : List Withdrawal) (k : AccountKey) : Nat :=
  (ws.map fun w => if w.account = k then w.amount.val else 0).sum
/-- What a list of payments puts into an account. -/
def paidInto (ps : List (AccountKey × U256)) (k : AccountKey) : Nat :=
  (ps.map fun p => if p.1 = k then p.2.val else 0).sum

/-- How a balance lies in the state (Spec 13 §2.3): 16 bytes, the lowest first. Always as many, so an amount has one form. -/
def balanceRow (n : U256) : ByteArray :=
  ⟨((List.range 16).map fun i => (n.val >>> (8 * i)).toUInt8).toArray⟩

theorem balanceRow_size (n : U256) : (balanceRow n).size = 16 := by
  show ((List.range 16).map _).toArray.size = 16
  simp

end ChronologLedger
