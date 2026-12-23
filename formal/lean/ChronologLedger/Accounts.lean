import ChronologLedger.Capabilities
import ChronologLedger.Supply
import ChronologLedger.Order
import ChronologLedger.Topics

/-!
# Rows and accounts (`rows.rs`, `accounts.rs`; Spec 17 §2)

All value lies in rows. What somebody has free of an asset is one, their account; what was laid under terms is one by itself;
and what there isn't yet of an asset is one of the asset's own. A transition changes them by takes alone, all of them or none.
-/

namespace ChronologLedger

abbrev Accounts := List (AccountKey × Nat)

/-- What an account holds; one without a row holds nothing. -/
def balanceOf (a : Accounts) (k : AccountKey) : Nat := (look a k).getD 0

/-- Write a balance. An empty account keeps no row. -/
def setBalance (a : Accounts) (k : AccountKey) (n : Nat) : Accounts :=
  if n = 0 then a.filter (·.1 ≠ k) else put a k n

/-! ## Stage 1: shapes -/

def maxRows : Nat := 32
def maxTakes : Nat := 32
def maxWants : Nat := 16
/-- Whether output `i` makes a contract. Nobody else can be named before they are there. -/
def IntentBody.makes (b : IntentBody) (i : Nat) : Bool := (b.proposedOutputs[i]?.bind (·.ownership.program?)).isSome
/-- That terms name only contracts that there will be. -/
def IntentBody.namesMade (b : IntentBody) (c : Rows.Cond) : Prop :=
  (∀ p ∈ c.by_, ∀ i ∈ placeOutput p, b.makes i = true) ∧ ∀ p ∈ c.only, ∀ i ∈ placeOutput p, b.makes i = true
/-- That a form names none of them. -/
def isFixed (c : Rows.Cond) : Prop := (∀ p ∈ c.by_, placeOutput p = none) ∧ ∀ p ∈ c.only, placeOutput p = none
def takeShape (b : IntentBody) (t : RowTake) : Prop :=
  0 < t.amount.val ∧ t.amount.val < 2^128 ∧ t.row < b.sources.length ∧
  (match t.to_ with
    | .one _ => True
    | .output i => b.makes i = true
    | .supply _ => t.laid = none ∧ ¬∃ x, b.sources[t.row]? = some (.supply x)) ∧
  ∀ l ∈ t.laid, b.namesMade l.terms ∧ ∀ f ∈ l.form, isFixed f
instance (b : IntentBody) (c : Rows.Cond) : Decidable (b.namesMade c) := by unfold IntentBody.namesMade; infer_instance
instance (c : Rows.Cond) : Decidable (isFixed c) := by unfold isFixed; infer_instance
instance (s : Option RowSource) : Decidable (∃ x, s = some (.supply x)) :=
  match s with
  | some (.supply x) => isTrue ⟨x, rfl⟩
  | none | some (.balance _) | some (.row _) => isFalse (by rintro ⟨_, h⟩; cases h)
instance (b : IntentBody) (t : RowTake) : Decidable (takeShape b t) := by
  unfold takeShape
  have : Decidable (match t.to_ with
    | .one _ => True
    | .output i => b.makes i = true
    | .supply _ => t.laid = none ∧ ¬∃ x, b.sources[t.row]? = some (.supply x)) := by split <;> infer_instance
  infer_instance
/-- Every source once, and every take and want of something that there can be. -/
def checkRowShapes (b : IntentBody) : Result Unit :=
  require (b.sources.Nodup ∧ (∀ t ∈ b.takes, takeShape b t) ∧
    ∀ w ∈ b.wants, 0 < w.amount.val ∧ w.amount.val < 2^128 ∧ ∀ f ∈ w.form, isFixed f) "row:malformed"

/-! ## Stage 3: the rows it takes from -/

abbrev LaidRows := List (Digest32 × Rows.Row)
def loadRow (l : Ledgered) (b : IntentBody) (a : Accounts) (laid : LaidRows) : RowSource → Result Rows.Row
  | .balance k => .ok (Rows.plain (placeOf k.1) (assetOf k.2) (balanceOf a k))
  | .row id => match laid.lookup id with
    | some r => .ok r
    | none => .error "row:absent"
  | .supply x => unmade l b x
/-- What goes back to a supply is of that supply. -/
def checkReturn (defs : Definitions) (rows : Rows.State) (t : Go) : Result Unit := match t.to_ with
  | .one _ => .ok ()
  | .supply x => checkSupply defs x >>= fun _ => require (∀ r ∈ rows[t.row]?, r.what = assetOf x.what) "supply:wrong_asset"
def loadRows (l : Ledgered) (b : IntentBody) (a : Accounts) (laid : LaidRows) (ts : List Go) : Result Rows.State := do
  let rows ← collect (loadRow l b a laid) b.sources
  each (checkReturn l.definitions rows) ts
  .ok rows

/-! ## Stage 4: the deal -/

/-- A take as the laws have it. -/
def Go.law (t : Go) : Rows.Take := {
  who := placeOf t.by_, row := t.row, n := t.amount.val, to := placeOf t.to_.owner
  as_ := t.laid.map fun l => { l.terms with owner := 0, what := 0, n := 0, form := l.form } }
/-- The first reason why a deal isn't one, if it is none: a take that its row doesn't allow or that is more than what is left
    there; else somebody gets too little. -/
def whyNot (today : Nat) (rows : Rows.State) : List Nat → List Rows.Take → String
  | _, [] => "row:underpaid"
  | left, t :: ts =>
    match rows[t.row]?, left[t.row]? with
    | some r, some n =>
      if Rows.may today r t = false then "row:not_allowed"
      else if n < t.n then "row:too_little"
      else whyNot today rows (left.set t.row (n - t.n)) ts
    | _, _ => "row:malformed"
/-- All takes are carried out, or none. That everybody in whose name something is taken said so, stage 3 has looked at
    (`authorize`). Gives the rows there were, with what is left in each, and then those that the takes leave. -/
def deal (effectiveTimeMs : Nat) (b : IntentBody) (rows : Rows.State) (ts : List Go) : Result Rows.State :=
  let today := effectiveTimeMs / 86400000
  let wants := b.wants.map fun w => (placeOf w.to_, assetOf w.of_, w.form, w.amount.val)
  match Rows.okB today rows (ts.map (placeOf ·.by_)) wants (ts.map (·.law)) with
  | some after => .ok after
  | none => .error (whyNot today rows (rows.map (·.n)) (ts.map (·.law)))
/-- **What the kernel lets through is what the laws speak of**, on the day of its time and with those in whose names it takes as
    the ones who speak. -/
theorem deal_is_ok {ms b rows ts after} (h : deal ms b rows ts = .ok after) :
    ∃ wants, Rows.Ok (ms / 86400000) rows (ts.map (placeOf ·.by_)) wants (ts.map (·.law)) after := by
  unfold deal at h
  simp only at h
  split at h
  · rename_i s e; cases h; exact Rows.okB_is_ok e
  · cases h
/-- The rows that lie there afterwards. One with nothing left in it is gone. -/
def settleRows (laid : LaidRows) (b : IntentBody) (tx : Digest32) (after : Rows.State) : LaidRows :=
  let old := (b.sources.zip after).filterMap fun (s, r) => match s with | .row id => some (id, r) | _ => none
  let new := (b.takes.zipIdx.zip (after.drop b.sources.length)).filterMap fun ((t, i), r) => if t.laid.isSome then some (rowId tx i, r) else none
  (old ++ new).filter (0 < ·.2.n) ++ laid.filter fun x => x.1 ∉ old.map Prod.fst

/-- What a take takes out of an account. -/
def Go.drawn (b : IntentBody) (t : Go) : List (AccountKey × Nat) := match b.sources[t.row]? with
  | some (.balance k) => [(k, t.amount.val)]
  | _ => []
/-- What it pays into one: whatever nothing is attached to. `rows`: those at `sources`. -/
def Go.credits (rows : Rows.State) (t : Go) : List (AccountKey × Nat) := match rows[t.row]?, t.laid, t.to_ with
  | some r, none, .one p => [((p, resourceOf r.what), t.amount.val)]
  | _, _, _ => []
/-- What a list of payments comes to for an account. -/
def paidInto (ps : List (AccountKey × Nat)) (k : AccountKey) : Nat := (ps.map fun p => if p.1 = k then p.2 else 0).sum
def takenOut (b : IntentBody) (ts : List Go) : AccountKey → Nat := paidInto (ts.flatMap (·.drawn b))
def paidIn (rows : Rows.State) (ts : List Go) : AccountKey → Nat := paidInto (ts.flatMap (·.credits rows))

/-- The accounts a transition touches, in the order in which its takes first take from one and give to one. -/
def touchedAccounts (b : IntentBody) (rows : Rows.State) (ts : List Go) : List AccountKey :=
  (ts.flatMap fun t => (t.drawn b ++ t.credits rows).map Prod.fst).eraseDups
/-- The balances a deal leaves. It takes no more than there was (`deal`). -/
def settleAccounts (a : Accounts) (b : IntentBody) (rows : Rows.State) (ts : List Go) : Accounts :=
  (touchedAccounts b rows ts).foldl (fun t k => setBalance t k (balanceOf a k - takenOut b ts k + paidIn rows ts k)) a

/-- How a balance lies in the state (Spec 13 §2.3): 16 bytes, the lowest first. Always as many, so an amount has one form. -/
def balanceRow (n : Nat) : ByteArray :=
  ⟨((List.range 16).map fun i => (n >>> (8 * i)).toUInt8).toArray⟩

theorem balanceRow_size (n : Nat) : (balanceRow n).size = 16 := by
  show ((List.range 16).map _).toArray.size = 16
  simp

end ChronologLedger
