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
def maxWants : Nat := 16
/-- Whether something begins with ask `i`. Nobody else can be named before they are there. -/
def IntentBody.begins (b : IntentBody) (i : Nat) : Bool := b.asks[i]?.any (·.thing.isNone)
/-- That terms name only things that there will be. -/
def IntentBody.namesBegun (b : IntentBody) (c : Rows.Cond) : Prop :=
  (∀ p ∈ c.by_, ∀ i ∈ placeAsk p, b.begins i = true) ∧ ∀ p ∈ c.only, ∀ i ∈ placeAsk p, b.begins i = true
/-- That they name nobody by a place in the transition. -/
def isFixed (c : Rows.Cond) : Prop := (∀ p ∈ c.by_, placeAsk p = none) ∧ ∀ p ∈ c.only, placeAsk p = none
/-- That a take goes somewhere: what goes back to a supply lies under no terms and does not come from one. -/
def goesWell (begins : Nat → Bool) (t : RowTake) (from_ : Option SupplyOf) : Prop := match t.to_ with
  | .one _ => True
  | .ask i => begins i = true
  | .supply _ => t.laid = none ∧ from_ = none
def standingShape (st : Rows.Standing) : Prop :=
  minStandingPeriodMs ≤ st.periodMs ∧ 0 < st.perPeriod ∧ st.perPeriod < 2^128
instance (st : Rows.Standing) : Decidable (standingShape st) := by unfold standingShape; infer_instance
def lanesShape (lanes : Option Nat) : Prop := ∀ k ∈ lanes, minLanes ≤ k ∧ k ≤ maxLanes
instance (lanes : Option Nat) : Decidable (lanesShape lanes) := by unfold lanesShape; infer_instance
def takeShape (b : IntentBody) (t : RowTake) : Prop :=
  0 < t.amount.val ∧ t.amount.val < 2^128 ∧ t.row < b.sources.length ∧ goesWell b.begins t (mintsOf b.sources t.row) ∧
  ∀ l ∈ t.laid, b.namesBegun l.terms ∧ (∀ f ∈ l.form, isFixed f) ∧ lanesShape l.lanes ∧ (l.lanes = none ∨ l.standing = none) ∧ ∀ st ∈ l.standing, standingShape st
instance (b : IntentBody) (c : Rows.Cond) : Decidable (b.namesBegun c) := by unfold IntentBody.namesBegun; infer_instance
instance (c : Rows.Cond) : Decidable (isFixed c) := by unfold isFixed; infer_instance
instance (begins t from_) : Decidable (goesWell begins t from_) := by unfold goesWell; split <;> infer_instance
instance (b : IntentBody) (t : RowTake) : Decidable (takeShape b t) := by unfold takeShape; infer_instance
def wantShape (w : RowWant) : Prop := 0 < w.amount.val ∧ w.amount.val < 2^128 ∧ ∀ f ∈ w.form, isFixed f
instance (w : RowWant) : Decidable (wantShape w) := by unfold wantShape; infer_instance
/-- Every source once, and every take and want of something that there can be. -/
def checkRowShapes (b : IntentBody) : Result Unit :=
  require (b.sources.Nodup ∧ (∀ t ∈ b.takes, takeShape b t) ∧ ∀ w ∈ b.wants, wantShape w) "row:malformed"

/-! ## Stage 3: the rows it takes from -/

abbrev LaidRows := List (Digest32 × Rows.Row)
def loadRow (l : Ledgered) (a : Accounts) (laid : LaidRows) : RowSource → Result Rows.Row
  | .balance k => .ok (Rows.plain (placeOf k.1) (assetOf k.2) (balanceOf a k))
  | .row id => match laid.lookup id with
    | some r => .ok r
    | none => .error "row:absent"
  | .supply x => unmade l x
/-- What goes back to a supply is of that supply. -/
def checkReturn (defs : Definitions) (rows : Rows.State) (t : Go) : Result Unit := match t.to_ with
  | .one _ => .ok ()
  | .supply x => checkSupply defs x >>= fun _ => require (∀ r ∈ rows[t.row]?, r.what = assetOf x.what) "supply:wrong_asset"
def loadRows (l : Ledgered) (sources : List RowSource) (a : Accounts) (laid : LaidRows) (ts : List Go) : Result Rows.State := do
  let rows ← collect (loadRow l a laid) sources
  each (checkReturn l.definitions rows) ts
  .ok rows

/-! ## Stage 4: the deal -/

/-- A take as the laws have it. -/
def Go.law (t : Go) : Rows.Take := {
  who := placeOf t.by_, row := t.row, n := t.amount.val, to := placeOf t.to_.owner
  as_ := t.laid.map fun l => { l.terms with owner := 0, what := 0, n := 0, form := l.form, standing := l.standing, split := l.lanes.isSome } }
/-- Whether every standing-order row's non-owner draw in this deal respects `nextMs` and `perPeriod`. -/
def standingsOk (nowMs : Nat) (rows : Rows.State) (ts : List Rows.Take) : Bool :=
  let today := nowMs / 86400000
  rows.zipIdx.all fun (r, i) => Rows.standingOk nowMs r (Rows.all (Rows.used1 today r i) ts)
/-- The first reason why a deal isn't one, if it is none: a take that its row doesn't allow or that is more than what is left
    there; else somebody gets too little. -/
def whyNot (nowMs : Nat) (rows : Rows.State) : List Nat → List Nat → List Rows.Take → String
  | _, _, [] => "row:underpaid"
  | left, used, t :: ts =>
    match rows[t.row]?, left[t.row]?, used[t.row]? with
    | some r, some n, some u =>
      let today := nowMs / 86400000
      if Rows.may today r t = false then "row:not_allowed"
      else if !Rows.own today r t.who && t.to ≠ r.owner && !Rows.standingOk nowMs r (u + t.n) then "row:not_allowed"
      else if n < t.n then "row:too_little"
      else
        let u' := if !Rows.own today r t.who && t.to ≠ r.owner then u + t.n else u
        whyNot nowMs rows (left.set t.row (n - t.n)) (used.set t.row u') ts
    | _, _, _ => "row:malformed"
/-- All takes are carried out, or none. That everybody in whose name something is taken said so, stage 3 has looked at
    (`checkTake`) and what the things answered (`hearTake`). Gives the rows there were, with what is left in each, and then those that the takes leave. -/
def deal (effectiveTimeMs : Nat) (rows : Rows.State) (wants : List RowWant) (ts : List Go) : Result Rows.State :=
  let today := effectiveTimeMs / 86400000
  let lawTs := ts.map (·.law)
  let wants := wants.map fun w => (placeOf w.to_, assetOf w.of_, w.form, w.amount.val)
  if standingsOk effectiveTimeMs rows lawTs then
    match Rows.okB today rows (ts.map (placeOf ·.by_)) wants lawTs with
    | some after => .ok after
    | none => .error (whyNot effectiveTimeMs rows (rows.map (·.n)) (List.replicate rows.length 0) lawTs)
  else .error (whyNot effectiveTimeMs rows (rows.map (·.n)) (List.replicate rows.length 0) lawTs)
/-- **What the kernel lets through is what the laws speak of**, on the day of its time and with those in whose names it takes as
    the ones who speak. -/
theorem deal_is_ok {ms rows ws ts after} (h : deal ms rows ws ts = .ok after) :
    ∃ wants, Rows.Ok (ms / 86400000) rows (ts.map (placeOf ·.by_)) wants (ts.map (·.law)) after := by
  unfold deal at h
  simp only at h
  split at h
  · split at h
    · rename_i s e; cases h; exact Rows.okB_is_ok e
    · cases h
  · cases h
/-- Expand one take's laid row into either a single row at `rowId` or `k` lane rows at `laneRowId`. -/
def expandLaid (tx : Digest32) (t : Go) (r : Rows.Row) : LaidRows :=
  match t.laid with
  | none => []
  | some l => match l.lanes with
    | none => [(rowId tx t.place, r)]
    | some k =>
      if k = 0 then [(rowId tx t.place, r)]
      else (Rows.splitLaneAmounts r.n l.terms.per k).map fun (lane, amt) =>
        (laneRowId tx t.place lane, { r with n := amt })
/-- All candidate row IDs a take `t` can produce when laid. -/
def laidIds (tx : Digest32) (t : Go) : List Digest32 :=
  match t.laid with
  | none => []
  | some l => match l.lanes with
    | none => [rowId tx t.place]
    | some k => if k = 0 then [rowId tx t.place] else (List.range k).map (laneRowId tx t.place)
/-- The rows that lie there afterwards. One with nothing left in it is gone; where others drew at `nowMs`, a standing order has used up its period. -/
def settleRows (nowMs : Nat) (laid : LaidRows) (sources : List RowSource) (ts : List Go) (tx : Digest32) (after : Rows.State) : LaidRows :=
  let today := nowMs / 86400000
  let lawTs := ts.map (·.law)
  let old := (sources.zip after).zipIdx.filterMap fun ((s, r), i) => match s with
    | .row id => some (id, Rows.advanceStanding nowMs r (Rows.all (Rows.used1 today r i) lawTs))
    | _ => none
  let new := (ts.zip (after.drop sources.length)).flatMap fun (t, r) => expandLaid tx t r
  (old ++ new).filter (0 < ·.2.n) ++ laid.filter fun x => x.1 ∉ old.map Prod.fst

/-- What a take takes out of an account. -/
def Go.drawn (sources : List RowSource) (t : Go) : List (AccountKey × Nat) := match sources[t.row]? with
  | some (.balance k) => [(k, t.amount.val)]
  | _ => []
/-- What it pays into one: whatever nothing is attached to. `rows`: those at `sources`. -/
def Go.credits (rows : Rows.State) (t : Go) : List (AccountKey × Nat) := match rows[t.row]?, t.laid, t.to_ with
  | some r, none, .one p => [((p, resourceOf r.what), t.amount.val)]
  | _, _, _ => []
/-- What a list of payments comes to for an account. -/
def paidInto (ps : List (AccountKey × Nat)) (k : AccountKey) : Nat := (ps.map fun p => if p.1 = k then p.2 else 0).sum
def takenOut (sources : List RowSource) (ts : List Go) : AccountKey → Nat := paidInto (ts.flatMap (·.drawn sources))
def paidIn (rows : Rows.State) (ts : List Go) : AccountKey → Nat := paidInto (ts.flatMap (·.credits rows))

/-- The accounts a transition touches, in the order in which its takes first take from one and give to one. -/
def touchedAccounts (sources : List RowSource) (rows : Rows.State) (ts : List Go) : List AccountKey :=
  (ts.flatMap fun t => (t.drawn sources ++ t.credits rows).map Prod.fst).eraseDups
/-- The balances a deal leaves. It takes no more than there was (`deal`). -/
def settleAccounts (a : Accounts) (sources : List RowSource) (rows : Rows.State) (ts : List Go) : Accounts :=
  (touchedAccounts sources rows ts).foldl (fun t k => setBalance t k (balanceOf a k - takenOut sources ts k + paidIn rows ts k)) a

/-- Deducts `fee` from `(payer, f.asset)` and, if `f.collector = some c`, credits `fee` to `(c, f.asset)`
    (checked against `2^128` overflow). When `fee = 0`, returns `a` unchanged. -/
def applyFeeAccounts (f : FeeSchedule) (payer : PrincipalId) (fee : Nat) (a : Accounts) : Result Accounts :=
  if fee = 0 then .ok a
  else
    let pKey : AccountKey := (payer, f.asset)
    let pBal := balanceOf a pKey
    if fee ≤ pBal then
      let a1 := setBalance a pKey (pBal - fee)
      match f.collector with
      | none => .ok a1
      | some c =>
        let cKey : AccountKey := (c, f.asset)
        let cBal := balanceOf a1 cKey
        if cBal + fee < 2^128 then .ok (setBalance a1 cKey (cBal + fee))
        else .error "fee:overflow"
    else .error "fee:insufficient_balance"

/-- How a balance lies in the state (Spec 13 §2.3): 16 bytes, the lowest first. Always as many, so an amount has one form. -/
def balanceRow (n : Nat) : ByteArray :=
  ⟨((List.range 16).map fun i => (n >>> (8 * i)).toUInt8).toArray⟩

theorem balanceRow_size (n : Nat) : (balanceRow n).size = 16 := by
  show ((List.range 16).map _).toArray.size = 16
  simp

end ChronologLedger
