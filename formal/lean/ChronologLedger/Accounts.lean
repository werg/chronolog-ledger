import ChronologLedger.Supply
import ChronologLedger.Order
import ChronologLedger.Topics

/-!
# Accounts (`accounts.rs`, `gives.rs`; Spec 03 §2.1)

All value lies in accounts: what somebody has of each asset. What there isn't yet of an asset is a lot of the asset's own. A
transition changes them by gives alone, all of them or none, as `Strike.lean` has it.
-/

namespace ChronologLedger

abbrev Accounts := List (AccountKey × Nat)

/-- What an account holds; one without a row holds nothing. -/
def balanceOf (a : Accounts) (k : AccountKey) : Nat := (look a k).getD 0

/-- Write a balance. An empty account keeps no row. -/
def setBalance (a : Accounts) (k : AccountKey) (n : Nat) : Accounts :=
  if n = 0 then a.filter (·.1 ≠ k) else put a k n

/-! ## Stage 1: shapes -/

def maxFrom : Nat := 32
def maxWants : Nat := 16
/-- Something, and no more than there can be of anything. -/
def amountShape (n : U256) : Prop := 0 < n.val ∧ n.val < 2^128
instance (n : U256) : Decidable (amountShape n) := by unfold amountShape; infer_instance
/-- What goes back to a supply does not come from one, and is nobody's due. -/
def giveShape (sources : List Source) (g : Give) : Prop :=
  g.from_ < sources.length ∧ amountShape g.amount ∧ (g.to_.supply?.isSome = true → mintsOf sources g.from_ = none ∧ g.owed = false)
instance (sources : List Source) (g : Give) : Decidable (giveShape sources g) := by unfold giveShape; infer_instance
/-- Every source once, and every give and want of something. -/
def checkDealShapes (d : Deal) : Result Unit :=
  require (d.sources.Nodup ∧ (∀ g ∈ d.gives, giveShape d.sources g) ∧ ∀ w ∈ d.wants, amountShape w.amount) "deal:malformed"

/-! ## Stage 3: what lies where the deal gives from -/

def loadSource (l : Ledgered) (a : Accounts) : Source → Result Strike.Lot
  | .account k => .ok ⟨placeOf k.1, assetOf k.2, balanceOf a k⟩
  | .supply x => unmade l x
/-- What goes back to a supply is of that supply. -/
def checkGone (defs : Definitions) (lots : Strike.State) (g : Give) : Result Unit := match g.to_ with
  | .account _ => .ok ()
  | .supply x => checkSupply defs x >>= fun _ => require (∀ q ∈ lots[g.from_]?, q.what = assetOf x.what) "supply:wrong_asset"
/-- What lies where the deal gives from, with what the signers destroy checked against it. -/
def loadSources (l : Ledgered) (sources : List Source) (a : Accounts) (gives : List Give) : Result Strike.State := do
  let lots ← collect (loadSource l a) sources
  each (checkGone l.definitions lots) gives
  .ok lots

/-! ## Stage 5: the deal -/

/-- A give as the laws have it. -/
def Give.law (g : Give) : Strike.Give := { from_ := g.from_, to := placeOf g.to_.owner, n := g.amount.val, owed := g.owed }
def Want.law (w : Want) : Strike.Place × Strike.Asset × Nat := (placeOf w.to_, assetOf w.of_, w.amount.val)
/-- All gives are carried out, or none, and everybody gets what was wanted for them. Gives the lots there were, with what is left in each, and then those that the
    gives leave. That whoever gives has said so, stage 3 has looked at (`checkGiver`) and what the accounts answered (`hearGive`): here they are all who have lots. -/
def deal (lots : Strike.State) (wants : List Want) (gives : List Give) : Result Strike.State :=
  match Strike.okB lots (lots.map (·.owner)) (wants.map Want.law) (gives.map Give.law) with
  | some after => .ok after
  | none => .error (if (Strike.moves lots (gives.map Give.law)).isNone then "deal:too_little" else "deal:underpaid")
/-- **What the kernel lets through is what the laws speak of.** -/
theorem deal_is_ok {lots ws gs after} (h : deal lots ws gs = .ok after) :
    ∃ wants, Strike.Ok lots (lots.map (·.owner)) wants (gs.map Give.law) after := by
  unfold deal at h
  split at h
  · rename_i s e; cases h; exact Strike.okB_is_ok e
  · cases h

/-- What a give takes out of an account. -/
def Give.drawn (sources : List Source) (g : Give) : List (AccountKey × Nat) := match sources[g.from_]? with
  | some (.account k) => [(k, g.amount.val)]
  | _ => []
/-- What it pays into one. `lots`: those at `sources`. -/
def Give.credits (lots : Strike.State) (g : Give) : List (AccountKey × Nat) := match lots[g.from_]?, g.to_ with
  | some q, .account p => [((p, resourceOf q.what), g.amount.val)]
  | _, _ => []
/-- What a list of payments comes to for an account. -/
def paidInto (ps : List (AccountKey × Nat)) (k : AccountKey) : Nat := (ps.map fun p => if p.1 = k then p.2 else 0).sum
def takenOut (sources : List Source) (gs : List Give) : AccountKey → Nat := paidInto (gs.flatMap (·.drawn sources))
def paidIn (lots : Strike.State) (gs : List Give) : AccountKey → Nat := paidInto (gs.flatMap (·.credits lots))

/-- The accounts a transition touches, in the order in which its gives first take from one and give to one. -/
def touchedAccounts (sources : List Source) (lots : Strike.State) (gs : List Give) : List AccountKey :=
  (gs.flatMap fun g => (g.drawn sources ++ g.credits lots).map Prod.fst).eraseDups
/-- The balances a deal leaves. It takes no more than there was (`deal`). -/
def settleAccounts (a : Accounts) (sources : List Source) (lots : Strike.State) (gs : List Give) : Accounts :=
  (touchedAccounts sources lots gs).foldl (fun t k => setBalance t k (balanceOf a k - takenOut sources gs k + paidIn lots gs k)) a

end ChronologLedger
