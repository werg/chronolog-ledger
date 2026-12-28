import ChronologLedger.Accounts

/-!
# Freezing, chosen by each asset (`crates/rules/src/freezing.rs`; Spec 13 §6, Spec 03 §2.2)

Whoever defines an asset may say who can freeze what others have of it, once and for good, and its id tells that there is somebody. Nothing that a frozen
account has of the asset leaves it. The freezer can't take it either.
-/

namespace ChronologLedger

def maxFreezes : Nat := 8
abbrev FrozenRows := List (AccountKey × Frozen)

/-- Each account once, and nobody named without need. -/
def checkFreezeShapes (o : Own) : Result Unit :=
  require ((o.freezes.map fun f => frozenId f.owner f.of_.what).Nodup ∧ o.holders.Nodup ∧ ∀ h ∈ o.holders, canFreeze h.2 = true) "freeze:malformed"

/-- What its owner gave out of their hands until a day that hasn't come: only those whom its terms name can take it. -/
def isBound (today : Nat) (r : Rows.Row) : Prop := r.bound = true ∧ today < r.until_
instance (today : Nat) (r : Rows.Row) : Decidable (isBound today r) := by unfold isBound; infer_instance
/-- Whose a row is, and what lies in it. -/
def holderOf (r : Rows.Row) : AccountKey := (principalOf r.owner, resourceOf r.what)
/-- That a take leaves the row's owner what it takes, free of any terms. -/
def staysWith (k : AccountKey) (t : Go) : Prop := t.to_ = .one k.1 ∧ t.laid = none
instance (k : AccountKey) (t : Go) : Decidable (staysWith k t) := by unfold staysWith; infer_instance

/-- Whether the source itself says whose it is. -/
def namesOwner : RowSource → Bool
  | .balance _ => true
  | _ => false

/-- Holders whose freezable non-bound row had anything leave or attach terms (Spec 03 §2.2 `BookToRules.left`). -/
def leftHolders (d : Deal) (rows : Rows.State) (ts : List Go) (today : Nat) : List AccountKey :=
  ((d.sources.zip rows).zipIdx.filterMap fun ((src, r), i) =>
    let k := holderOf r
    if src.supply?.isSome = true ∨ canFreeze k.2 = false ∨ isBound today r then none
    else if (∀ t ∈ ts, t.row = i → staysWith k t) then none
    else some k).eraseDups

def checkFrozenRow (frozen : FrozenRows) (o : Own) (ts : List Go) (today : Nat) (x : (RowSource × Rows.Row) × Nat) : Result Unit :=
  let k := holderOf x.1.2
  if x.1.1.supply?.isSome = true ∨ canFreeze k.2 = false ∨ isBound today x.1.2 ∨ (∀ t ∈ ts, t.row = x.2 → staysWith k t) then .ok () else do
    require (namesOwner x.1.1 = true ∨ k ∈ o.holders) "freeze:holder_not_named"
    require ((look frozen k).isNone = true) "asset:frozen"
/-- Nothing leaves a frozen account, and nothing is attached to what it has. -/
def checkFrozen (frozen : FrozenRows) (d : Deal) (o : Own) (rows : Rows.State) (ts : List Go) (today : Nat) : Result Unit :=
  each (checkFrozenRow frozen o ts today) (d.sources.zip rows).zipIdx

/-- What a freeze or a release writes, on the word of the asset's freezer. -/
def settleFreeze (frozen : FrozenRows) (defs : Definitions) (decides : PrincipalId → Bool) (nowMs : Nat) (f : Freeze) : Result (AccountKey × Option Frozen) := do
  let d ← checkSupply defs f.of_
  match d.freezer with
  | none => .error "freeze:not_freezable"
  | some who => do
    require (decides who = true) "freeze:not_allowed"
    require (f.freeze = true ∨ (look frozen f.key).isSome = true) "freeze:not_frozen"
    .ok (f.key, if f.freeze then some ⟨nowMs, f.reason⟩ else none)
def writeFrozen (all : FrozenRows) (x : AccountKey × Option Frozen) : FrozenRows := match x.2 with
  | some f => put all x.1 f
  | none => all.filter (·.1 ≠ x.1)

end ChronologLedger
