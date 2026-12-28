import ChronologLedger.Accounts

/-!
# Freezing, chosen by each asset (`crates/rules/src/freezing.rs`; Spec 13 §6, Spec 03 §2.2)

Whoever defines an asset may say who can freeze what others have of it, once and for good, and its id tells that there is somebody. Nothing that a frozen
account has of the asset leaves it. The freezer can't take it either.
-/

namespace ChronologLedger

def maxFreezes : Nat := 8
abbrev FrozenRows := List (AccountKey × Frozen)

/-- Each account once. -/
def checkFreezeShapes (o : Own) : Result Unit :=
  require (o.freezes.map fun f => frozenId f.owner f.of_.what).Nodup "freeze:malformed"

/-- Each account and freezable asset in it from which the gives send something to somebody else, each once (`compute_left_holders`). -/
def leftHolders (sources : List Source) (gs : List Give) : List AccountKey :=
  (sources.zipIdx.filterMap fun (x, i) => match x with
    | .account k => if canFreeze k.2 = true ∧ ∃ g ∈ gs, g.from_ = i ∧ g.to_ ≠ .account k.1 then some k else none
    | .supply _ => none).eraseDups
/-- Nothing leaves a frozen account for another's. -/
def checkFrozen (frozen : FrozenRows) (sources : List Source) (gs : List Give) : Result Unit :=
  each (fun k => require ((look frozen k).isNone = true) "asset:frozen") (leftHolders sources gs)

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
