import ChronologLedger.Rules

/-!
# Assets: what is known of each, and how much of it there is (`supply.rs`)

What there isn't yet of an asset is a row too: that of the asset itself. A take from it makes some, a take to it destroys
some, and nothing else changes how much there is. A unit of a collection is an asset by itself, of which there is one, and it
is made once.
-/

namespace ChronologLedger

abbrev Definitions := ResourceId → Option ResourceDescriptor

/-- The rules a definition meets wherever it comes from. -/
def checkDescriptor (d : ResourceDescriptor) : Result Unit :=
  require (d.maxSupply.isSome = decide (d.supplyPolicy = .capped) ∧ (d.fungible = true ∨ d.displayDecimals = 0) ∧
    (d.policyPredicateRef = none → d.supplyPolicy ≠ .predicateControlled))
    "resource:invalid_descriptor"

/-- What is read of the state. -/
structure Ledgered where
  definitions : Definitions
  supply : List SupplyRecord
  /-- Every unit ever made. -/
  units : List (ResourceId × Digest32)

def supplyOf (records : List SupplyRecord) (r : ResourceId) : Option SupplyRecord :=
  records.find? (·.resourceId = r)
/-- The record of an asset, which begins with nothing. -/
def Ledgered.current (l : Ledgered) (r : ResourceId) : SupplyRecord := (supplyOf l.supply r).getD { resourceId := r }

/-- What there is of an asset stays below this, so that no balance can become too large (Spec 14 §3). -/
abbrev maxCirculating : Nat := 2^128

/-- That what a transition makes or destroys is known here, and counted like this. -/
def checkSupply (defs : Definitions) (x : SupplyOf) : Result ResourceDescriptor :=
  match defs x.resourceId with
  | none => .error "supply:unknown_resource"
  | some d => require (x.unit.isSome = !d.fungible) "supply:wrong_kind" >>= fun _ => .ok d

/-- The row that a take makes something from: all that isn't there yet. Whether there may be as much, `settleSupply` says. -/
def unmade (l : Ledgered) (b : IntentBody) (x : SupplyOf) : Result Rows.Row := do
  let d ← checkSupply l.definitions x
  require (d.supplyPolicy = .fixed → ∃ d ∈ b.definitions, d.resourceId = x.resourceId) "supply:fixed"
  let n := match x.unit with
    | some u => if (x.resourceId, u) ∈ l.units then 0 else 1
    | none => maxCirculating - 1 - (l.current x.resourceId).circulating
  .ok (Rows.plain (placeOf (assetPrincipal x.resourceId)) (assetOf x.what) n)

/-! ## Takes with everybody they name -/

/-- Where a take goes, once the contracts that the transition makes have their names. -/
inductive Dest where
  | one (p : PrincipalId)
  | supply (x : SupplyOf)
  deriving DecidableEq
/-- Whose it is then. What went back to a supply is nobody's any more. -/
def Dest.owner : Dest → PrincipalId
  | .one p => p
  | .supply x => assetPrincipal x.resourceId

structure Go where
  row : Nat
  amount : U256
  by_ : PrincipalId
  to_ : Dest
  laid : Option Laying
  /-- What it makes some of. -/
  mints : Option SupplyOf

/-- What it makes or destroys some of. It never does both. -/
def Go.supply (t : Go) : Option SupplyOf := t.mints.or (match t.to_ with | .supply x => some x | .one _ => none)

/-- The principal of the contract that output `i` makes. -/
def madeBy (outputs : List VersionedObject) (i : Nat) : PrincipalId :=
  ((outputs[i]?).map fun o => objectPrincipal o.ref.objectId).getD ByteArray.empty
def resolvePlace (outputs : List VersionedObject) (p : Rows.Place) : Rows.Place :=
  match placeOutput p with | some i => placeOf (madeBy outputs i) | none => p
def Laying.resolve (outputs : List VersionedObject) (l : Laying) : Laying :=
  { l with terms := { l.terms with by_ := l.terms.by_.map (resolvePlace outputs), only := l.terms.only.map (resolvePlace outputs) } }

def RowTake.go (b : IntentBody) (outputs : List VersionedObject) (t : RowTake) : Go where
  row := t.row
  amount := t.amount
  by_ := t.by_
  to_ := match t.to_ with | .one p => .one p | .output i => .one (madeBy outputs i) | .supply x => .supply x
  laid := t.laid.map (·.resolve outputs)
  mints := match b.sources[t.row]? with | some (.supply x) => some x | _ => none
def IntentBody.gos (b : IntentBody) (outputs : List VersionedObject) : List Go := b.takes.map (·.go b outputs)

/-! ## What a deal leaves of each supply -/

/-- How much of an asset takes make, in units if it is a collection, and how much they destroy. -/
def madeOf (r : ResourceId) (ts : List Go) : Nat :=
  (ts.map fun t => if t.mints.any (·.resourceId = r) then t.amount.val else 0).sum
def destroyedOf (r : ResourceId) (ts : List Go) : Nat :=
  (ts.map fun t => match t.to_ with | .supply x => if x.resourceId = r then t.amount.val else 0 | .one _ => 0).sum

/-- The assets whose supply is new afterwards: those defined here, and all that some is made or destroyed of. -/
def changedSupplies (b : IntentBody) (ts : List Go) : List ResourceId :=
  (b.definitions.map (·.resourceId) ++ ts.filterMap (·.supply.map (·.resourceId))).eraseDups

def settleSupply (l : Ledgered) (ts : List Go) (r : ResourceId) : Result SupplyRecord := do
  let s := l.current r
  let totalMinted := s.totalMinted + madeOf r ts
  let totalBurned := s.totalBurned + destroyedOf r ts
  let circulating := totalMinted - totalBurned
  require (totalMinted < 2^256 ∧ totalBurned < 2^256 ∧ circulating < maxCirculating ∧ ∀ d ∈ l.definitions r, ∀ m ∈ d.maxSupply, circulating ≤ m.val)
    "supply:too_large"
  .ok { resourceId := r, totalMinted, totalBurned, circulating }
def settleSupplies (l : Ledgered) (b : IntentBody) (ts : List Go) : Result (List SupplyRecord) := collect (settleSupply l ts) (changedSupplies b ts)

/-- The units that takes make. -/
def madeUnits (ts : List Go) : List (ResourceId × Digest32) := ts.filterMap fun t => t.mints.bind fun x => x.unit.map (x.resourceId, ·)

end ChronologLedger
