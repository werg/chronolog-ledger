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
  require (d.fungible = true ∨ d.displayDecimals = 0) "resource:invalid_descriptor"

/-- What is read of assets: those the transition defines, then the state. -/
structure Ledgered where
  brought : List ResourceDescriptor
  old : List ResourceDescriptor
  supply : List SupplyRecord
  /-- Every unit ever made. -/
  made : ResourceId → Digest32 → Bool
def Ledgered.definitions (l : Ledgered) : Definitions := fun r => (l.brought ++ l.old).find? (·.resourceId = r)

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
def unmade (l : Ledgered) (x : SupplyOf) : Result Rows.Row := do
  let _ ← checkSupply l.definitions x
  let n := match x.unit with
    | some u => if l.made x.resourceId u then 0 else 1
    | none => maxCirculating - 1 - (l.current x.resourceId).circulating
  .ok (Rows.plain (placeOf (assetPrincipal x.resourceId)) (assetOf x.what) n)
/-- More of an asset is its issuer's to make: `by_` is the asset, for whom its issuer speaks. Of a fixed one there is only what the transition that
    defines it makes. -/
def mayMint (l : Ledgered) (speaks : PrincipalId → Bool) (x : SupplyOf) (by_ : PrincipalId) : Result Unit :=
  match l.definitions x.resourceId with
  | none => .error "supply:unknown_resource"
  | some d => do
    require (d.mintedBy = .issuer ∨ x.resourceId ∈ l.brought.map (·.resourceId)) "supply:fixed"
    require (by_ = assetPrincipal x.resourceId ∧ speaks d.issuerPrincipalId = true) "supply:not_allowed"

/-! ## Takes with everybody they name -/

/-- Where a take goes, once the things that begin with the transition have their names. -/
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
  owed : Bool
  /-- What it makes some of. -/
  mints : Option SupplyOf
  /-- The number of the row that it lays. -/
  place : Nat

/-- What it makes or destroys some of. It never does both. -/
def Go.supply (t : Go) : Option SupplyOf := t.mints.or (match t.to_ with | .supply x => some x | .one _ => none)

def resolvePlace (tx : Digest32) (p : Rows.Place) : Rows.Place :=
  match placeAsk p with | some i => placeOf (thingId tx i) | none => p
def Laying.resolve (tx : Digest32) (l : Laying) : Laying :=
  { l with terms := { l.terms with by_ := l.terms.by_.map (resolvePlace tx), only := l.terms.only.map (resolvePlace tx) } }

/-- What a take from this source makes some of. -/
def mintsOf (sources : List RowSource) (row : Nat) : Option SupplyOf := sources[row]?.bind (·.supply?)
/-- Take `i` of the signers. -/
def RowTake.go (sources : List RowSource) (tx : Digest32) (t : RowTake × Nat) : Go where
  row := t.1.row
  amount := t.1.amount
  by_ := t.1.by_
  to_ := match t.1.to_ with | .one p => .one p | .ask i => .one (thingId tx i) | .supply x => .supply x
  laid := t.1.laid.map (·.resolve tx)
  owed := t.1.owed
  mints := mintsOf sources t.1.row
  place := t.2
def Deal.gos (d : Deal) (tx : Digest32) : List Go := d.takes.zipIdx.map (RowTake.go d.sources tx)

/-! ## What a deal leaves of each supply -/

/-- How much of an asset takes make, in units if it is a collection, and how much they destroy. -/
def madeOf (r : ResourceId) (ts : List Go) : Nat :=
  (ts.map fun t => if t.mints.any (·.resourceId = r) then t.amount.val else 0).sum
def destroyedOf (r : ResourceId) (ts : List Go) : Nat :=
  (ts.map fun t => match t.to_ with | .supply x => if x.resourceId = r then t.amount.val else 0 | .one _ => 0).sum

/-- The assets whose supply is new afterwards: those defined here, and all that some is made or destroyed of. -/
def changedSupplies (l : Ledgered) (ts : List Go) : List ResourceId :=
  (l.brought.map (·.resourceId) ++ ts.filterMap (·.supply.map (·.resourceId))).eraseDups

def settleSupply (l : Ledgered) (ts : List Go) (r : ResourceId) : Result SupplyRecord := do
  let s := l.current r
  let totalMinted := s.totalMinted + madeOf r ts
  let totalBurned := s.totalBurned + destroyedOf r ts
  let circulating := totalMinted - totalBurned
  require (totalMinted < 2^256 ∧ totalBurned < 2^256 ∧ circulating < maxCirculating ∧ ∀ d ∈ l.definitions r, ∀ m ∈ d.maxSupply, circulating ≤ m.val)
    "supply:too_large"
  .ok { resourceId := r, totalMinted, totalBurned, circulating }
def settleSupplies (l : Ledgered) (ts : List Go) : Result (List SupplyRecord) := collect (settleSupply l ts) (changedSupplies l ts)

/-- The units that takes make. -/
def madeUnits (ts : List Go) : List (ResourceId × Digest32) := ts.filterMap fun t => t.mints.bind fun x => x.unit.map (x.resourceId, ·)

end ChronologLedger
