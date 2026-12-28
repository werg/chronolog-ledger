import ChronologLedger.Rules

/-!
# Assets: what is known of each, and how much of it there is (`supply.rs`)

What there isn't yet of an asset is a lot too: that of the asset itself. A give from it makes some, a give to it destroys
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

/-- The lot that a give makes something from: all that isn't there yet. Whether there may be as much, `settleSupply` says. -/
def unmade (l : Ledgered) (x : SupplyOf) : Result Strike.Lot := do
  let _ ← checkSupply l.definitions x
  let n := match x.unit with
    | some u => if l.made x.resourceId u then 0 else 1
    | none => maxCirculating - 1 - (l.current x.resourceId).circulating
  .ok ⟨placeOf (assetPrincipal x.resourceId), assetOf x.what, n⟩
/-- More of an asset is its issuer's to make: `by_` is the asset, for whom its issuer speaks. Of a fixed one there is only what the transition that
    defines it makes. -/
def mayMint (l : Ledgered) (speaks : PrincipalId → Bool) (x : SupplyOf) (by_ : PrincipalId) : Result Unit :=
  match l.definitions x.resourceId with
  | none => .error "supply:unknown_resource"
  | some d => do
    require (d.mintedBy = .issuer ∨ x.resourceId ∈ l.brought.map (·.resourceId)) "supply:fixed"
    require (by_ = assetPrincipal x.resourceId ∧ speaks d.issuerPrincipalId = true) "supply:not_allowed"

/-! ## What gives make and destroy -/

/-- Whose it is then. What went back to a supply is nobody's any more. -/
def To.owner : To → PrincipalId
  | .account p => p
  | .supply x => assetPrincipal x.resourceId
/-- What a give from this source makes some of. -/
def mintsOf (sources : List Source) (from_ : Nat) : Option SupplyOf := sources[from_]?.bind (·.supply?)

/-! ## What a deal leaves of each supply -/

/-- How much of an asset gives make, in units if it is a collection, and how much they destroy. -/
def madeOf (r : ResourceId) (sources : List Source) (gs : List Give) : Nat :=
  (gs.map fun g => if (mintsOf sources g.from_).any (·.resourceId = r) then g.amount.val else 0).sum
def destroyedOf (r : ResourceId) (gs : List Give) : Nat :=
  (gs.map fun g => match g.to_ with | .supply x => if x.resourceId = r then g.amount.val else 0 | .account _ => 0).sum

/-- The assets whose supply is new afterwards: those defined here, and all that some is made or destroyed of. -/
def changedSupplies (l : Ledgered) (sources : List Source) (gs : List Give) : List ResourceId :=
  (l.brought.map (·.resourceId) ++ gs.filterMap (fun g => ((mintsOf sources g.from_).or g.to_.supply?).map (·.resourceId))).eraseDups

def settleSupply (l : Ledgered) (sources : List Source) (gs : List Give) (r : ResourceId) : Result SupplyRecord := do
  let s := l.current r
  let totalMinted := s.totalMinted + madeOf r sources gs
  let totalBurned := s.totalBurned + destroyedOf r gs
  let circulating := totalMinted - totalBurned
  require (totalMinted < 2^256 ∧ totalBurned < 2^256 ∧ circulating < maxCirculating ∧ ∀ d ∈ l.definitions r, ∀ m ∈ d.maxSupply, circulating ≤ m.val)
    "supply:too_large"
  .ok { resourceId := r, totalMinted, totalBurned, circulating }
def settleSupplies (l : Ledgered) (sources : List Source) (gs : List Give) : Result (List SupplyRecord) :=
  collect (settleSupply l sources gs) (changedSupplies l sources gs)

/-- The units that gives make. -/
def madeUnits (sources : List Source) (gs : List Give) : List (ResourceId × Digest32) :=
  gs.filterMap fun g => (mintsOf sources g.from_).bind fun x => x.unit.map (x.resourceId, ·)

end ChronologLedger
