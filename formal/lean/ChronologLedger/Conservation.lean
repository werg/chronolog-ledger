import ChronologLedger.Rules

/-!
# Stage 4: conservation, independent of every predicate (`conservation.ts`)

For each fungible resource, consumed plus withdrawn plus minted equals created plus burned, where
what is created includes payments into accounts; for each unit, the same
with every side at most one. Supply follows the deltas, stays within the definition and below 2^128. No unit is
ever minted twice.

What a resource is matters only where some of it is made or goes. What is only moved was made once, as what it is, so
whoever moves it need not name its definition (Spec 14 §2), and what never was made does not balance.

A side of the balance is the list of its entries. Every sum over it is a function of that list, so
what the check compared is what the theorems speak about.
-/

namespace ChronologLedger

/-- The fungible amount of `r` in a list of entries. -/
def amountOf (r : ResourceId) (es : List ResourceEntry) : Nat :=
  (es.map fun e => if e.resourceId = r then (match e.holding with | .amount n => n.val | .units _ => 0) else 0).sum

/-- Every unit of `r` in a list of entries, with repetition. -/
def unitsOf (r : ResourceId) (es : List ResourceEntry) : List Digest32 :=
  es.flatMap fun e => if e.resourceId = r then e.unitIds else []

/-- How much of `r` a list of entries holds: its amount, or its number of units. -/
def quantityOf (r : ResourceId) (es : List ResourceEntry) : Nat :=
  (es.map fun e => if e.resourceId = r then e.quantity else 0).sum

abbrev Definitions := ResourceId → Option ResourceDescriptor
def maxEntryUnits : Nat := 16

/-- The rules a definition meets wherever it comes from. -/
def checkDescriptor (d : ResourceDescriptor) : Result Unit :=
  require (d.maxSupply.isSome = decide (d.supplyPolicy = .capped) ∧ (d.fungible = true ∨ d.displayDecimals = 0) ∧
    (d.policyPredicateRef = none → d.supplyPolicy ≠ .predicateControlled))
    "resource:invalid_descriptor"

def checkEntry (previous : Option ResourceEntry) (e : ResourceEntry) : Result Unit := do
  require (∀ p ∈ previous, p.resourceId ≠ e.resourceId) "conservation:duplicate_resource"
  require (∀ p ∈ previous, bytesLT p.resourceId e.resourceId = true) "conservation:unsorted_resources"
  match e.holding with
  | .amount n => require (0 < n.val) "conservation:zero_dust"
  | .units us => do
    require (0 < us.length) "conservation:zero_dust"
    require (us.length ≤ maxEntryUnits ∧ strictlySorted bytesLT us = true) "conservation:unsorted_units"

/-- Entries are sorted by resource, one each, and hold something. -/
def checkEntries (es : List ResourceEntry) : Result Unit :=
  each (fun p => checkEntry p.1 p.2) ((none :: es.map some).zip es)

/-- Whether what is made or goes is of a resource there is, and of its kind. -/
def checkKind (defs : Definitions) (e : ResourceEntry) : Result Unit :=
  match defs e.resourceId with
  | none => .error "conservation:unknown_resource"
  | some d => require (d.fungible = match e.holding with | .amount _ => true | .units _ => false) "conservation:wrong_kind"

/-- Add an entry to one side of the balance. An entry holds an amount or units, so one of the two
    rules is about nothing. -/
def addSide (side : List ResourceEntry) (e : ResourceEntry) : Result (List ResourceEntry) := do
  require (amountOf e.resourceId side + amountOf e.resourceId [e] < 2^256) "conservation:u256_overflow"
  require (e.unitIds.Nodup ∧ ∀ u ∈ e.unitIds, u ∉ unitsOf e.resourceId side) "conservation:duplicate_unit"
  .ok (side ++ [e])

/-- What stage 4 reads of the state. -/
structure Ledgered where
  definitions : Definitions
  supply : List SupplyRecord
  /-- Every unit ever minted. -/
  units : List (ResourceId × Digest32)

def supplyOf (records : List SupplyRecord) (r : ResourceId) : Option SupplyRecord :=
  records.find? (·.resourceId = r)

/-- Replace a resource's record in place, or add it at the end. -/
def putSupply : List SupplyRecord → SupplyRecord → List SupplyRecord
  | [], s => [s]
  | x :: xs, s => if x.resourceId = s.resourceId then s :: xs else x :: putSupply xs s

structure Balance where
  left : List ResourceEntry
  right : List ResourceEntry
  supply : List SupplyRecord
  minted : List (ResourceId × Digest32)

/-- The record a delta changes: this transition's own, else the state's. -/
def currentSupply (l : Ledgered) (changed : List SupplyRecord) (r : ResourceId) : SupplyRecord :=
  ((supplyOf changed r).or (supplyOf l.supply r)).getD { resourceId := r }

def applyDelta (l : Ledgered) (b : IntentBody) (a : Balance) (d : ResourceDelta) : Result Balance := do
  let e := d.entry
  let r := e.resourceId
  checkEntries [e]
  checkKind l.definitions e
  require ((l.definitions r).any (·.supplyPolicy = .fixed) = true → (∃ x ∈ b.definitions, x.resourceId = r) ∧ d.mint = true)
    "conservation:supply_fixed"
  let s := currentSupply l a.supply r
  if d.mint then
    require (s.totalMinted + e.quantity < 2^256) "conservation:u256_overflow"
    require (∀ u ∈ e.unitIds, (r, u) ∉ l.units) "conservation:unit_already_minted"
    let left ← addSide a.left e
    return { a with
      left, supply := putSupply a.supply { s with resourceId := r, totalMinted := s.totalMinted + e.quantity },
      minted := a.minted ++ e.unitIds.map (r, ·) }
  else
    require (s.totalBurned + e.quantity < 2^256) "conservation:u256_overflow"
    let right ← addSide a.right e
    return { a with right, supply := putSupply a.supply { s with resourceId := r, totalBurned := s.totalBurned + e.quantity } }

/-- What circulates of a resource stays below this, so that no balance can become too large (Spec 14 §3). -/
abbrev maxCirculating : Nat := 2^128

/-- Close a changed record: what circulates is what was minted and not burned, within the cap. -/
def closeSupply (defs : Definitions) (s : SupplyRecord) : Result SupplyRecord := do
  require (s.totalBurned ≤ s.totalMinted) "conservation:mismatch"
  let circulating := s.totalMinted - s.totalBurned
  require (circulating < maxCirculating) "conservation:supply_too_large"
  require (∀ d ∈ defs s.resourceId, ∀ m ∈ d.maxSupply, circulating ≤ m.val) "conservation:cap_exceeded"
  return { s with circulating }

/-- Both sides hold the same of everything either side names. -/
def Balanced (left right : List ResourceEntry) : Prop :=
  ∀ e ∈ left ++ right, amountOf e.resourceId left = amountOf e.resourceId right ∧
    ∀ u ∈ e.unitIds, (unitsOf e.resourceId left).count u = (unitsOf e.resourceId right).count u
instance (l r : List ResourceEntry) : Decidable (Balanced l r) := by unfold Balanced; infer_instance

/-- A withdrawal counts as an entry consumed. -/
def takeOut (left : List ResourceEntry) (w : Withdrawal) : Result (List ResourceEntry) := addSide left w.entry

def checkConservation (l : Ledgered) (b : IntentBody) (inputs : List VersionedObject) : Result Balance := do
  each (fun o : VersionedObject => checkEntries o.resources) inputs
  each (fun o : ProposedObject => checkEntries o.resources) b.proposedOutputs
  let consumed ← steps addSide [] (inputs.flatMap (·.resources))
  let left ← steps takeOut consumed b.withdrawals
  let right ← steps addSide [] (b.proposedOutputs.flatMap (·.resources))
  let start : List SupplyRecord := b.definitions.map fun d => { resourceId := d.resourceId }
  let a ← steps (applyDelta l b) ⟨left, right, start, []⟩ b.resourceDeltas
  let supply ← collect (closeSupply l.definitions) a.supply
  require (Balanced a.left a.right) "conservation:mismatch"
  return { a with supply }

end ChronologLedger
