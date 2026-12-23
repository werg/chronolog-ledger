import ChronologLedger.Kernel

/-!
# Where a history starts (`genesis.ts`)

A ledger may start with programs, definitions, account balances, objects and capabilities. The binder
runs `genesisState` before signing them. What it checks is enough: every state it returns satisfies the
invariants the theorems over runs start from (`genesis_sound`, `GenesisSound.lean`).
-/

namespace ChronologLedger

open CRL (Program)

/-- What somebody has at the start: so much of an asset, or one unit of a collection. -/
structure StartAccount where
  owner : PrincipalId
  supply : SupplyOf
  amount : U256
/-- What a genesis is called, as if it were a transaction. -/
def genesisId (logId : Digest32) (domainId : String) : Digest32 := prefixedHash "chronolog-ledger/genesis/v1" (logId ++ framedString domainId)

structure Genesis where
  logId : Digest32
  domainId : String
  programs : List Program := []
  resources : List ResourceDescriptor := []
  accounts : List StartAccount := []
  objects : List VersionedObject := []

def LedgerState.definition? (s : LedgerState) (r : ResourceId) : Option ResourceDescriptor :=
  s.definitions.find? (·.resourceId = r)

def startProgram (s : LedgerState) (p : Program) : Result LedgerState := do
  let ref ← recode "predicate:invalid_program" p.ref
  .ok { s with programs := put s.programs ref p }

def startResource (s : LedgerState) (d : ResourceDescriptor) : Result LedgerState := do
  checkDescriptor d
  require (∀ x ∈ s.definitions, x.resourceId ≠ d.resourceId) "resource:already_defined"
  require (∀ r ∈ d.policyPredicateRef, (s.programs.lookup r).isSome = true) "predicate:unknown_program"
  .ok { s with definitions := d :: s.definitions, supply := { resourceId := d.resourceId } :: s.supply }

def StartAccount.key (a : StartAccount) : AccountKey := (a.owner, a.supply.what)

/-- One of a unit that nobody has yet, or some of an asset of which its owner has none yet. -/
def StartAccount.isNew (a : StartAccount) (s : LedgerState) : Prop := match a.supply.unit with
  | some u => a.amount.val = 1 ∧ (a.supply.resourceId, u) ∉ s.units.map Prod.fst
  | none => 0 < a.amount.val ∧ look s.accounts a.key = none
instance (a : StartAccount) (s : LedgerState) : Decidable (a.isNew s) := by unfold StartAccount.isNew; split <;> infer_instance

/-- Count what somebody has at the start as made; `tx` is what the genesis is called. -/
def startAccount (tx : Digest32) (s : LedgerState) (a : StartAccount) : Result LedgerState := do
  let r := a.supply.resourceId
  let d ← checkSupply s.definition? a.supply
  require (a.isNew s) "account:malformed"
  let n := ((supplyOf s.supply r).getD { resourceId := r }).circulating + a.amount.val
  require (n < maxCirculating ∧ ∀ m ∈ d.maxSupply, n ≤ m.val) "supply:too_large"
  .ok { s with
    supply := { resourceId := r, totalMinted := n, circulating := n } :: s.supply.filter (·.resourceId ≠ r)
    units := (a.supply.unit.map fun u => ((r, u), tx)).toList ++ s.units
    accounts := put s.accounts a.key a.amount.val }

/-- The row of a capability the ledger starts with: a root its grantor or issuer may revoke. -/
def startGrant (s : LedgerState) (o : VersionedObject) : Result Grants :=
  match o.capability with
  | none => .ok s.grants
  | some c => do
    checkCapabilityShape c
    require (c.lineage = []) "object:invalid_genesis"
    let revoker ← rootRevoker s.definition? c.spec
    require (c.giver = revoker) "capability:malformed"
    .ok (put s.grants (c.giver, o.ref.objectId) (issued c revoker))

def startObject (s : LedgerState) (o : VersionedObject) : Result LedgerState := do
  require (o.domainId = s.domainId ∧ s.object? o.ref.objectId = none ∧ o.ref.version = 0 ∧
    (∀ dom ∈ (match o.ownership with | .sharedByPredicate d _ _ => some d | _ => none), dom = s.domainId)) "object:invalid_genesis"
  require (∀ r ∈ o.ownership.program, (s.programs.lookup r).isSome = true) "predicate:unknown_program"
  let _ ← decodeLedgerCbor o.datum
  require (o.datum.size ≤ maxDatumBytes) "codec:byte_limit"
  let bytes ← encodeLedgerCbor o.encode
  let _ ← decodeAs Read.versionedObject bytes
  let grants ← startGrant s o
  .ok { s with objects := o :: s.objects, grants }

def genesisState (g : Genesis) : Result LedgerState := do
  let s ← steps startProgram { logId := g.logId, domainId := g.domainId } g.programs
  let s ← steps startResource s g.resources
  let s ← steps (startAccount (genesisId g.logId g.domainId)) s g.accounts
  steps startObject s g.objects

end ChronologLedger
