import ChronologLedger.Kernel

/-!
# Where a history starts (`genesis.ts`)

A ledger may start with programs, definitions, account balances, objects and capabilities. The binder
runs `genesisState` before signing them. What it checks is enough: every state it returns satisfies the
invariants the theorems over runs start from (`genesis_sound`, `GenesisSound.lean`).
-/

namespace ChronologLedger

open CRL (Program)

structure Genesis where
  logId : Digest32
  domainId : String
  programs : List Program := []
  resources : List ResourceDescriptor := []
  accounts : List Withdrawal := []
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

/-- Count an entry the ledger starts with as minted; `mint` is the transaction its units came from. -/
def startEntry (mint : Digest32) (s : LedgerState) (e : ResourceEntry) : Result LedgerState := do
  let x := (supplyOf s.supply e.resourceId).getD { resourceId := e.resourceId }
  let n := x.circulating + e.quantity
  require (n < 2^256) "conservation:u256_overflow"
  require (n < maxCirculating) "conservation:supply_too_large"
  require (∀ d ∈ s.definition? e.resourceId, ∀ m ∈ d.maxSupply, n ≤ m.val) "conservation:cap_exceeded"
  require (e.unitIds.Nodup ∧ ∀ u ∈ e.unitIds, (e.resourceId, u) ∉ s.units.map Prod.fst) "conservation:unit_already_minted"
  .ok { s with
    supply := putSupply s.supply { x with resourceId := e.resourceId, totalMinted := n, circulating := n }
    units := e.unitIds.map (fun u => ((e.resourceId, u), mint)) ++ s.units }

/-- What a ledger starts with is of resources it knows, and of their kind. -/
def startEntries (s : LedgerState) (es : List ResourceEntry) : Result Unit := do
  checkEntries es
  each (checkKind s.definition?) es

def startAccount (s : LedgerState) (w : Withdrawal) : Result LedgerState := do
  require (look s.accounts w.account = none) "account:malformed"
  startEntries s [w.entry]
  let t ← startEntry ByteArray.empty s w.entry
  .ok { t with accounts := (w.account, w.amount) :: t.accounts }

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
    (∀ dom ∈ (match o.ownership with | .sharedByPredicate d _ _ => some d | _ => none), dom = s.domainId) ∧
    (o.capability.isSome = true → o.resources = []) ∧ o.resources.length ≤ maxObjectResources) "object:invalid_genesis"
  require (∀ r ∈ o.ownership.program, (s.programs.lookup r).isSome = true) "predicate:unknown_program"
  let _ ← decodeLedgerCbor o.datum
  require (o.datum.size ≤ maxDatumBytes) "codec:byte_limit"
  let bytes ← encodeLedgerCbor o.encode
  let _ ← decodeAs Read.versionedObject bytes
  let grants ← startGrant s o
  startEntries s o.resources
  let t ← steps (startEntry o.createdTxId) s o.resources
  .ok { t with objects := o :: t.objects, grants }

def genesisState (g : Genesis) : Result LedgerState := do
  let s ← steps startProgram { logId := g.logId, domainId := g.domainId } g.programs
  let s ← steps startResource s g.resources
  let s ← steps startAccount s g.accounts
  steps startObject s g.objects

end ChronologLedger
