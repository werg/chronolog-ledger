import ChronologLedger.Kernel

/-!
# Where a history starts (`genesis.rs`)

A ledger may start with programs, things with their state, definitions and account balances. What `genesisState` checks
is enough: every state it returns satisfies the invariants the theorems over runs start from (`genesis_sound`, `GenesisSound.lean`).
-/

namespace ChronologLedger

/-- What somebody has at the start: so much of an asset, or one unit of a collection. -/
structure StartAccount where
  owner : PrincipalId
  supply : SupplyOf
  amount : U256
structure StartThing where
  id : PrincipalId
  program : Digest32
  state : List (ByteArray × ByteArray)
/-- What a genesis is called, as if it were a transaction. -/
def genesisId (logId : Digest32) (domainId : String) : Digest32 := prefixedHash "chronolog-ledger/genesis/v1" (logId ++ framedString domainId)

structure Genesis where
  logId : Digest32
  domainId : String
  programs : List ByteArray := []
  things : List StartThing := []
  resources : List ResourceDescriptor := []
  accounts : List StartAccount := []

def LedgerState.definition? (s : LedgerState) (r : ResourceId) : Option ResourceDescriptor :=
  s.definitions.find? (·.resourceId = r)

def startProgram (s : LedgerState) (p : ByteArray) : Result LedgerState := do
  require (isProgram p = true) "program:invalid"
  .ok { s with programs := put s.programs (programName p) p }

def startThing (s : LedgerState) (t : StartThing) : Result LedgerState := do
  require ((s.programs.lookup t.program).isSome = true) "ask:unknown_program"
  require (strictlySorted bytesLT (t.state.map Prod.fst) = true ∧
    ∀ x ∈ t.state, 0 < x.1.size ∧ x.1.size ≤ maxKeyBytes ∧ 0 < x.2.size ∧ x.2.size ≤ maxValueBytes) "thing:malformed"
  .ok { s with said := ((t.id, .empty), t.program) :: t.state.map (fun (k, v) => ((t.id, k), v)) ++ s.said }

def startResource (s : LedgerState) (d : ResourceDescriptor) : Result LedgerState := do
  checkDescriptor d
  require (∀ x ∈ s.definitions, x.resourceId ≠ d.resourceId) "resource:already_defined"
  .ok { s with definitions := d :: s.definitions, supply := { resourceId := d.resourceId } :: s.supply }

def StartAccount.key (a : StartAccount) : AccountKey := (a.owner, a.supply.what)

/-- One of a unit that nobody has yet, or some of an asset of which its owner has none yet. -/
def StartAccount.isNew (a : StartAccount) (s : LedgerState) : Prop := match a.supply.unit with
  | some u => a.amount.val = 1 ∧ s.marked (.supply a.supply.resourceId) (.unit u) = none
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
    marks := (a.supply.unit.map fun u => ((.supply r, .unit u), { txId := tx })).toList ++ s.marks
    accounts := put s.accounts a.key a.amount.val }

def genesisState (g : Genesis) : Result LedgerState := do
  let s ← steps startProgram { logId := g.logId, domainId := g.domainId } g.programs
  let s ← steps startThing s g.things
  let s ← steps startResource s g.resources
  steps (startAccount (genesisId g.logId g.domainId)) s g.accounts

end ChronologLedger
