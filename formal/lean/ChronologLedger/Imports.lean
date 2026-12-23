import ChronologLedger.Accounts
import ChronologLedger.Topics
import ChronologLedger.SettlementQc
import ChronologLedger.Tables

/-!
# What a ledger takes from others (`imports.ts`)

A transition names something of another ledger by `importId`; the fact that carries it brings the
state a committee signed, the certificate, the committee, and the row's place in that state.

The place is shown from the state's root, as the ledger's commitment has it (`Commitment`). An accepted import's
row holds in every state the attested root is of (`Attested.inState`), if the hash can be trusted for what is
hashed for that state and in checking the place. A committee can sign 32 bytes that are no state's root; that is
among what trusting it means.
-/

namespace ChronologLedger

/-- What a committee signs of its ledger's state after executing a cut (`ExecutionSignable`). -/
structure ExecutionAttestation where
  logId : Digest32
  domainId : String
  contractHash : Digest32
  committeeConfigHash : Digest32
  executedThroughMs : Nat
  executedInputFrontierHash : Digest32
  executionFrontierHash : Digest32
  domainStateRoot : Digest32

/-- What an import shows of another ledger's state. -/
inductive ImportedRow where
  | object (o : VersionedObject)
  /-- What an account holds. -/
  | account (key : AccountKey) (balance : U256)
  /-- That nobody has used up `importId` there for `actor`. -/
  | unused (actor importId : Digest32)

/-- What names a row, without what it says: one version of an object, or an account as of a time,
    since what it holds changes. -/
inductive RowName where
  | object (ref : ObjectRef)
  | account (key : AccountKey) (throughMs : Nat)
  | unused (actor importId : Digest32)
  deriving DecidableEq

structure LedgerImport where
  attestation : ExecutionAttestation
  certificate : SettlementQC
  /-- Whoever carries an import names its committee; the predicate that acts on it judges whether to believe that one. -/
  committee : CommitteeConfig
  row : ImportedRow
  /-- What shows the row under the attested root, as it is carried. -/
  proof : ByteArray

/-- A ledger and the committee this log's authority believes about its state. It admits nothing by
    itself: predicates see whether an import is from one of these. -/
structure ImportSource where
  logId : Digest32
  domainId : String
  committeeConfigHash : Digest32

def RowName.encode : RowName → CborVal
  | .object r => .array [.text "Object", fields [("objectId", .bytes r.objectId), ("version", .uint r.version)]]
  | .account k t => .array [.text "Account", fields [("owner", .bytes k.1), ("resourceId", .bytes k.2), ("throughMs", .uint t)]]
  | .unused a i => .array [.text "Unused", fields [("actor", .bytes a), ("importId", .bytes i)]]

/-- What an import is called, whichever committee and signatures prove it. -/
def importId (logId : Digest32) (domainId : String) (n : RowName) : Result Digest32 := do
  return sha256 (← encodeLedgerCbor (fields [("chronolog-ledger/import/v2", fields [
    ("row", n.encode), ("sourceDomainIdHash", .bytes (sha256 domainId.toUTF8)), ("sourceLogId", .bytes logId)])]))

def ImportedRow.name (throughMs : Nat) : ImportedRow → RowName
  | .object o => .object o.ref
  | .account k _ => .account k throughMs
  | .unused a i => .unused a i
/-- What `importId` names. -/
def LedgerImport.key (x : LedgerImport) : Digest32 × String × RowName :=
  (x.attestation.logId, x.attestation.domainId, x.row.name x.attestation.executedThroughMs)
def LedgerImport.id (x : LedgerImport) : Result Digest32 := importId x.key.1 x.key.2.1 x.key.2.2

def LedgerImport.configured (x : LedgerImport) (sources : List ImportSource) : Bool := sources.any fun s =>
  s.logId = x.attestation.logId ∧ s.domainId = x.attestation.domainId ∧ s.committeeConfigHash = x.attestation.committeeConfigHash

def ExecutionAttestation.context (a : ExecutionAttestation) : QcContext :=
  ⟨a.logId, a.domainId, a.contractHash, a.executedThroughMs⟩
def ExecutionAttestation.signable (a : ExecutionAttestation) : Signable :=
  ⟨a.executedInputFrontierHash, a.executionFrontierHash, a.domainStateRoot⟩

/-- Where in the source's state a row is, and its value there, none for what is missing. An account with nothing in it
    has no row, and only a resource can say that it used nothing: a contract's marks go with its other rows. -/
def ImportedRow.entry (domainId : String) : ImportedRow → Result (String × ByteArray × Option Row)
  | .object o => do
    require (o.domainId = domainId) "import:not_in_state"
    return (o.held.topic.name, Slot.objects.key o.ref.objectId, some (.bytes (← encodeLedgerCbor o.encode)))
  | .account k n => do
    require (0 < n.val ∧ n.val < 2^128) "import:not_in_state"
    return ((Topic.account k.1).name, Slot.balances.key k.2, some (.record (balanceRow n)))
  | .unused a i => return ((Topic.supply a).name, Slot.imports.key (a ++ i), none)

/-- Check what an import carries of the place of its row. -/
def LedgerImport.shown (commits : Commitment) (x : LedgerImport) : Result Unit := do
  let (topic, key, value) ← x.row.entry x.attestation.domainId
  commits.shows x.attestation.domainStateRoot topic key value x.proof

/-- Its committee signed the state it names, and the row holds there. Whether to believe that
    committee is not asked here: a committee that signs a false state is believed by whoever trusts it. -/
def checkImport (verify : VerifySignature) (commits : Commitment) (x : LedgerImport) : Result Unit := do
  let a := x.attestation
  verifySettlementQC verify a.signable a.committeeConfigHash x.certificate x.committee a.context a.context
  recode "import:not_in_state" (x.shown commits)

/-- What a fact brings: an intent, and what it relies on. -/
structure Transaction where
  intent : TransitionIntent
  keys : List ByteArray
  statements : List SignedStatement
  imports : List LedgerImport

end ChronologLedger
