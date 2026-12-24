import ChronologLedger.Accounts
import ChronologLedger.SettlementQc
import ChronologLedger.Tables

/-!
# What a ledger takes from others (`imports.rs`)

A transition names something of another ledger by `importId`; the fact that carries it brings the
state a committee signed, the certificate, the committee, and the row's place in that state.

The place is shown from the state's root, as the ledger's commitment has it (`Commitment`). An accepted import's
row holds in every state the attested root is of (`Attested.inState`), if the hash can be trusted for what is
hashed for that state and in checking the place. A committee can sign 32 bytes that are no state's root; that is
among what trusting it means.
-/

namespace ChronologLedger

/-- What an import shows of another ledger's state. -/
inductive ImportedRow where
  /-- A row of a thing's state; under an empty key, which program it has. -/
  | state (thing : PrincipalId) (key value : ByteArray)
  /-- What an account holds. -/
  | account (key : AccountKey) (balance : Nat)
  /-- That the thing `actor` has not used `importId` there. -/
  | unused (actor importId : Digest32)
def ImportedRow.encode : ImportedRow → CborVal
  | .state t k v => fields [("kind", .text "state"), ("thing", .bytes t), ("rowKey", .bytes k), ("value", .bytes v)]
  | .account k n => fields [("kind", .text "account"), ("principalId", .bytes k.1), ("resourceId", .bytes k.2), ("balance", amountBytes n)]
  | .unused a i => fields [("kind", .text "unused"), ("actor", .bytes a), ("importId", .bytes i)]

/-- What names a row. A row of state counts once, whenever it stands there; what an account holds, or that something is missing, is named as of
    a time, since it changes. -/
inductive RowName where
  | state (thing : PrincipalId) (key value : ByteArray)
  | account (key : AccountKey) (throughMs : Nat)
  | unused (actor importId : Digest32) (throughMs : Nat)
  deriving DecidableEq
def RowName.encode : RowName → CborVal
  | .state t k v => fields [("kind", .text "state"), ("thing", .bytes t), ("rowKey", .bytes k), ("value", .bytes v)]
  | .account k t => fields [("kind", .text "account"), ("principalId", .bytes k.1), ("resourceId", .bytes k.2), ("throughMs", .uint t)]
  | .unused a i t => fields [("kind", .text "unused"), ("actor", .bytes a), ("importId", .bytes i), ("throughMs", .uint t)]

structure LedgerImport where
  certified : Certified
  row : ImportedRow
  /-- What shows the row under the attested root, as it is carried. -/
  proof : ByteArray
def LedgerImport.attestation (x : LedgerImport) : Attestation := x.certified.attestation

def ImportedRow.name (throughMs : Nat) : ImportedRow → RowName
  | .state t k v => .state t k v
  | .account k _ => .account k throughMs
  | .unused a i => .unused a i throughMs
/-- What `importId` names, whichever committee and signatures prove it. -/
def LedgerImport.key (x : LedgerImport) : Digest32 × String × RowName :=
  (x.attestation.logId, x.attestation.domainId, x.row.name x.attestation.throughMs)
def importId (k : Digest32 × String × RowName) : Result Digest32 := prefixedCbor "chronolog-ledger/import/v3"
  (fields [("row", k.2.2.encode), ("logId", .bytes k.1), ("domainId", .text k.2.1)])
def LedgerImport.id (x : LedgerImport) : Result Digest32 := importId x.key

/-- Where in the source's state a row is, and its value there, none for what is missing. An account with nothing in it
    has no row. -/
def ImportedRow.entry : ImportedRow → Result (String × ByteArray × Option Row)
  | .state t k v => .ok ((Topic.account t).name, Slot.state.key k, some (.bytes v))
  | .account k n => do
    require (0 < n ∧ n < 2^128) "import:not_in_state"
    return ((Topic.account k.1).name, Slot.balances.key k.2, some (.bytes (balanceRow n)))
  | .unused a i => .ok ((Topic.account a).name, Slot.marks.key (Mark.imported i).key, none)

/-- Check what an import carries of the place of its row. -/
def LedgerImport.shown (commits : Commitment) (x : LedgerImport) : Result Unit := do
  let (topic, key, value) ← x.row.entry
  commits.shows x.attestation.stateRoot topic key value x.proof

/-- Its committee signed the state it names, and the row holds there. Whether to believe that
    committee is not asked here: a committee that signs a false state is believed by whoever trusts it. -/
def checkImport (verify : VerifySignature) (commits : Commitment) (x : LedgerImport) : Result Unit := do
  verifyCertified verify x.certified
  recode "import:not_in_state" (x.shown commits)

/-- What a fact brings: an intent, and what it relies on. -/
structure Transaction where
  intent : TransitionIntent
  keys : List ByteArray
  statements : List SignedStatement
  imports : List LedgerImport

end ChronologLedger
