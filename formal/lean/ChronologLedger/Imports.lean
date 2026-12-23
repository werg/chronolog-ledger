import ChronologLedger.ProllyPath
import ChronologLedger.SettlementQc

/-!
# What a ledger takes from others (`imports.ts`)

A transition names something of another ledger by `importId`; the fact that carries it brings the
state a committee signed, the certificate, the committee, and the row's place in that state.

The place is the path from the tables' root to the one entry, or to the gap where it would be. An accepted
import's row holds in every state the attested root is of (`Attested.inState`), if no two of the strings
hashed for that state's tree and in checking the path have the same SHA-256. A committee can sign 32 bytes
that are no state's root; that is among what trusting it means.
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
  /-- Chronolog's prolly proof, as it is carried. -/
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
  .execution a.executedInputFrontierHash a.executionFrontierHash a.domainStateRoot

/-- The key of the source's tables a row is at and its value there, none for what is missing. -/
def ImportedRow.entry (domainId : String) (row : ImportedRow) : Result (ByteArray × Option ByteArray) := do
  let (table, key, value) ← (match row with
    | .object o => do
      require (o.domainId = domainId) "import:not_in_state"
      return ("objects", o.ref.objectId, some (← encodeLedgerCbor o.encode))
    | .account k n => do return ("accounts", k.1 ++ k.2, some (← encodeLedgerCbor (fields [("balance", amountBytes n.val)])))
    | .unused a i => pure ("imports", a ++ i, none) : Result (String × ByteArray × Option ByteArray))
  let (key, value') := Prolly.entry table key (value.getD ByteArray.empty)
  return (key, value.map fun _ => value')

/-- The row is an entry of the source's tables, or, for an `unused` one, no entry has its key. -/
def ImportedRow.holds (domainId : String) (entries : List (ByteArray × ByteArray)) (row : ImportedRow) : Prop :=
  ∃ key value, row.entry domainId = .ok (key, value) ∧ match value with
    | some v => (key, v) ∈ entries
    | none => key ∉ entries.map Prod.fst

/-- Check the path an import carries to its row; the strings hashed on the way. -/
def LedgerImport.opened (x : LedgerImport) : Result (List ByteArray) := do
  let (key, value) ← x.row.entry x.attestation.domainId
  Prolly.checkProof x.attestation.domainStateRoot key value (← Prolly.readProof x.proof)

/-- Its committee signed the state it names, and the row holds there. Whether to believe that
    committee is not asked here: a committee that signs a false state is believed by whoever trusts it. -/
def checkImport (verify : VerifySignature) (x : LedgerImport) : Result Unit := do
  let a := x.attestation
  verifySettlementQC verify a.signable a.committeeConfigHash x.certificate x.committee a.context a.context
  let _ ← recode "import:not_in_state" x.opened

/-! ## What an accepted certificate says -/

/-- Members of more than two thirds of the weight of the committee `cfg` is the hash of, each of whose
    signatures over the signed statement `verify` accepts. -/
def Certified (verify : VerifySignature) (s : Signable) (context : QcContext) (cfg : Digest32) (members : CommitteeConfig) : Prop :=
  ∃ (message : Digest32) (signers : CommitteeConfig), committeeConfigHash members = .ok cfg ∧ signableDigest context cfg s = .ok message ∧
    signers.Sublist members ∧ (members.map (·.weight)).sum * 2 < (signers.map (·.weight)).sum * 3 ∧
    ∀ m ∈ signers, ∃ signature, verify m.pubKey message signature = true

private theorem signers_weight (bits : List Nat) : ∀ (members : CommitteeConfig) (n : Nat),
    (((members.zipIdx n).filter fun (_, i) => signedBit bits i).map Prod.fst).map (·.weight) =
      (((members.map (·.weight)).zipIdx n).filter fun (_, i) => signedBit bits i).map Prod.fst
  | [], _ => rfl
  | m :: ms, n => by
    simp only [List.zipIdx_cons, List.map_cons, List.filter_cons]
    by_cases h : signedBit bits n = true
    · simp only [h, ↓reduceIte, List.map_cons, signers_weight bits ms (n + 1)]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, signers_weight bits ms (n + 1)]

theorem verifySettlementQC_ok {verify : VerifySignature} {s : Signable} {named : Digest32} {q : SettlementQC}
    {members : CommitteeConfig} {actual expected : QcContext}
    (h : verifySettlementQC verify s named q members actual expected = .ok ()) :
    actual = expected ∧ Certified verify s actual named members := by
  simp only [verifySettlementQC, bind_ok, require_ok, each_ok] at h
  obtain ⟨_, _, _, _, _, _, _, _, cfg, hcfg, _, ⟨context, _, is, _⟩, _, _, _, _, _, count, _, _, _, quorum, message, signs, signed⟩ := h
  subst is
  refine ⟨context, message, signersOf members (q.signerBitmap.toList.map UInt8.toNat), hcfg, signs,
    (List.filter_sublist.map Prod.fst).trans (by rw [List.zipIdx_map_fst]; exact .refl _), ?_, fun m hm => ?_⟩
  · have weight := signers_weight (q.signerBitmap.toList.map UInt8.toNat) members 0
    simp only [weightedQuorum, ChronologLedger.quorum, Bool.and_eq_true, decide_eq_true_eq] at quorum
    have most := quorum.2
    simp only [signedWeight] at most
    rw [← weight] at most
    exact most
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    have lt := (List.getElem?_eq_some_iff.mp hi).1
    exact ⟨_, signed (m, q.signatures[i]'(count ▸ lt)) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr
      ⟨hi, List.getElem?_eq_getElem _⟩))⟩

/-- The strings hashed in checking the path of an import. -/
def LedgerImport.hashed (x : LedgerImport) : List ByteArray := match x.opened with
  | .ok strings => strings
  | .error _ => []

/-- What an import proves: more than two thirds of the committee it names signed the state it is from,
    and its row holds in that state: in all the entries any tree with the attested root has. -/
structure Attested (verify : VerifySignature) (x : LedgerImport) : Prop where
  certified : Certified verify x.attestation.signable x.attestation.context x.attestation.committeeConfigHash x.committee
  inState : ∀ entries, Prolly.root entries = .ok x.attestation.domainStateRoot → Prolly.NoCollision (Prolly.treeHashed entries ++ x.hashed) →
    x.row.holds x.attestation.domainId entries

theorem checkImport_ok {verify : VerifySignature} {x : LedgerImport} (h : checkImport verify x = .ok ()) : Attested verify x := by
  simp only [checkImport, bind_ok, recode_ok] at h
  obtain ⟨_, signed, strings, opened, _⟩ := h
  refine ⟨(verifySettlementQC_ok signed).2, fun entries is apart => ?_⟩
  have hashed : x.hashed = strings := by simp only [LedgerImport.hashed, opened]
  rw [hashed] at apart
  simp only [LedgerImport.opened, bind_ok] at opened
  obtain ⟨⟨key, value⟩, at_, proof, _, checked⟩ := opened
  exact ⟨key, value, at_, Prolly.proof_sound checked is apart⟩

end ChronologLedger
