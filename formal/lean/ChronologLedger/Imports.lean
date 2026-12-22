import ChronologLedger.SettlementQc

/-!
# Objects of other ledgers (`imports.ts`)

A ledger pins its sources: a log, a domain, and the committee it believes about that domain's state.
A transition names an object of a source by `importId`; the fact that carries it brings the state the
committee signed, the certificate, and the object's place in that state.

Here the place is the whole tree: `entries` is every entry of the source's tables, whose root is the
attested one. The TypeScript kernel gets the path from the root to the one entry instead
(`verifyProllyProof`). That a path it accepts implies such a tree is not proved: it rests on SHA-256
being collision-resistant and on that function, which Chronolog owns.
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

structure ObjectImport where
  attestation : ExecutionAttestation
  certificate : SettlementQC
  object : VersionedObject
  entries : List (ByteArray × ByteArray)

/-- A ledger this one accepts objects of. -/
structure ImportSource where
  logId : Digest32
  domainId : String
  committee : CommitteeConfig

/-- What an import is called and used up as: one version of one object of one ledger, whichever cut
    and signatures prove it. -/
def importId (logId : Digest32) (domainId : String) (r : ObjectRef) : Result Digest32 := do
  return prefixedHash "chronolog-ledger/import/v1" (logId ++ framedString domainId ++
    (← encodeLedgerCbor (.array [.bytes r.objectId, .uint r.version])))

/-- What `importId` names. -/
def ObjectImport.key (x : ObjectImport) : Digest32 × String × ObjectRef :=
  (x.attestation.logId, x.attestation.domainId, x.object.ref)
def ObjectImport.id (x : ObjectImport) : Result Digest32 := importId x.key.1 x.key.2.1 x.key.2.2

def ExecutionAttestation.context (a : ExecutionAttestation) : QcContext :=
  ⟨a.logId, a.domainId, a.contractHash, a.executedThroughMs⟩
def ExecutionAttestation.signable (a : ExecutionAttestation) : Signable :=
  .execution a.executedInputFrontierHash a.executionFrontierHash a.domainStateRoot

/-- What the committee signed is all this ledger knows of the other one: a committee that signs a
    false state is believed. The contract and the cut are the attestation's own; a source pins neither. -/
def checkImport (verify : VerifySignature) (sources : List ImportSource) (x : ObjectImport) : Result Unit := do
  let a := x.attestation
  match sources.find? fun s => s.logId = a.logId ∧ s.domainId = a.domainId with
  | none => .error "import:unknown_source"
  | some source => do
    require (x.object.domainId = source.domainId) "import:unknown_source"
    verifySettlementQC verify a.signable a.committeeConfigHash x.certificate source.committee a.context
      ⟨source.logId, source.domainId, a.contractHash, a.executedThroughMs⟩
    let root ← recode "import:not_in_state" (Prolly.root x.entries)
    let value ← recode "import:not_in_state" (encodeLedgerCbor x.object.encode)
    require (root = a.domainStateRoot ∧ (x.entries.map Prod.fst).Nodup ∧ Prolly.entry "objects" x.object.ref.objectId value ∈ x.entries)
      "import:not_in_state"

/-! ## What an accepted certificate says -/

/-- Members of more than two thirds of a committee's weight, each of whose signatures over the
    signed statement `verify` accepts. -/
def Certified (verify : VerifySignature) (s : Signable) (context : QcContext) (members : CommitteeConfig) : Prop :=
  ∃ (cfg message : Digest32) (signers : CommitteeConfig), committeeConfigHash members = .ok cfg ∧ signableDigest context cfg s = .ok message ∧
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
    actual = expected ∧ Certified verify s actual members := by
  simp only [verifySettlementQC, bind_ok, require_ok, each_ok] at h
  obtain ⟨_, _, _, _, _, _, cfg, hcfg, _, ⟨context, _⟩, _, _, _, _, _, count, _, _, _, quorum, message, signs, signed⟩ := h
  refine ⟨context, cfg, message, signersOf members (q.signerBitmap.toList.map UInt8.toNat), hcfg, signs,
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

/-- An import a ledger may believe: from a source it pins, under a certificate of that source's
    committee, and an entry of the state they attested. -/
structure Attested (verify : VerifySignature) (sources : List ImportSource) (x : ObjectImport) (source : ImportSource) : Prop where
  pinned : source ∈ sources
  log : x.attestation.logId = source.logId
  domain : x.attestation.domainId = source.domainId ∧ x.object.domainId = source.domainId
  certified : Certified verify x.attestation.signable x.attestation.context source.committee
  /-- `entries` is the attested state, one entry a key, and the object is one of them. -/
  inState : Prolly.root x.entries = .ok x.attestation.domainStateRoot ∧ (x.entries.map Prod.fst).Nodup ∧
    ∃ value, encodeLedgerCbor x.object.encode = .ok value ∧ Prolly.entry "objects" x.object.ref.objectId value ∈ x.entries

theorem checkImport_ok {verify : VerifySignature} {sources : List ImportSource} {x : ObjectImport}
    (h : checkImport verify sources x = .ok ()) : ∃ source, Attested verify sources x source := by
  unfold checkImport at h
  simp only at h
  split at h
  · simp at h
  · rename_i source found
    simp only [bind_ok, require_ok, recode_ok] at h
    obtain ⟨_, home, _, signed, root, hroot, value, hvalue, eq, unique, mem⟩ := h
    have is := List.find?_some found
    simp only [decide_eq_true_eq] at is
    exact ⟨source, List.mem_of_find?_eq_some found, is.1.symm, ⟨is.2.symm, home⟩, (verifySettlementQC_ok signed).2,
      eq ▸ hroot, unique, value, hvalue, mem⟩

end ChronologLedger
