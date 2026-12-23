import ChronologLedger.Rules
import ChronologLedger.Prolly
import ChronologLedger.Evidence

namespace ChronologLedger

structure CommitteeMember where
  principalId : PrincipalId
  pubKey : ByteArray
  weight : Nat

abbrev CommitteeConfig := List CommitteeMember

def memberRow (id : PrincipalId) (weight : Nat) : CborVal := fields [("id", .bytes id), ("weight", .uint weight)]
/-- Names a committee by the ids and weights of its members. An id is the hash of a key, so the keys
    need not be in it, and a contract can compute it too. -/
def committeeHash (members : List (PrincipalId × Nat)) : Result Digest32 :=
  sha256 <$> encodeLedgerCbor (fields [(committeeTag, .array (members.map fun m => memberRow m.1 m.2))])
def committeeConfigHash (members : CommitteeConfig) : Result Digest32 := committeeHash (members.map fun m => (m.principalId, m.weight))

inductive QcKind where
  | commit | execution
  deriving DecidableEq

/-- `throughMs` is the final cut a commit QC certifies, or the executed cut an execution QC attests. -/
structure QcContext where
  logId : Digest32
  domainId : String
  contractHash : Digest32
  throughMs : Nat
  deriving DecidableEq

inductive Signable where
  | commit (statementHash inputHash : Digest32) (predecessorHash : Root)
  /-- What a committee attests of its ledger after executing a cut: the hashes of the input and
      execution frontiers, and the tables root. -/
  | execution (inputHash executionHash stateRoot : Digest32)

def Signable.kind : Signable → QcKind
  | .commit .. => .commit
  | .execution .. => .execution

/-- The commit signable binds `finalThroughMs`, the execution signable `executedThroughMs`: both
    are the context's `throughMs`. -/
def signableDigest (c : QcContext) (cfg : Digest32) (s : Signable) : Result Digest32 := do
  let common : List (String × CborVal) := [("logId", .bytes c.logId), ("domainId", .text c.domainId),
    ("contractHash", .bytes c.contractHash), ("committeeConfigHash", .bytes cfg)]
  match s with
  | .commit stmt input prev =>
    settlementCommitPreimage (fields (common ++ [("finalThroughMs", .uint c.throughMs),
      ("statementHash", .bytes stmt), ("inputFrontierHash", .bytes input),
      ("predecessorHash", nullable .bytes prev)]))
  | .execution input execution root =>
    executionAttestationPreimage (fields (common ++ [("executedThroughMs", .uint c.throughMs),
      ("executedInputFrontierHash", .bytes input),
      ("executionFrontierHash", .bytes execution), ("domainStateRoot", .bytes root)]))

structure SettlementQC where
  format : String := "chronolog-settlement-qc/v1"
  qcKind : QcKind
  committeeConfigHash : Digest32
  signerBitmap : ByteArray
  signatures : List ByteArray

def encodeSettlementQC (q : SettlementQC) :=
  let kind := match q.qcKind with
    | .commit => "commit"
    | .execution => "execution"
  fields [("format", .text q.format), ("qcKind", .text kind),
    ("committeeConfigHash", .bytes q.committeeConfigHash), ("signerBitmap", .bytes q.signerBitmap),
    ("signatures", byteStrings q.signatures)]

def quorum (signedWeight totalWeight : Nat) : Bool := decide (signedWeight * 3 > totalWeight * 2)

def signedBit (bitmap : List Nat) (i : Nat) : Bool :=
  ((bitmap[i / 8]?.getD 0) / 2^(i % 8)) % 2 == 1

def canonicalBitmap (n : Nat) (bs : List Nat) : Bool :=
  n > 0 && bs.length == (n+7)/8 && bs.all (· < 256) &&
    (n % 8 == 0 || bs.getLast?.getD 0 < 2^(n % 8))

def signedWeight (weights bitmap : List Nat) : Nat :=
  ((weights.zipIdx.filter fun (_, i) => signedBit bitmap i).map Prod.fst).sum

def weightedQuorum (weights bitmap : List Nat) : Bool :=
  canonicalBitmap weights.length bitmap && weights.all (· > 0) &&
    quorum (signedWeight weights bitmap) weights.sum

/-- A committee: its members in the order of their ids, which certificates index, each with an
    ML-DSA-65 key and a positive weight. -/
def validCommittee (members : CommitteeConfig) : Prop :=
  0 < members.length ∧ sortedIds (members.map (·.principalId)) ∧
  ∀ m ∈ members, m.pubKey.size = 1952 ∧ principalId m.pubKey = m.principalId ∧ 0 < m.weight ∧ m.weight < 2^64
instance (members : CommitteeConfig) : Decidable (validCommittee members) := by unfold validCommittee; infer_instance

/-- The members a bitmap selects, in order. -/
def signersOf (members : CommitteeConfig) (bitmap : List Nat) : CommitteeConfig :=
  (members.zipIdx.filter fun (_, i) => signedBit bitmap i).map Prod.fst

/-- `named` is the committee configuration the signed statement names. -/
def verifySettlementQC (verify : VerifySignature) (s : Signable) (named : Digest32) (q : SettlementQC)
    (members : CommitteeConfig) (actual expected : QcContext) : Result Unit := do
  require (members.length ≤ maxCommittee) "qc:too_many_members"
  require (validCommittee members) "qc:invalid_config"
  require ((members.map (·.weight)).sum < 2^64) "qc:weight_overflow"
  require (q.format = "chronolog-settlement-qc/v1") "qc:invalid_config"
  let cfg ← committeeConfigHash members
  require (actual = expected ∧ q.qcKind = s.kind ∧ named = cfg ∧ q.committeeConfigHash = cfg ∧
    actual.logId.size = 32 ∧ actual.contractHash.size = 32) "qc:context_mismatch"
  let bits := q.signerBitmap.toList.map UInt8.toNat
  require (bits.length = (members.length + 7) / 8) "qc:bitmap_length"
  require (canonicalBitmap members.length bits = true) "qc:nonzero_bitmap_padding"
  let signers := signersOf members bits
  require (signers.length = q.signatures.length) "qc:sig_count_mismatch"
  require (∀ g ∈ q.signatures, g.size = 3309) "qc:invalid_sig_length"
  require (weightedQuorum (members.map (·.weight)) bits = true) "qc:insufficient_weight"
  let message ← signableDigest actual cfg s
  each (fun p => require (verify p.1.pubKey message p.2 = true) "qc:invalid_signature") (signers.zip q.signatures)

structure ExportAudience where
  targetLogId : Root
  targetDomainId : Option String

structure CertifiedExportCore where
  sourceLogId : Digest32
  sourceDomainId : String
  sourceTopic : String
  claimType : String
  documentDigest : Root
  documentRef : Root
  payloadDigest : Digest32
  targetAudience : Option ExportAudience
  expiresAtMs : Option Nat
  stateKey : ByteArray
  singleUse : Bool

def encodeExportCore (c : CertifiedExportCore) :=
  let audience := fun (a : ExportAudience) => fields [
    ("targetLogId", nullable .bytes a.targetLogId), ("targetDomainId", nullable .text a.targetDomainId)]
  fields [("format", .text "chronolog-certified-export/v1"), ("sourceLogId", .bytes c.sourceLogId),
    ("sourceDomainId", .text c.sourceDomainId), ("sourceTopic", .text c.sourceTopic), ("sourceTable", .text "objects"),
    ("claimType", .text c.claimType), ("documentDigest", nullable .bytes c.documentDigest),
    ("documentRef", nullable casRef c.documentRef), ("payloadDigest", .bytes c.payloadDigest),
    ("targetAudience", nullable audience c.targetAudience), ("expiresAtMs", nullable .uint c.expiresAtMs),
    ("stateKey", .bytes c.stateKey), ("singleUse", .bool c.singleUse)]

/-- A full-tree opening: every entry of the source's tables tree, and the record. It recomputes
    the tables root; the TypeScript side opens the same entry with a Chronolog prolly proof. -/
structure ExportOpening where
  entries : List (ByteArray × ByteArray)
  record : VersionedObject

structure CertifiedExport where
  core : CertifiedExportCore
  exportId : Digest32
  payload : Option CborVal
  claimBundle : ClaimBundle
  commitQC : SettlementQC
  /-- The executed cut (`executedThroughMs`) and its execution QC. -/
  executionQC : Option (Nat × SettlementQC)
  opening : ExportOpening

structure ExportPolicy where
  source : QcContext
  committee : CommitteeConfig
  verify : VerifySignature
  replay : Option (InputFrontier → Result ExecutionFrontier) := none
  allowExecutionQC : Bool := false
  destinationLog : Digest32
  destinationDomain : String
  referenceTimeMs : Nat
  consumedExports : List Digest32 := []
  admission : AcceptancePolicy := .requireOrdering none .stablePrefix true

private def verifyOpening (x : CertifiedExport) (e : ExecutionFrontier) : Result Unit := do
  let o := x.opening
  let c := x.core
  unless (← Prolly.root o.entries) == e.domainStateRoot && decide (o.entries.map Prod.fst).Nodup do throw "export:bad_opening_chain"
  let obj := o.record
  -- The tree holds the record under `objects/<stateKey>`, as the TypeScript inclusion proof's
  -- expected key; the record then binds the core's state key and source domain.
  let (key, value) := Prolly.entry "objects" c.stateKey (← encodeLedgerCbor obj.encode)
  unless o.entries.lookup key == some value do throw "export:bad_prolly_proof"
  unless obj.ref.objectId == c.stateKey && obj.domainId == c.sourceDomainId do
    throw "export:core_binding_mismatch"
  let v ← decodeLedgerCbor obj.datum
  let some (.bytes id) := v.field? "exportId" | throw "export:core_binding_mismatch"
  if id != x.exportId then throw "export:core_binding_mismatch"

def verifyCertifiedExport (p : ExportPolicy) (x : CertifiedExport) : Result Assurance := do
  let c := x.core
  if (← exportId (encodeExportCore c)) != x.exportId then throw "export:invalid_core_hash"
  if let some v := x.payload then
    if (← exportPayloadDigest v) != c.payloadDigest then throw "export:invalid_payload_hash"
  if let some a := c.targetAudience then
    if a.targetLogId.any (· != p.destinationLog) || a.targetDomainId.any (· != p.destinationDomain) then
      throw "export:audience_mismatch"
  if c.expiresAtMs.any (· ≤ p.referenceTimeMs) then throw "export:expired"
  if c.singleUse && p.consumedExports.contains x.exportId then throw "export:already_consumed"
  let b := x.claimBundle
  let i := b.coverage
  let some e := b.execution | throw "export:unauthenticated_execution_root"
  let .finalCut contract certificateRef throughMs predecessor := i.kind | throw "export:invalid_claim_bundle"
  let some contractHash := contract | throw "export:invalid_claim_bundle"
  let ih ← inputFrontierHash i
  let s := b.subject
  unless i.logId == c.sourceLogId && i.domainId == c.sourceDomainId && s.logId == i.logId &&
      s.domainId == i.domainId && s.contractHash == some contractHash &&
      s.certifiedExportId == some x.exportId && s.claimedOutputDigest == c.payloadDigest &&
      s.authorityRoot == i.authorityLink.authorityRoot && s.authorityCutMs == i.authorityLink.authorityCutMs &&
      s.domainStateRoot == e.domainStateRoot && ih == e.inputFrontierHash &&
      (← inputFrontierHash b.certifiedFrontier.inputFrontier) == ih &&
      b.dependencyCommitments == b.requiredDependencies.map (·.commitment) do throw "export:invalid_claim_bundle"
  -- The commit QC is evidence about the finality certificate: its cut and its reference.
  let actual : QcContext := ⟨i.logId, i.domainId, contractHash, throughMs⟩
  verifySettlementQC p.verify (.commit certificateRef ih predecessor) x.commitQC.committeeConfigHash x.commitQC p.committee actual p.source
  let replayed := p.replay.any fun replay =>
    match replay i with | .ok computed => computed == e | .error _ => false
  let assurance ← if replayed then pure Assurance.localReplay else do
    let some (executedThroughMs, qc) := x.executionQC | throw "export:unauthenticated_execution_root"
    unless p.allowExecutionQC && executedThroughMs == throughMs do throw "export:unauthenticated_execution_root"
    verifySettlementQC p.verify (.execution e.inputFrontierHash (← executionFrontierHash e) e.domainStateRoot) qc.committeeConfigHash qc p.committee actual p.source
    pure Assurance.committeeAttested
  verifyOpening x e
  let bitmap := x.executionQC.map fun pair => pair.2.signerBitmap.toList.map UInt8.toNat
  let weights := p.committee.map (·.weight)
  let computation : ComputationFact := {
    binding := ← bindingFor b e, assurance, totalWeight := weights.sum,
    committeeWeight := signedWeight weights (bitmap.getD []) }
  let claim : ClosedVerifiedClaim := {
    bundle := b, computationFacts := [computation], stability := .stablePrefix,
    portableAvailabilityFacts := [.claimWitnessComplete x.exportId] }
  let ctx : ClosedPolicyContext := {
    expectedLogId := p.source.logId, expectedDomainId := p.source.domainId,
    expectedContract := some p.source.contractHash, committedTimeMs := p.referenceTimeMs }
  unless evaluateClosedAdmissionPolicy p.admission claim ctx == .accepted do throw "export:policy_rejected"
  return assurance

end ChronologLedger
