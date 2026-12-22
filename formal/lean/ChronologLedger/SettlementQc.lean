import ChronologLedger.Objects
import ChronologLedger.Prolly
import ChronologLedger.Evidence

namespace ChronologLedger

structure CommitteeMember where
  principalId : PrincipalId
  pubKey : ByteArray
  weight : Nat

abbrev CommitteeConfig := List CommitteeMember

def committeeConfigHash (members : CommitteeConfig) :=
  let rows := members.map fun m => fields [("principalId", .bytes m.principalId),
    ("pubKey", .bytes m.pubKey), ("weight", .uint m.weight)]
  prefixedCbor "chronolog-ledger/committee/v1" (fields [("members", .array rows)])

inductive QcKind where
  | commit | execution
  deriving BEq

/-- `throughMs` is the final cut a commit QC certifies, or the executed cut an execution QC attests. -/
structure QcContext where
  logId : Digest32
  domainId : String
  contractHash : Digest32
  throughMs : Nat
  deriving BEq

inductive Signable where
  | commit (statementHash inputHash : Digest32) (predecessorHash : Root)
  | execution (frontier : ExecutionFrontier)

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
  | .execution e =>
    let hash ← executionFrontierHash e
    executionAttestationPreimage (fields (common ++ [("executedThroughMs", .uint c.throughMs),
      ("executedInputFrontierHash", .bytes e.inputFrontierHash),
      ("executionFrontierHash", .bytes hash), ("domainStateRoot", .bytes e.domainStateRoot)]))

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

def verifySettlementQC (verify : VerifySignature) (s : Signable) (q : SettlementQC)
    (members : CommitteeConfig) (actual expected : QcContext) : Result Unit := do
  unless actual == expected && q.format == "chronolog-settlement-qc/v1" && q.qcKind == s.kind &&
      actual.logId.size == 32 && actual.contractHash.size == 32 do throw "qc:context_mismatch"
  unless !members.isEmpty && strictlySorted bytesLT (members.map (·.principalId)) &&
      members.all (fun m => m.weight > 0 && m.weight < 2^64 && m.pubKey.size == 1952 &&
        principalId m.pubKey == m.principalId) do throw "qc:invalid_committee"
  let cfg ← committeeConfigHash members
  if q.committeeConfigHash != cfg then throw "qc:committee_mismatch"
  let bs := q.signerBitmap.toList.map UInt8.toNat
  if bs.length != (members.length + 7) / 8 then throw "qc:bitmap_length"
  unless canonicalBitmap members.length bs do throw "qc:nonzero_bitmap_padding"
  let selected := (members.zipIdx.filter fun (_, i) => signedBit bs i).map Prod.fst
  if selected.length != q.signatures.length then throw "qc:sig_count_mismatch"
  if q.signatures.any (·.size != 3309) then throw "qc:invalid_sig_length"
  unless weightedQuorum (members.map (·.weight)) bs do throw "qc:insufficient_weight"
  let msg ← signableDigest actual cfg s
  for (m, sig) in selected.zip q.signatures do
    unless verify m.pubKey msg sig do throw "qc:invalid_signature"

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
  unless (← Prolly.root o.entries) == e.domainStateRoot do throw "export:bad_opening_chain"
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
  verifySettlementQC p.verify (.commit certificateRef ih predecessor) x.commitQC p.committee actual p.source
  let replayed := p.replay.any fun replay =>
    match replay i with | .ok computed => computed == e | .error _ => false
  let assurance ← if replayed then pure Assurance.localReplay else do
    let some (executedThroughMs, qc) := x.executionQC | throw "export:unauthenticated_execution_root"
    unless p.allowExecutionQC && executedThroughMs == throughMs do throw "export:unauthenticated_execution_root"
    verifySettlementQC p.verify (.execution e) qc p.committee actual p.source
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
