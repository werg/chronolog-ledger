import ChronologLedger.Resources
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
  | commit | readiness | execution
  deriving BEq

structure QcContext where
  logId : Digest32
  domainId : String
  contractHash : Digest32
  epoch : Nat
  height : Nat
  deriving BEq

inductive Signable where
  | commit (statementHash inputHash : Digest32) (predecessorHash : Root)
  | readiness (predecessorContract transitionHash : Digest32)
  | execution (signedAtHeight : Nat) (frontier : ExecutionFrontier)

def Signable.kind : Signable → QcKind
  | .commit .. => .commit
  | .readiness .. => .readiness
  | .execution .. => .execution

def signableDigest (c : QcContext) (cfg : Digest32) (s : Signable) : Result Digest32 := do
  let common : List (String × CborVal) := [("logId", .bytes c.logId), ("domainId", .text c.domainId)]
  let current := common ++ [("contractHash", .bytes c.contractHash),
    ("committeeConfigHash", .bytes cfg), ("epoch", .uint c.epoch)]
  match s with
  | .commit stmt input prev =>
    settlementCommitPreimage (fields (current ++ [("height", .uint c.height),
      ("statementHash", .bytes stmt), ("inputFrontierHash", .bytes input),
      ("predecessorHash", nullable .bytes prev)]))
  | .readiness prev stmt =>
    settlementReadinessPreimage (fields (common ++ [("predecessorContractHash", .bytes prev),
      ("successorContractHash", .bytes c.contractHash), ("successorCommitteeConfigHash", .bytes cfg),
      ("successorEpoch", .uint c.epoch), ("activationHeight", .uint c.height),
      ("transitionStatementHash", .bytes stmt)]))
  | .execution signedAt e =>
    if signedAt < c.height then throw "qc:invalid_height"
    let hash ← executionFrontierHash e
    executionAttestationPreimage (fields (current ++ [("atInputHeight", .uint c.height),
      ("signedAtHeight", .uint signedAt), ("executedInputFrontierHash", .bytes e.inputFrontierHash),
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
    | .readiness => "readiness"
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

inductive SourceTable where
  | objects | outbox

structure ExportAudience where
  targetLogId : Root
  targetDomainId : Option String

structure CertifiedExportCore where
  sourceLogId : Digest32
  sourceDomainId : String
  sourceTopic : String
  sourceTable : SourceTable
  claimType : String
  documentDigest : Root
  documentRef : Root
  payloadDigest : Digest32
  targetAudience : Option ExportAudience
  expiresAtMs : Option Nat
  stateKey : ByteArray
  singleUse : Bool

def encodeExportCore (c : CertifiedExportCore) :=
  let table := match c.sourceTable with | .objects => "objects" | .outbox => "outbox"
  let audience := fun (a : ExportAudience) => fields [
    ("targetLogId", nullable .bytes a.targetLogId), ("targetDomainId", nullable .text a.targetDomainId)]
  fields [("format", .text "chronolog-certified-export/v1"), ("sourceLogId", .bytes c.sourceLogId),
    ("sourceDomainId", .text c.sourceDomainId), ("sourceTopic", .text c.sourceTopic), ("sourceTable", .text table),
    ("claimType", .text c.claimType), ("documentDigest", nullable .bytes c.documentDigest),
    ("documentRef", nullable casRef c.documentRef), ("payloadDigest", .bytes c.payloadDigest),
    ("targetAudience", nullable audience c.targetAudience), ("expiresAtMs", nullable .uint c.expiresAtMs),
    ("stateKey", .bytes c.stateKey), ("singleUse", .bool c.singleUse)]

/-- Phase 0 uses full table witnesses. Both openings recompute the canonical root. -/
structure ExportOpening where
  domainHeader : DomainHeader
  topics : Table
  ledger : LedgerTopicState
  records : Table
  record : VersionedObject ⊕ OutboxRecord

structure CertifiedExport where
  core : CertifiedExportCore
  exportId : Digest32
  payload : Option CborVal
  claimBundle : ClaimBundle
  commitQC : SettlementQC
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
  admission : AcceptancePolicy := .requireOrdering .settledSequence .stablePrefix true false

private def verifyOpening (x : CertifiedExport) (e : ExecutionFrontier) : Result Unit := do
  let o := x.opening
  let c := x.core
  let h := o.domainHeader
  unless h.logId == c.sourceLogId && h.domainId == c.sourceDomainId &&
      (← domainStateRoot h) == e.domainStateRoot && (← tableRoot o.topics) == h.topicsRoot &&
      o.topics.lookup c.sourceTopic.toUTF8 == some (← ledgerTopicDigest o.ledger) do
    throw "export:bad_opening_chain"
  let (root, key, value, payload) ← match c.sourceTable, o.record with
    | .objects, .inl obj => pure (o.ledger.objectsRoot, obj.ref.objectId, obj.encode, obj.datum)
    | .outbox, .inr recd => pure (o.ledger.outboxRoot, recd.effectId, recd.encode, recd.payload)
    | _, _ => throw "export:wrong_proof_kind"
  unless key == c.stateKey && (← tableRoot o.records) == root &&
      o.records.lookup key == some (← encodeLedgerCbor value) do throw "export:bad_prolly_proof"
  let v ← decodeLedgerCbor payload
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
  let .settlementBatch cut := i.kind | throw "export:invalid_claim_bundle"
  let ih ← inputFrontierHash i
  let s := b.subject
  unless i.logId == c.sourceLogId && i.domainId == c.sourceDomainId && s.logId == i.logId &&
      s.domainId == i.domainId && s.contractHash == some cut.contractHash && s.epoch == cut.epoch &&
      s.certifiedExportId == some x.exportId && s.claimedOutputDigest == c.payloadDigest &&
      s.authorityRoot == i.authorityLink.authorityRoot && s.authorityHeight == i.authorityLink.authorityHeight &&
      s.domainStateRoot == e.domainStateRoot && ih == e.inputFrontierHash &&
      (← inputFrontierHash b.certifiedFrontier.inputFrontier) == ih &&
      b.dependencyCommitments == b.requiredDependencies.map (·.commitment) do throw "export:invalid_claim_bundle"
  let actual : QcContext := ⟨i.logId, i.domainId, cut.contractHash, cut.epoch, cut.height⟩
  verifySettlementQC p.verify (.commit cut.statementHash ih cut.predecessorHash) x.commitQC p.committee actual p.source
  let replayed := p.replay.any fun replay =>
    match replay i with | .ok computed => computed == e | .error _ => false
  let assurance ← if replayed then pure Assurance.localReplay else do
    let some (atHeight, qc) := x.executionQC | throw "export:unauthenticated_execution_root"
    unless p.allowExecutionQC do throw "export:unauthenticated_execution_root"
    verifySettlementQC p.verify (.execution atHeight e) qc p.committee actual p.source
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
    expectedContract := some p.source.contractHash, committedTimeMs := p.referenceTimeMs,
    committedHeight := p.source.height }
  unless evaluateClosedAdmissionPolicy p.admission claim ctx == .accepted do throw "export:policy_rejected"
  return assurance

end ChronologLedger
