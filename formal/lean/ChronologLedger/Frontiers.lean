import ChronologLedger.Cbor

namespace ChronologLedger

inductive DomainOrderingMode where
  | authoredCrdt | settledSequence
  deriving BEq

def DomainOrderingMode.name : DomainOrderingMode → String
  | .authoredCrdt => "authored-crdt"
  | .settledSequence => "settled-sequence"

structure AuthorityLink where
  authorityHeight : Nat
  authorityStatementHash : Digest32
  authorityRoot : Digest32
  deriving BEq

def AuthorityLink.encode (a : AuthorityLink) := fields [
  ("authorityHeight", .uint a.authorityHeight), ("authorityStatementHash", .bytes a.authorityStatementHash),
  ("authorityRoot", .bytes a.authorityRoot)]

structure SettlementCut where
  contractHash : Digest32
  epoch : Nat
  height : Nat
  statementHash : Digest32
  predecessorHash : Root
  effectiveTimeMs : Nat
  throughMs : Option Nat := none

inductive InputKind where
  | provisionalOverlay (baseFrontierHash : Root)
  | notaryCut (notaryId : PrincipalId) (receiptWatermarkMs : Nat) (authoredThroughMs : Option Nat)
      (statementHash : Digest32) (predecessorHash : Root)
  | settlementBatch (cut : SettlementCut)

structure InputFrontier where
  kind : InputKind
  logId : Digest32
  domainId : String
  orderingMode : DomainOrderingMode
  inputCommitment : Digest32
  factCount : Nat
  authorityLink : AuthorityLink
  dependencies : CborVal := .map []
  closedEnvironment : Bool := true

def encodeInputFrontier (i : InputFrontier) : CborVal :=
  let extra : List (String × CborVal) := match i.kind with
    | .provisionalOverlay base =>
      [("kind", .text "provisional-overlay"), ("baseFrontierHash", nullable .bytes base)]
    | .notaryCut who atMs through statement prev =>
      [("kind", .text "notary-cut"), ("notaryId", .bytes who), ("receiptWatermarkMs", .uint atMs),
       ("authoredThroughMs", nullable .uint through), ("statementHash", .bytes statement),
       ("predecessorHash", nullable .bytes prev)]
    | .settlementBatch s =>
      [("kind", .text "settlement-batch"), ("contractHash", .bytes s.contractHash),
       ("epoch", .uint s.epoch), ("height", .uint s.height), ("statementHash", .bytes s.statementHash),
       ("predecessorHash", nullable .bytes s.predecessorHash), ("effectiveTimeMs", .uint s.effectiveTimeMs),
       ("throughMs", nullable .uint s.throughMs)]
  fields (extra ++ [("logId", .bytes i.logId), ("domainId", .text i.domainId),
    ("orderingMode", .text i.orderingMode.name), ("inputCommitment", .bytes i.inputCommitment),
    ("factCount", .uint i.factCount), ("authorityLink", i.authorityLink.encode),
    ("dependencies", i.dependencies), ("closedEnvironment", .bool i.closedEnvironment)])

def inputFrontierHash (i : InputFrontier) := hashCbor .inputFrontier (encodeInputFrontier i)

structure DomainHeader where
  logId : Digest32
  domainId : String
  paramsRoot : Root := none
  topicsRoot : Root := none
  prefixBindingsRoot : Root := none
  headsRoot : Root := none
  sealsRoot : Root := none
  requestRoot : Root := none
  receiptsRoot : Root := none

def encodeDomainHeader (h : DomainHeader) : CborVal :=
  .array ([.bytes h.logId, .text h.domainId] ++
    [h.paramsRoot, h.topicsRoot, h.prefixBindingsRoot, h.headsRoot, h.sealsRoot,
     h.requestRoot, h.receiptsRoot].map (nullable .bytes))

def domainStateRoot (h : DomainHeader) := hashCbor .domainHeader (encodeDomainHeader h)

structure ExecutionFrontier where
  inputFrontierHash : Digest32
  domainStateRoot : Digest32
  statementFuelUsed : Nat
  deriving BEq

def encodeExecutionFrontier (e : ExecutionFrontier) : CborVal :=
  .array [.bytes e.inputFrontierHash, .bytes e.domainStateRoot, .uint e.statementFuelUsed]

def executionFrontierHash (e : ExecutionFrontier) :=
  hashCbor .executionFrontier (encodeExecutionFrontier e)

def executionFor (i : InputFrontier) (h : DomainHeader) (fuel : Nat) : Result ExecutionFrontier := do
  unless i.logId == h.logId && i.domainId == h.domainId do throw "SUBJECT_COVERAGE_MISMATCH"
  return ⟨← inputFrontierHash i, ← domainStateRoot h, fuel⟩

inductive InputCertification where
  | provisional
  | notary (statement : ByteArray)
  | sequencer (statement : ByteArray)
  | quorum (statement qc : ByteArray)

inductive ExecutionCertification where
  | pending
  | checkpoint (claim : ByteArray)
  | committee (atInputHeight signedAtHeight : Nat) (qc : ByteArray)
  | challengeable (derivation : Digest32) (closedAtHeight : Option Nat)
  | validityProof (backend : String) (relation verifier image receipt : ByteArray)

structure CertifiedExecution where
  executedInputFrontier : InputFrontier
  executedInputCert : InputCertification
  executionFrontier : ExecutionFrontier
  executionCert : ExecutionCertification
  tipAncestry : List ByteArray := []

structure CertifiedFrontier where
  inputFrontier : InputFrontier
  inputCert : InputCertification
  execution : Option CertifiedExecution

structure AuthorKey where
  effectiveTimeMs : Nat
  principalId : PrincipalId
  factId : Digest32

def authorLT (a b : AuthorKey) : Bool :=
  if a.effectiveTimeMs != b.effectiveTimeMs then a.effectiveTimeMs < b.effectiveTimeMs
  else if a.principalId != b.principalId then bytesLT a.principalId b.principalId
  else bytesLT a.factId b.factId

def authoredOrder (xs : List AuthorKey) := xs.mergeSort (fun a b => !authorLT b a)

structure VerifiedFact (α : Type) where
  factId : Digest32
  authorTime : Option Nat
  principalId : PrincipalId
  payload : α
  requiredNodes : List Digest32 := []

structure VerifiedSettlementBatch (α : Type) where
  frontier : InputFrontier
  orderedFacts : List (VerifiedFact α)
  authorityCut : AuthorityLink

inductive VerifiedDomainInput (α : Type) where
  | notaryCut (cut : InputFrontier) (facts : List (VerifiedFact α))
  | settlementBatch (batch : VerifiedSettlementBatch α)
  | provisionalOverlay (base : InputFrontier) (observedAtMs : Nat) (facts : List (VerifiedFact α))

def inputCommitment (ids : List Digest32) := (encodeLedgerCbor (byteStrings ids)).map sha256

def settlementCut {α : Type} (b : VerifiedSettlementBatch α) : Result SettlementCut := do
  let i := b.frontier
  let .settlementBatch cut := i.kind | throw "ordering:settled_sequence_required"
  unless i.orderingMode == .settledSequence && i.closedEnvironment do
    throw "ordering:settled_sequence_required"
  if cut.throughMs.isSome then throw "SETTLED_SEQUENCE_FORBIDS_THROUGH_MS"
  unless i.authorityLink == b.authorityCut do throw "AUTHORITY_EXECUTION_ROOT_MISMATCH"
  let commitment ← inputCommitment (b.orderedFacts.map (·.factId))
  unless i.factCount == b.orderedFacts.length && i.inputCommitment == commitment do
    throw "INPUT_COMMITMENT_MISMATCH"
  return cut

def checkWithdrawal (settledHeight targetHeight : Nat) : Result Unit :=
  if targetHeight ≤ settledHeight then .error "WITHDRAWAL_SETTLED_PREFIX_FORBIDDEN" else .ok ()

structure CheckpointHeaderV3 where
  format : String := "chronolog-checkpoint/v3"
  logId : Digest32
  domainId : String
  orderingMode : DomainOrderingMode
  inputFrontier : InputFrontier
  executionFrontier : ExecutionFrontier
  domainHeader : DomainHeader
  topicLastOpsRoot : Root := none
  authorLastOpsRoot : Root := none
  entryCount : Nat
  lastAuthorKey : Option AuthorKey := none
  withdrawnCount : Nat := 0
  withdrawnRoot : Root := none
  trackerSnapshot : CborVal
  nodes : List Digest32 := []

def CheckpointHeaderV3.heads (h : CheckpointHeaderV3) : CborVal :=
  fields [("topicLastOpsRoot", nullable .bytes h.topicLastOpsRoot),
          ("authorLastOpsRoot", nullable .bytes h.authorLastOpsRoot)]

def encodeCheckpoint (h : CheckpointHeaderV3) : CborVal :=
  let key : List (String × CborVal) := match h.lastAuthorKey with
    | none => []
    | some k => [("lastAuthorKey", fields [("effectiveTimeMs", .uint k.effectiveTimeMs),
        ("principalId", .bytes k.principalId), ("factId", .bytes k.factId)])]
  fields (key ++ [("format", .text h.format), ("logId", .bytes h.logId), ("domainId", .text h.domainId),
    ("orderingMode", .text h.orderingMode.name), ("inputFrontier", encodeInputFrontier h.inputFrontier),
    ("executionFrontier", encodeExecutionFrontier h.executionFrontier),
    ("domainHeader", encodeDomainHeader h.domainHeader), ("headsDetail", h.heads),
    ("entryCount", .uint h.entryCount), ("withdrawnCount", .uint h.withdrawnCount),
    ("withdrawnRoot", nullable .bytes h.withdrawnRoot), ("trackerSnapshot", h.trackerSnapshot),
    ("nodes", byteStrings h.nodes)])

inductive Assurance where
  | localReplay | checkpointTrusted | committeeAttested | validityProven
  deriving BEq

/-- An authenticated checkpoint digest and verified CAS node set come from the reader's trust policy. -/
def installCheckpoint (h : CheckpointHeaderV3) (trustedDigest : Digest32)
    (verifiedNodes : List Digest32) (auth : AuthorityLink) (tail : InputFrontier)
    (withdrawn : Nat) (tailKeys : List AuthorKey := []) : Result Assurance := do
  let i := h.inputFrontier
  unless h.format == "chronolog-checkpoint/v3" && h.logId == i.logId && h.domainId == i.domainId &&
      h.orderingMode == i.orderingMode && h.entryCount == i.factCount && tail.logId == h.logId &&
      tail.domainId == h.domainId && tail.orderingMode == h.orderingMode do throw "CHECKPOINT_IDENTITY"
  unless sha256 (← encodeLedgerCbor (encodeCheckpoint h)) == trustedDigest do throw "CHECKPOINT_UNTRUSTED"
  unless auth == i.authorityLink do throw "AUTHORITY_EXECUTION_ROOT_MISMATCH"
  unless (← executionFor i h.domainHeader h.executionFrontier.statementFuelUsed) == h.executionFrontier do
    throw "CHECKPOINT_BINDING"
  let headsRoot ← if h.topicLastOpsRoot.isNone && h.authorLastOpsRoot.isNone then pure none
    else do pure (some (sha256 (← encodeLedgerCbor h.heads)))
  unless headsRoot == h.domainHeader.headsRoot do throw "CHECKPOINT_HEADS"
  unless h.nodes.all (fun n => verifiedNodes.contains n) do throw "HISTORY_UNAVAILABLE"
  match h.orderingMode with
  | .settledSequence =>
    let .settlementBatch prev := i.kind | throw "CHECKPOINT_CHAIN"
    let .settlementBatch next := tail.kind | throw "CHECKPOINT_CHAIN"
    unless next.height == prev.height + 1 && next.predecessorHash == some prev.statementHash &&
        next.effectiveTimeMs >= prev.effectiveTimeMs && withdrawn == h.withdrawnCount do
      throw "CHECKPOINT_CHAIN"
  | .authoredCrdt =>
    if withdrawn > h.withdrawnCount then throw "CHECKPOINT_WITHDRAWN"
    if let some k := h.lastAuthorKey then
      unless tailKeys.all (authorLT k) do throw "HISTORY_UNAVAILABLE"
  return .checkpointTrusted

abbrev Domains := String → DomainHeader

def editDomain (ds : Domains) (name : String) (edit : DomainHeader → DomainHeader) : Domains :=
  fun key => if key = name then edit (ds key) else ds key

end ChronologLedger
