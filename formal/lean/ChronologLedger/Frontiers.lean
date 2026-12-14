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
  /-- An anchor-final prefix: signers named in the domain's genesis policy closed it through `finalThroughMs`. -/
  | finalPrefix (policyHash : Digest32) (finalThroughMs : Nat) (statementHash : Digest32) (predecessorHash : Root)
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
    | .finalPrefix policy through statement prev =>
      [("kind", .text "final-prefix"), ("policyHash", .bytes policy), ("finalThroughMs", .uint through),
       ("statementHash", .bytes statement), ("predecessorHash", nullable .bytes prev)]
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
  | anchorFinal (policyHash : Digest32) (anchors : ByteArray)
  | quorum (statement qc : ByteArray)

inductive ExecutionCertification where
  | pending
  | checkpoint (claim : ByteArray)
  | committee (executedThroughMs : Nat) (qc : ByteArray)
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

/-- Chronolog's authored order key: author time, then fact id. -/
structure AuthorKey where
  effectiveTimeMs : Nat
  factId : Digest32

def authorLT (a b : AuthorKey) : Bool :=
  if a.effectiveTimeMs != b.effectiveTimeMs then a.effectiveTimeMs < b.effectiveTimeMs
  else bytesLT a.factId b.factId

def authoredOrder (xs : List AuthorKey) := xs.mergeSort (fun a b => !authorLT b a)

structure VerifiedFact (α : Type) where
  factId : Digest32
  authorTime : Option Nat
  principalId : PrincipalId
  payload : α
  requiredNodes : List Digest32 := []

/-- A settlement batch is its frontier and the facts it orders; its authority cut is the
    frontier's `authorityLink`. -/
inductive VerifiedDomainInput (α : Type) where
  | finalPrefix (cut : InputFrontier) (facts : List (VerifiedFact α))
  | settlementBatch (frontier : InputFrontier) (orderedFacts : List (VerifiedFact α))
  | provisionalOverlay (base : InputFrontier) (observedAtMs : Nat) (facts : List (VerifiedFact α))

def inputCommitment (ids : List Digest32) := (encodeLedgerCbor (byteStrings ids)).map sha256

/-- Any ordering mode: a final authored-crdt batch with `throughMs` set is the normal case. -/
def settlementCut {α : Type} (i : InputFrontier) (orderedFacts : List (VerifiedFact α)) :
    Result SettlementCut := do
  let .settlementBatch cut := i.kind | throw "input:settlement_batch_required"
  let commitment ← inputCommitment (orderedFacts.map (·.factId))
  unless i.factCount == orderedFacts.length && i.inputCommitment == commitment do
    throw "INPUT_COMMITMENT_MISMATCH"
  return cut

def checkWithdrawal (settledHeight targetHeight : Nat) : Result Unit :=
  if targetHeight ≤ settledHeight then .error "WITHDRAWAL_SETTLED_PREFIX_FORBIDDEN" else .ok ()

inductive Assurance where
  | localReplay | checkpointTrusted | committeeAttested | validityProven
  deriving BEq

abbrev Domains := String → DomainHeader

def editDomain (ds : Domains) (name : String) (edit : DomainHeader → DomainHeader) : Domains :=
  fun key => if key = name then edit (ds key) else ds key

end ChronologLedger
