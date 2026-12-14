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

/-- The commitment a frontier's `inputCommitment` field carries: the hash of its ordered fact ids. -/
def inputCommitment (ids : List Digest32) := (encodeLedgerCbor (byteStrings ids)).map sha256

inductive Assurance where
  | localReplay | checkpointTrusted | committeeAttested | validityProven
  deriving BEq

end ChronologLedger
