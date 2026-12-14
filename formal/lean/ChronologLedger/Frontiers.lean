import ChronologLedger.Cbor

namespace ChronologLedger

inductive DomainOrderingMode where
  | authoredCrdt | settledSequence
  deriving BEq

def DomainOrderingMode.name : DomainOrderingMode → String
  | .authoredCrdt => "authored-crdt"
  | .settledSequence => "settled-sequence"

structure AuthorityLink where
  authorityCutMs : Nat
  authorityStatementHash : Digest32
  authorityRoot : Digest32
  deriving BEq

def AuthorityLink.encode (a : AuthorityLink) := fields [
  ("authorityCutMs", .uint a.authorityCutMs), ("authorityStatementHash", .bytes a.authorityStatementHash),
  ("authorityRoot", .bytes a.authorityRoot)]

/-- A domain's input frontier. A final cut carries Chronolog's finality certificate
    (`chronolog-finality-certificate/v1`), which Lean names only by its 32-byte reference: the
    cut `finalThroughMs`, the decided set's root and count (`inputCommitment`, `factCount`) and the
    predecessor are values the TypeScript side derives from the certificate, and Lean takes them
    as inputs. -/
inductive InputKind where
  | provisionalOverlay (baseFrontierHash : Root)
  | finalCut (contractHash : Root) (certificateRef : Digest32) (finalThroughMs : Nat) (predecessorHash : Root)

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

/-- TODO(o2-encoding): the final-cut preimage is
    `[final-cut, logId, domainId, orderingMode, contractHash, certificateRef, authorityLink,
    dependencies, closedEnvironment]`; its exact CBOR comes with the TypeScript encoding notes.
    Until then it is a map over those fields. -/
def encodeInputFrontier (i : InputFrontier) : CborVal :=
  let common : List (String × CborVal) := [("logId", .bytes i.logId), ("domainId", .text i.domainId),
    ("orderingMode", .text i.orderingMode.name), ("authorityLink", i.authorityLink.encode),
    ("dependencies", i.dependencies), ("closedEnvironment", .bool i.closedEnvironment)]
  match i.kind with
  | .provisionalOverlay base =>
    fields ([("kind", .text "provisional-overlay"), ("baseFrontierHash", nullable .bytes base),
      ("inputCommitment", .bytes i.inputCommitment), ("factCount", .uint i.factCount)] ++ common)
  | .finalCut contract ref _ _ =>
    fields ([("kind", .text "final-cut"), ("contractHash", nullable .bytes contract),
      ("certificateRef", .bytes ref)] ++ common)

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
  | challengeable (derivation : Digest32) (closedAtMs : Option Nat)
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
