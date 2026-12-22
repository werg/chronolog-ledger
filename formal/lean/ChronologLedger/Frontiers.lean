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
    (`chronolog-finality-certificate/v2`), which Lean names only by its 32-byte reference: the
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

/-- A final cut's preimage is the 9-element array `[final-cut, logId, domainId, orderingMode,
    contractHash, certificateRef, {authorityCutMs, authorityRoot}, dependencies,
    closedEnvironment]`: the cut, the decided set, the count and the predecessor all come from the
    certificate its reference names. A provisional overlay keeps its map. -/
def encodeInputFrontier (i : InputFrontier) : CborVal :=
  match i.kind with
  | .provisionalOverlay base =>
    fields [("kind", .text "provisional-overlay"), ("baseFrontierHash", nullable .bytes base),
      ("inputCommitment", .bytes i.inputCommitment), ("factCount", .uint i.factCount),
      ("logId", .bytes i.logId), ("domainId", .text i.domainId), ("orderingMode", .text i.orderingMode.name),
      ("authorityLink", i.authorityLink.encode), ("dependencies", i.dependencies),
      ("closedEnvironment", .bool i.closedEnvironment)]
  | .finalCut contract ref _ _ =>
    .array [.text "final-cut", .bytes i.logId, .text i.domainId, .text i.orderingMode.name,
      nullable .bytes contract, .bytes ref,
      fields [("authorityCutMs", .uint i.authorityLink.authorityCutMs), ("authorityRoot", .bytes i.authorityLink.authorityRoot)],
      i.dependencies, .bool i.closedEnvironment]

def inputFrontierHash (i : InputFrontier) := hashCbor .inputFrontier (encodeInputFrontier i)

structure ExecutionFrontier where
  inputFrontierHash : Digest32
  domainStateRoot : Digest32
  statementFuelUsed : Nat
  deriving BEq

def encodeExecutionFrontier (e : ExecutionFrontier) : CborVal :=
  .array [.bytes e.inputFrontierHash, .bytes e.domainStateRoot, .uint e.statementFuelUsed]

def executionFrontierHash (e : ExecutionFrontier) :=
  hashCbor .executionFrontier (encodeExecutionFrontier e)

/-- `stateRoot` is the ledger's tables root after executing `i`. -/
def executionFor (i : InputFrontier) (stateRoot : Digest32) (fuel : Nat) : Result ExecutionFrontier := do
  return ⟨← inputFrontierHash i, stateRoot, fuel⟩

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
