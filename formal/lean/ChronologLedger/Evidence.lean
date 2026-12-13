import ChronologLedger.Frontiers

namespace ChronologLedger

structure ClaimSubject where
  logId : Digest32
  domainId : String
  contractHash : Root
  epoch : Nat
  programHash : Digest32
  configHash : Digest32
  bindingSealed : Bool
  authorityHeight : Nat
  authorityRoot : Digest32
  domainStateRoot : Digest32
  claimedOutputDigest : Digest32
  certifiedExportId : Root := none

structure DependencySlot where
  slotId : String
  relation : String
  required : Bool
  expectedLogId : Digest32
  expectedDomainId : String
  commitment : Digest32

structure ClaimBundle where
  subject : ClaimSubject
  coverage : InputFrontier
  execution : Option ExecutionFrontier
  certifiedFrontier : CertifiedFrontier
  stateWitness : Option ByteArray := none
  artifacts : List ByteArray := []
  requiredDependencies : List DependencySlot := []
  dependencyCommitments : List Digest32 := []

structure ComputationBinding where
  logId : Digest32
  domainId : String
  contractHash : Root
  epoch : Nat
  programHash : Digest32
  configHash : Digest32
  inputHash : Digest32
  executionHash : Digest32
  claimedOutputDigest : Digest32
  dependencyHash : Digest32
  deriving BEq

def bindingFor (b : ClaimBundle) (e : ExecutionFrontier) : Result ComputationBinding := do
  let s := b.subject
  let deps ← encodeLedgerCbor (byteStrings b.dependencyCommitments)
  return ⟨s.logId, s.domainId, s.contractHash, s.epoch, s.programHash, s.configHash,
    e.inputFrontierHash, ← executionFrontierHash e, s.claimedOutputDigest, sha256 deps⟩

inductive PortableAvailability where
  | claimWitnessComplete (digest : Digest32)
  | committeeRetained (custodians : Digest32) (weight required : Nat) (expires : Option Nat)
  | published (logId : Digest32) (height : Nat) (root : Digest32)

structure ComputationFact where
  binding : ComputationBinding
  assurance : Assurance
  committeeWeight : Nat := 0
  totalWeight : Nat := 0
  backendDigest : Root := none

inductive Stability where
  | provisional | membership | stablePrefix
  deriving BEq

def Stability.rank : Stability → Nat
  | .provisional => 0
  | .membership => 1
  | .stablePrefix => 2

/-- Supplied by deterministic verification. There is deliberately no wire decoder for this handle. -/
structure ClosedVerifiedClaim where
  bundle : ClaimBundle
  computationFacts : List ComputationFact := []
  portableAvailabilityFacts : List PortableAvailability := []
  stability : Stability := .provisional
  protectedPrefix : Bool := false
  disclosure : String := "public"
  halted : Bool := false
  contradicted : Bool := false
  verifiedDependencies : List (String × Digest32 × Option ClosedVerifiedClaim) := []

structure VerifiedClaim where
  closed : ClosedVerifiedClaim
  historyComplete : Bool
  continuationBase : Root
  observedAtMs : Option Nat
  localTrackerHalt : Bool

structure ClosedPolicyContext where
  expectedLogId : Digest32
  expectedDomainId : String
  expectedContract : Root := none
  expectedProgram : Root := none
  expectedConfig : Root := none
  committedTimeMs : Nat
  committedHeight : Nat
  qualifiedBackends : List Digest32 := []
  maxDependencyDepth : Nat := 8

inductive AcceptancePolicy where
  | allOf (policies : List AcceptancePolicy)
  | anyOf (policies : List AcceptancePolicy)
  | requireSubject (logId : Digest32) (domainId : String) (sealedBinding : Bool)
  | requireComputation (allowed : List Assurance) (minFraction : Nat × Nat)
  | requireOrdering (mode : DomainOrderingMode) (minimum : Stability) (closed protect : Bool)
  | requirePortableAvailability (witnessAllowed : Bool) (minLead : Nat)
  | requireDisclosure (allowed : List String)
  | requireDependenciesSatisfy (policy : AcceptancePolicy) (includeOptional : Bool)
  | requireSelf (maxDepth : Nat)

/-- Positive existential predicates and upward-closed thresholds only. -/
abbrev MonotonicPolicy := AcceptancePolicy

inductive Verdict where
  | accepted | pending (code : String) | rejected (code : String)
  deriving BEq

private def allVerdicts (vs : List Verdict) : Verdict :=
  vs.foldl (fun acc v => match acc, v with
    | .rejected _, _ => acc
    | _, .rejected _ => v
    | .pending _, _ => acc
    | _, _ => v) .accepted

private def anyVerdicts (vs : List Verdict) : Verdict :=
  vs.foldl (fun acc v => match acc, v with
    | .accepted, _ | _, .accepted => .accepted
    | .pending _, _ => acc
    | _, _ => v) (.rejected "NO_ALTERNATIVE")

private def integrity (c : ClosedVerifiedClaim) (ctx : ClosedPolicyContext) : Result Unit := do
  let b := c.bundle
  let s := b.subject
  let i := b.coverage
  unless s.logId == i.logId && s.domainId == i.domainId &&
      (← inputFrontierHash b.certifiedFrontier.inputFrontier) == (← inputFrontierHash i) do
    throw "SUBJECT_COVERAGE_MISMATCH"
  unless s.authorityHeight == i.authorityLink.authorityHeight && s.authorityRoot == i.authorityLink.authorityRoot do
    throw "AUTHORITY_CUT_MISMATCH"
  if let .settlementBatch cut := i.kind then
    unless s.epoch == cut.epoch && s.contractHash == some cut.contractHash do throw "SUBJECT_COVERAGE_MISMATCH"
  unless s.domainId == ctx.expectedDomainId do throw "UNRECOGNIZED_DOMAIN_ID"
  if ctx.expectedContract.isSome && ctx.expectedContract != s.contractHash then throw "UNRECOGNIZED_CONTRACT_HASH"
  if ctx.expectedProgram.any (· != s.programHash) then throw "UNRECOGNIZED_PROGRAM_HASH"
  if ctx.expectedConfig.any (· != s.configHash) then throw "UNRECOGNIZED_CONFIG_HASH"
  if c.contradicted then throw "COMPUTATION_CONTRADICTED"
  if c.halted then throw "ORDERING_HALTED"
  unless b.dependencyCommitments == b.requiredDependencies.map (·.commitment) do
    throw "DEPENDENCY_COMMITMENT_MISMATCH"
  match b.execution with
  | none => unless c.computationFacts.isEmpty do throw "COMPUTATION_WITHOUT_EXECUTION"
  | some e =>
    let tip ← inputFrontierHash i
    if let some cert := b.certifiedFrontier.execution then
      unless cert.executionFrontier == e && (← inputFrontierHash cert.executedInputFrontier) == e.inputFrontierHash &&
          cert.executedInputFrontier.logId == s.logId && cert.executedInputFrontier.domainId == s.domainId &&
          (e.inputFrontierHash == tip || !cert.tipAncestry.isEmpty) do throw "EXECUTION_INPUT_MISMATCH"
    else if e.inputFrontierHash != tip then throw "EXECUTION_INPUT_MISMATCH"
    if s.domainStateRoot != e.domainStateRoot then throw "SUBJECT_EXECUTION_MISMATCH"
    let binding ← bindingFor b e
    for f in c.computationFacts do
      if f.binding != binding then throw "CORROBORATION_BINDING_MISMATCH"
      if f.assurance == .validityProven && !(f.backendDigest.any ctx.qualifiedBackends.contains) then
        throw "UNQUALIFIED_BACKEND"

private def dependencies (c : ClosedVerifiedClaim) (ctx : ClosedPolicyContext) (includeOptional : Bool)
    (visit : ClosedVerifiedClaim → ClosedPolicyContext → Verdict) : Verdict :=
  let slots := c.bundle.requiredDependencies
  if !slots.any (fun s => s.relation == "authority" && s.required) then .rejected "AUTHORITY_DEPENDENCY_OMITTED"
  else allVerdicts (slots.map fun s =>
    if !s.required && !includeOptional then .accepted
    else match c.verifiedDependencies.find? (fun p => p.1 == s.slotId && p.2.1 == s.commitment) with
      | none => .rejected "DEPENDENCY_REQUIRED_OMITTED"
      | some (_, _, none) => .pending "DEPENDENCY_MISSING"
      | some (_, _, some child) =>
          let nextCtx := { ctx with
            expectedLogId := s.expectedLogId
            expectedDomainId := s.expectedDomainId
            expectedContract := none
            expectedProgram := none
            expectedConfig := none
          }
          visit child nextCtx)

private def evalPolicy (root : AcceptancePolicy) :
    Nat → Nat → AcceptancePolicy → ClosedVerifiedClaim → ClosedPolicyContext → Verdict
  | 0, _, _, _, _ => .rejected "POLICY_TOO_DEEP"
  | n+1, depth, p, c, ctx =>
    if c.bundle.subject.logId ≠ ctx.expectedLogId then .rejected "UNRECOGNIZED_LOG_ID"
    else match integrity c ctx with
    | .error msg => .rejected msg
    | .ok _ =>
      let recur := fun q => evalPolicy root n depth q c ctx
      let deps := fun q opt limit => dependencies c ctx opt fun child next =>
        if depth == 0 then .rejected "DEPENDENCY_DEPTH_EXCEEDED"
        else evalPolicy root n (min (depth-1) limit) q child next
      match p with
      | .allOf ps => allVerdicts (ps.map recur)
      | .anyOf ps => anyVerdicts (ps.map recur)
      | .requireSubject logId domain sealedBinding =>
        let s := c.bundle.subject
        if logId == s.logId && domain == s.domainId && (!sealedBinding || s.bindingSealed) then .accepted
        else .rejected "SUBJECT_MISMATCH"
      | .requireOrdering mode minimum closed protect =>
        let i := c.bundle.coverage
        if i.orderingMode != mode || (closed && !i.closedEnvironment) || (protect && !c.protectedPrefix)
        then .rejected "ORDERING_INCOMPATIBLE"
        else if c.stability.rank < minimum.rank then .pending "STABILITY" else .accepted
      | .requireComputation allowed fraction =>
        let good := c.computationFacts.any fun f =>
          allowed.contains f.assurance && (f.assurance != .committeeAttested ||
            (f.totalWeight > 0 && f.committeeWeight ≤ f.totalWeight && fraction.2 > 0 &&
             f.committeeWeight * fraction.2 ≥ f.totalWeight * fraction.1))
        if good then .accepted else if c.computationFacts.isEmpty then .pending "claim:execution_unverified"
        else .rejected "COMPUTATION_INCOMPATIBLE"
      | .requirePortableAvailability witness lead =>
        let good := c.portableAvailabilityFacts.any fun
          | .claimWitnessComplete _ => witness
          | .published _ _ _ => true
          | .committeeRetained _ w r expiry =>
            r > 0 && w ≥ r && expiry.all (fun t => ctx.committedTimeMs + lead < t)
        if good then .accepted else .pending "AVAILABILITY"
      | .requireDisclosure allowed =>
        if allowed.contains c.disclosure then .accepted else .rejected "DISCLOSURE"
      | .requireDependenciesSatisfy q opt => deps q opt depth
      | .requireSelf limit => deps root false limit

def evaluateClosedAdmissionPolicy (p : AcceptancePolicy) (c : ClosedVerifiedClaim)
    (ctx : ClosedPolicyContext) : Verdict :=
  if c.bundle.subject.logId ≠ ctx.expectedLogId then .rejected "UNRECOGNIZED_LOG_ID"
  else if ctx.maxDependencyDepth == 0 then .rejected "INVALID_POLICY_DEPTH"
  else evalPolicy p 256 ctx.maxDependencyDepth p c ctx

end ChronologLedger
