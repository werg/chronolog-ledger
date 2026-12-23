import ChronologLedger.Work
import ChronologLedger.View
import ChronologLedger.Accounts
import ChronologLedger.Effects

/-!
# The transition kernel (`kernel.ts`)

It decides one ledger transition against the ledger's tables, in six stages. It knows no module:
escrow, votes and every other feature are programs of the `programs` table, run on what the stages
before have checked. The stages, their order and their refusal codes are those of the TypeScript
kernel every replica runs; `conformance/transition-parity.test.ts` runs both on the same inputs.
-/

namespace ChronologLedger

open CRL (Program checkProgram plan)

structure Receipt where
  txId : Digest32
  outcomeDigest : Digest32

/-- An effect a transition wrote, by its Chronolog effect id. -/
structure Intention where
  id : Digest32
  topic : String
  payload : CborVal

/-- `object` is the hash of the version used up, so that what it said can still be told (`Disputes.lean`). -/
structure ConsumedMarker where
  txId : Digest32
  factId : Digest32
  authorTimeMs : Nat
  object : Digest32

/-- An import used up: the transition that used it, when, and the ledger it came from. -/
structure ImportRecord where
  txId : Digest32
  atMs : Nat
  sourceLogId : Digest32
  sourceDomainId : String

/-- The ledger's twelve tables. -/
structure LedgerState where
  logId : Digest32
  domainId : String
  objects : List VersionedObject := []
  accounts : Accounts := []
  consumed : List (ObjectRef × ConsumedMarker) := []
  definitions : List ResourceDescriptor := []
  supply : List SupplyRecord := []
  /-- Every non-fungible unit ever minted, with the transaction that minted it. -/
  units : List ((ResourceId × Digest32) × Digest32) := []
  /-- What is left of every capability ever issued, by its object id. -/
  grants : Grants := []
  programs : List (Digest32 × Program) := []
  /-- Every import ever used, by who acted on it and its `importId`. -/
  imports : List ((Digest32 × Digest32) × ImportRecord) := []
  requests : List (Digest32 × Receipt) := []
  /-- What was accepted, by its `planId`. -/
  receipts : List (Digest32 × Receipt) := []
  intentions : List Intention := []

/-- What this ledger can find out itself: whether a finding holds by its evidence, in its state. -/
structure Findings where
  evidence : List ByteArray
  holds : LedgerState → ByteArray → ByteArray → Bool

/-- What the ledger's authority and the carrying fact supply a transition. -/
structure BatchContext where
  effectiveTimeMs : Nat
  factId : Digest32
  authorityCutMs : Nat
  keys : Table
  revokedPrincipals : List PrincipalId := []
  caps : Table := []
  /-- Whether transitions may add programs. -/
  openPrograms : Bool := false
  remainingFuel : Nat
  verify : VerifySignature
  /-- How the state of a ledger is committed to, this one's and those imports are of. -/
  commits : Commitment := Prolly.commitment
  /-- Chronolog's effect id for a slot of this request. -/
  effectId : String → Digest32
  statements : List SignedStatement := []
  /-- The ledgers and committees whose imports count as `configured`. -/
  sources : List ImportSource := []
  /-- What the fact carries of other ledgers, in the order the intent names it. -/
  imports : List LedgerImport := []
  /-- What a ledger that checks another's transition says of an import that is to be from itself. -/
  vouches : LedgerImport → Bool := fun _ => true
  /-- None where no finding can stand. -/
  findings : Option Findings := none
  /-- How many bytes the fact brings beside evidence: the intent, the keys, the statements and the imports. -/
  bytes : Nat := 0

def BatchContext.evidence (c : BatchContext) : List ByteArray := (c.findings.map (·.evidence)).getD []
/-- What the transition counts before any predicate runs (`Work.lean`). -/
def BatchContext.count (c : BatchContext) (b : IntentBody) : Nat := b.count c.bytes c.evidence

/-! ## Stage 1: syntax -/

def maxInputs : Nat := 32
def maxRefs : Nat := 32
def maxOutputs : Nat := 32
def maxDeltas : Nat := 16
def maxSigners : Nat := 16
def maxImports : Nat := 8
def maxStatements : Nat := 16
def maxUses : Nat := 32
def maxRevocations : Nat := 32
def maxDefinitions : Nat := 8
def maxPrograms : Nat := 4
def maxObjectResources : Nat := 16
def maxDatumBytes : Nat := 4096

def IntentBody.statementDigests (b : IntentBody) : List Digest32 := b.readOnlyRefs.filterMap fun
  | .statement d => some d
  | _ => none
/-- The imports an intent names, each with the target whose predicate acts on it. -/
def IntentBody.namedImports (b : IntentBody) : List (Digest32 × PredicateTarget) := b.readOnlyRefs.filterMap fun
  | .imported d t => some (d, t)
  | _ => none

/-- The reference output `j` gets: a fresh id, or its input's next version. -/
def outputRef (b : IntentBody) (id : Digest32) (p : ProposedObject × Nat) : Result ObjectRef := do
  match p.1.identity with
  | .fresh | .account => .ok ⟨freshObjectId id p.2, 0⟩
  | .successor i =>
    match b.consumedInputs[i]? with
    | none => .error "intent:malformed_inputs"
    | some r => do
      require (∀ q ∈ b.proposedOutputs.take p.2, q.identity ≠ .successor i) "intent:malformed_inputs"
      require (r.version + 1 < 2^64) "object:version_overflow"
      .ok ⟨r.objectId, r.version + 1⟩

/-- Replace each `{kind: outputOrdinal, index}` in a datum by the reference of that output. A payment
    into an account leaves no object to refer to. -/
def resolveDatum (refs : List (Option ObjectRef)) : Nat → CborVal → Result CborVal
  | 0, _ => .error "intent:malformed_inputs"
  | d+1, v =>
    match v with
    | .array xs => (collect (resolveDatum refs d) xs).map .array
    | .map kvs =>
      match v.field? "kind" with
      | some (.text "outputOrdinal") =>
        match v.field? "index" with
        | some (.uint i) => match refs[i]? with
          | some (some r) => if kvs.length = 2 then .ok (fields [("kind", .text "existing"), ("objectRef", r.encode)])
              else .error "intent:malformed_inputs"
          | _ => .error "intent:malformed_inputs"
        | _ => .error "intent:malformed_inputs"
      | _ => (collect (fun (p : CborVal × CborVal) => do
          return (← resolveDatum refs d p.1, ← resolveDatum refs d p.2)) kvs).map .map
    | other => .ok other

def materializeOne (b : IntentBody) (id : Digest32) (refs : List (Option ObjectRef)) (p : ObjectRef × ProposedObject) :
    Result VersionedObject := do
  let datum ← recode "intent:malformed_inputs" (do
    encodeLedgerCbor (← resolveDatum refs 34 (← decodeLedgerCbor p.2.datum)))
  .ok {
    ref := p.1, domainId := b.domainId, ownership := p.2.ownership, resources := p.2.resources, datum,
    capability := p.2.capability, originLogId := b.logId, originDomainId := b.domainId, createdTxId := id }

/-- The outputs as objects. A payment is shown to predicates like a fresh object, but none is kept of it. -/
def materialize (b : IntentBody) (id : Digest32) : Result (List VersionedObject) := do
  let refs ← collect (outputRef b id) b.proposedOutputs.zipIdx
  let named := (refs.zip b.proposedOutputs).map fun (r, o) => if o.isPayment then none else some r
  collect (materializeOne b id named) (refs.zip b.proposedOutputs)

def withinBounds (c : BatchContext) (b : IntentBody) : Prop :=
  b.consumedInputs.length ≤ maxInputs ∧ b.withdrawals.length ≤ maxWithdrawals ∧ b.readOnlyRefs.length ≤ maxRefs ∧ b.resourceDeltas.length ≤ maxDeltas ∧
  b.proposedOutputs.length ≤ min maxOutputs b.declaredBounds.maxOutputs ∧ b.requiredSigners.length ≤ maxSigners ∧
  b.namedImports.length ≤ maxImports ∧ b.statementDigests.length ≤ maxStatements ∧ b.capabilityUses.length ≤ maxUses ∧ b.revocations.length ≤ maxRevocations ∧
  b.definitions.length ≤ maxDefinitions ∧ b.programs.length ≤ maxPrograms ∧
  (∀ o ∈ b.proposedOutputs, o.datum.size ≤ min b.declaredBounds.maxDatumBytes maxDatumBytes ∧
    o.resources.length ≤ maxObjectResources) ∧
  b.steps ≤ b.declaredBounds.maxFuel ∧ b.declaredBounds.maxFuel ≤ c.remainingFuel ∧ c.count b + b.steps ≤ c.remainingFuel
instance (c : BatchContext) (b : IntentBody) : Decidable (withinBounds c b) := by unfold withinBounds; infer_instance

/-- Someone signs or something is consumed, so a transition is never anyone's; every
    list that is a set is strictly sorted or free of repetition. -/
def wellFormed (tx : TransitionIntent) : Prop :=
  0 < tx.body.requiredSigners.length + tx.body.consumedInputs.length ∧ sortedIds tx.body.requiredSigners ∧
  sortedIds tx.body.revocations ∧
  tx.body.requiredSigners.length = tx.signatures.length ∧ sortedIds (tx.body.consumedInputs.map (·.objectId)) ∧
  tx.body.statementDigests.Nodup ∧ (tx.body.namedImports.map Prod.fst).Nodup
instance (tx : TransitionIntent) : Decidable (wellFormed tx) := by unfold wellFormed; infer_instance

def checkOutputShape (b : IntentBody) (o : ProposedObject) : Result Unit := do
  require (∀ dom ∈ (match o.ownership with | .sharedByPredicate d _ _ => some d | _ => none), dom = b.domainId) "intent:wrong_domain"
  match o.capability with
  | none => .ok ()
  | some c => do
    checkCapabilityShape c
    require (o.resources = []) "capability:carries_value"

structure Prepared where
  id : Digest32
  /-- `planId`: the transition without who signs it and what statements it relies on. -/
  plan : Digest32
  outputs : List VersionedObject
  key : Option Digest32

def syntaxStage (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) : Result Prepared := do
  let b := tx.body
  -- Every reader of a stored transition decodes what was signed, exactly
  let bytes ← recode Read.invalid (encodeLedgerCbor (encodeIntentBody b))
  let _ ← decodeAs Read.intentBody bytes
  let id ← recode Read.invalid (txId b)
  require (b.logId = s.logId ∧ b.domainId = s.domainId) "intent:wrong_domain"
  require ((∀ t ∈ b.declaredBounds.validFromMs, t ≤ c.effectiveTimeMs) ∧
    ∀ t ∈ b.declaredBounds.validUntilMs, c.effectiveTimeMs ≤ t) "bounds:invalid_window"
  require (withinBounds c b) "bounds:exceeded"
  require (wellFormed tx) "intent:malformed_inputs"
  checkAccountShapes b
  each (checkOutputShape b) b.proposedOutputs
  let outputs ← materialize b id
  require (∀ o ∈ outputs, o.datum.size ≤ min b.declaredBounds.maxDatumBytes maxDatumBytes) "bounds:exceeded"
  -- A plan happens once, whoever signs it and whatever statements it relies on. What consumes nothing could
  -- otherwise be replayed: a use of a capability, a mint, or what approvals of the plan let anyone carry out
  let plan ← recode Read.invalid (planId b)
  require (look s.receipts plan = none) "intent:duplicate_already_committed"
  let key ← recode Read.invalid (requestKey b)
  require (∀ k ∈ key, look s.requests k = none) "intent:command_id_conflict"
  .ok ⟨id, plan, outputs, key⟩

/-! ## Stage 2: signatures -/

def checkSignature (c : BatchContext) (message : Digest32) (p : PrincipalId × ByteArray) : Result Unit := do
  match c.keys.lookup p.1 with
  | none => .error "auth:unknown_principal"
  | some key => do
    require (key.size = 1952 ∧ principalId key = p.1) "auth:unknown_principal"
    require (p.1 ∉ c.revokedPrincipals) "auth:revoked"
    require (p.2.size = 3309 ∧ c.verify key message p.2 = true) "auth:invalid_signature"

def checkStatement (c : BatchContext) (b : IntentBody) (p : Digest32 × SignedStatement) : Result (Digest32 × StatementCore) := do
  let core := p.2.core
  let digest ← recode Read.invalid (statementDigest core)
  require (digest = p.1) "statement:mismatch"
  require (core.logId = b.logId ∧ core.domainId = b.domainId) "statement:wrong_domain"
  require (core.authorityCutMs ≤ b.authorityCutMs) "statement:future_authority"
  -- Someone signs every statement but a finding, which nobody does
  require ((if core.typeId = findingType then core.signers = [] ∧ c.findings.isSome else core.signers ≠ []) ∧ core.signers.length ≤ maxSigners ∧ sortedIds core.signers ∧
    core.signers.length = p.2.signatures.length ∧ core.payload.size ≤ maxDatumBytes) "statement:malformed"
  each (checkSignature c p.1) (core.signers.zip p.2.signatures)
  .ok (p.1, core)

def authenticate (c : BatchContext) (tx : TransitionIntent) (id : Digest32) : Result (List (Digest32 × StatementCore)) := do
  let b := tx.body
  require (c.authorityCutMs = b.authorityCutMs) "auth:authority_cut_mismatch"
  each (checkSignature c (sigPayload b.logId b.domainId id)) (b.requiredSigners.zip tx.signatures)
  require (c.statements.length = b.statementDigests.length) "statement:mismatch"
  collect (checkStatement c b) (b.statementDigests.zip c.statements)

/-! ## Stage 3: what the transition reads, consumes and may do -/

def LedgerState.object? (s : LedgerState) (id : ObjectId) : Option VersionedObject :=
  s.objects.find? (·.ref.objectId = id)
def LedgerState.isConsumed (s : LedgerState) (r : ObjectRef) : Prop := r ∈ s.consumed.map Prod.fst
instance (s : LedgerState) (r : ObjectRef) : Decidable (s.isConsumed r) := by unfold LedgerState.isConsumed; infer_instance

def readLive (s : LedgerState) (r : ObjectRef) : Result VersionedObject :=
  match s.object? r.objectId with
  | some o => if o.ref = r then .ok o else .error "object:not_found"
  | none => .error "object:not_found"

/-- Read an object to consume it: one already consumed is refused as such. -/
def readInput (s : LedgerState) (r : ObjectRef) : Result VersionedObject := do
  require (¬s.isConsumed r) "object:already_consumed"
  readLive s r

structure References where
  objects : List VersionedObject := []
  /-- The imports read so far, each under the id the intent names and for the target it names. -/
  imports : List ((Digest32 × PredicateTarget) × LedgerImport) := []

def readReference (c : BatchContext) (s : LedgerState) (b : IntentBody) (a : References) : ReadOnlyRef → Result References
  | .statement _ => .ok a
  | .object r => do
    require (r ∉ b.consumedInputs ∧ ∀ o ∈ a.objects, o.ref ≠ r) "intent:malformed_inputs"
    let o ← readLive s r
    .ok { a with objects := a.objects ++ [o] }
  | .imported id target =>
    match c.imports[a.imports.length]? with
    | none => .error "import:mismatch"
    | some x => do
      let named ← recode Read.invalid x.id
      require (named = id) "import:mismatch"
      checkImport c.verify c.commits x
      require (c.vouches x = true) "import:not_so"
      .ok { a with imports := a.imports ++ [((id, target), x)] }

/-- Who acts on an import: the object, the owner of its accounts, or the resource, whose predicate runs
    for the import's target; none when no predicate does. An output cannot act on one: every new object
    would be someone new. -/
def importActor (b : IntentBody) (l : Loaded) (definition : ResourceId → Option ResourceDescriptor) : PredicateTarget → Option Digest32
  | .input i => l.inputs[i]?.bind fun o => if o.ownership.program.isSome then some o.ref.objectId else none
  | .output _ => none
  | .resourceDelta i => b.resourceDeltas[i]?.bind fun d =>
    ((definition d.entry.resourceId).bind (·.policyPredicateRef)).map fun _ => d.entry.resourceId
  | .withdrawal i => b.withdrawals[i]?.bind fun w => (owningObject l w.principalId).map fun _ => w.principalId
  | .grant _ | .revocation _ => none

/-- An import is used up for its actor alone, so nobody can use up what is meant for someone else. -/
def useImport (s : LedgerState) (b : IntentBody) (l : Loaded) (definition : ResourceId → Option ResourceDescriptor)
    (x : (Digest32 × PredicateTarget) × LedgerImport) : Result ImportUse :=
  match importActor b l definition x.1.2 with
  | none => .error "import:bad_target"
  | some actor => do
    require ((actor, x.1.1) ∉ s.imports.map Prod.fst) "import:already_used"
    .ok ⟨actor, x.1.1, x.1.2, x.2⟩

def checkNewOutput (s : LedgerState) (o : VersionedObject) : Result Unit := do
  require (o.ownership = .immutable → o.ref.version = 0) "object:invalid_version"
  require (o.ref.version = 0 → s.object? o.ref.objectId = none ∧ ¬s.isConsumed o.ref) "object:already_exists"

def publish (c : BatchContext) (raw : ByteArray) : Result (Digest32 × Program) := do
  require (c.openPrograms = true) "predicate:programs_closed"
  let p ← recode "predicate:invalid_program" (CRL.decodeProgram raw)
  let ref ← recode "predicate:invalid_program" p.ref
  .ok (ref, p)

/-- What a transition may refer to by id: its own programs and definitions, then the ledger's. -/
structure Known where
  program : Digest32 → Option Program
  definition : ResourceId → Option ResourceDescriptor

def knownTo (s : LedgerState) (b : IntentBody) (published : List (Digest32 × Program)) : Known where
  program r := (published.lookup r).or (s.programs.lookup r)
  definition r := (b.definitions.find? (·.resourceId = r)).or (s.definitions.find? (·.resourceId = r))

def checkDefinition (s : LedgerState) (b : IntentBody) (k : Known) (p : ResourceDescriptor × Nat) : Result Unit := do
  let d := p.1
  require (d.originLogId = b.logId ∧ d.originDomainId = b.domainId) "resource:invalid_descriptor"
  checkDescriptor d
  require (d.issuerPrincipalId ∈ b.requiredSigners) "resource:issuer_unsigned"
  require ((∀ x ∈ s.definitions, x.resourceId ≠ d.resourceId) ∧ ∀ x ∈ b.definitions.take p.2, x.resourceId ≠ d.resourceId)
    "resource:already_defined"
  require (∀ r ∈ d.policyPredicateRef, (k.program r).isSome = true) "predicate:unknown_program"

/-- An output guarded by a program the ledger lacks could never be spent; an output settles at most
    one input, and only a predicate-guarded one. -/
def checkOutputGuard (k : Known) (inputs : List VersionedObject) (o : ProposedObject) : Result Unit := do
  require (∀ r ∈ o.ownership.program, (k.program r).isSome = true) "predicate:unknown_program"
  require (∀ i ∈ o.allocatedTo, (inputs[i]?.bind (·.ownership.program)).isSome = true) "intent:bad_allocation"

structure Authorized where
  loaded : Loaded
  imports : List ImportUse
  published : List (Digest32 × Program)
  /-- The uses, the acts among them, and `grants` with revocations and charges applied. -/
  authority : Authority

def readStage (c : BatchContext) (s : LedgerState) (b : IntentBody) (outputs : List VersionedObject) : Result Authorized := do
  let inputs ← collect (readInput s) b.consumedInputs
  let refs ← steps (readReference c s b) {} b.readOnlyRefs
  require (refs.imports.length = c.imports.length) "import:mismatch"
  require ((touchedAccounts b).length ≤ maxAccounts) "bounds:exceeded"
  let imports ← collect (useImport s b ⟨inputs, refs.objects, outputs⟩ (knownTo s b []).definition) refs.imports
  require (∀ o ∈ inputs, o.ownership ≠ .immutable) "object:immutable_consumed"
  each (checkNewOutput s) outputs
  let published ← collect (publish c) b.programs
  let k := knownTo s b published
  each (checkDefinition s b k) b.definitions.zipIdx
  each (checkOutputGuard k inputs) b.proposedOutputs
  let loaded : Loaded := ⟨inputs, refs.objects, outputs⟩
  let authority ← authorize b c.effectiveTimeMs k.definition s.grants loaded
  .ok ⟨loaded, imports, published, authority⟩

/-! ## Stage 4: conservation, accounts and capability outputs -/

def LedgerState.ledgered (s : LedgerState) (k : Known) : Ledgered := ⟨k.definition, s.supply, s.units.map Prod.fst⟩

def settleStage (c : BatchContext) (s : LedgerState) (b : IntentBody) (a : Authorized) : Result (Balance × Accounts × Grants) := do
  let balance ← checkConservation (s.ledgered (knownTo s b a.published)) b a.loaded.inputs
  let accounts ← settleAccounts s.accounts b
  let grants ← checkCapabilityOutputs b c.effectiveTimeMs a.loaded a.authority.grants
  .ok (balance, accounts, grants)

/-! ## Stage 5: predicates -/

/-- Whether creating an output runs its predicate. -/
def OwnershipGuard.onInit : OwnershipGuard → Option Digest32
  | .ownedByPredicate r _ true | .sharedByPredicate _ r _ => some r
  | _ => none

/-- The predicates that judge something other than a consumption: of outputs, of deltas, then of what is
    done in the names of objects: withdrawals from their accounts, grants and revocations. -/
def otherPredicates (g : Grants) (b : IntentBody) (l : Loaded) (k : Known) : List (PredicateTarget × Digest32) :=
  b.proposedOutputs.zipIdx.filterMap (fun (o, i) => o.ownership.onInit.map (PredicateTarget.output i, ·)) ++
  (b.resourceDeltas.zipIdx.filterMap (fun (d, i) =>
    ((k.definition d.entry.resourceId).bind (·.policyPredicateRef)).map (PredicateTarget.resourceDelta i, ·)) ++
  (b.withdrawals.zipIdx.filterMap (fun (w, i) =>
    ((owningObject l w.principalId).bind (·.ownership.program)).map (PredicateTarget.withdrawal i, ·)) ++
  (b.proposedOutputs.zipIdx.filterMap (fun (o, i) =>
    ((grantingObject l o).bind (·.ownership.program)).map (PredicateTarget.grant i, ·)) ++
  b.revocations.zipIdx.filterMap fun (id, i) =>
    ((revokingObject g b.requiredSigners l id).bind (·.ownership.program)).map (PredicateTarget.revocation i, ·))))
/-- The predicates a transition must satisfy, from state and outputs alone: those of its inputs, then the others. -/
def requiredPredicates (g : Grants) (b : IntentBody) (l : Loaded) (k : Known) : List (PredicateTarget × Digest32) :=
  l.inputs.zipIdx.filterMap (fun (o, i) => o.ownership.program.map (PredicateTarget.input i, ·)) ++ otherPredicates g b l k

def checkRedeemers (required : List (PredicateTarget × Digest32)) (rs : List TargetedRedeemer) : Result Unit := do
  require (required.length ≤ rs.length) "predicate:missing_redeemer"
  require (rs.map (·.target) = required.map Prod.fst) "predicate:unexpected_redeemer"

def consumedTopic : String := "ledger.consumed"
/-- The slot of the effect a guarded consumption writes. -/
def consumptionSlot (r : ObjectRef) : String := Prolly.lowerHex r.objectId ++ ":" ++ toString r.version

private def hexText (b : ByteArray) : CborVal := .text (Prolly.lowerHex b)

/-- One settled output, as its proposal made it: a payment into an account left no object. -/
def paidView (x : VersionedObject × ProposedObject) : CborVal :=
  let o := x.1
  fields [
  ("objectId", if x.2.isPayment then .text "" else hexText o.ref.objectId),
  ("version", .text (if x.2.isPayment then "" else toString o.ref.version)),
  ("owner", match o.ownership with | .ownedByPrincipal p => hexText p | _ => .text ""),
  ("resources", .array (o.resources.map fun r => fields [("resourceId", hexText r.resourceId),
    ("quantity", .text (toString r.quantity)), ("units", .array (r.unitIds.map hexText))]))]

/-- The outputs that settle input `i`, each with its proposal. -/
def allocatedPairs (b : IntentBody) (outputs : List VersionedObject) (i : Nat) : List (VersionedObject × ProposedObject) :=
  (outputs.zip b.proposedOutputs).filter (·.2.allocatedTo = some i)
def allocatedOutputs (b : IntentBody) (outputs : List VersionedObject) (i : Nat) : List VersionedObject :=
  (allocatedPairs b outputs i).map Prod.fst

/-- What a guarded consumption did, from the accepted transition itself. -/
def consumption (t : CheckedTx) (o : VersionedObject) (i : Nat) (predicate : Digest32) (redeemer : ByteArray) : EffectIntent where
  slot := consumptionSlot o.ref
  topic := consumedTopic
  payload := fields [("txId", hexText t.txId), ("objectId", hexText o.ref.objectId), ("version", .text (toString o.ref.version)),
    ("predicate", hexText predicate), ("datum", hexText o.datum), ("redeemer", hexText redeemer),
    ("outputs", .array ((allocatedPairs t.body t.loaded.outputs i).map paidView))]

/-- The effect one satisfied predicate leaves: a consumption for an input, nothing otherwise. -/
def effectOf (t : CheckedTx) (target : PredicateTarget) (predicate : Digest32) (redeemer : ByteArray) : List EffectIntent :=
  match target with
  | .input i => (t.loaded.inputs[i]?).toList.map fun o => consumption t o i predicate redeemer
  | _ => []

/-- One predicate: the fuel it is charged, and whether it accepts. -/
def runPredicate (t : CheckedTx) (k : Known) (q : (PredicateTarget × Digest32) × TargetedRedeemer) : Nat × Result Unit :=
  match k.program q.1.2 with
  | none => (0, .error "predicate:unknown_program")
  | some p => match predicateContext t q.1.1 p q.1.2 q.2.redeemer, checkProgram p with
    | .error e, _ => (0, .error e)
    | _, none => (0, .error "predicate:invalid_program")
    | .ok ctx, some e =>
      let run := (plan e).run ctx [ctx.redeemerVal, ctx.targetDatumVal]
      if q.2.fuelLimit < run.steps then (q.2.fuelLimit, .error "predicate:fuel_exhausted")
      else match run.value with
        | .done .accept => (run.steps, .ok ())
        | .done (.reject code) => (run.steps, .error ("predicate:rejected(" ++ toString code ++ ")"))
        | _ => (run.steps, .error "predicate:type_error")

/-- Run the required predicates in order. The first failure fixes the charged fuel. -/
def runPredicates (t : CheckedTx) (k : Known) : List ((PredicateTarget × Digest32) × TargetedRedeemer) → Nat × Result (List EffectIntent)
  | [] => (0, .ok [])
  | q :: rest => match runPredicate t k q with
    | (n, .error e) => (n, .error e)
    | (n, .ok ()) => match runPredicates t k rest with
      | (m, .error e) => (n + m, .error e)
      | (m, .ok effects) => (n + m, .ok (effectOf t q.1.1 q.1.2 q.2.redeemer ++ effects))

/-- The findings among the statements, by their payloads. -/
def findingsOf (statements : List (Digest32 × StatementCore)) : List ByteArray :=
  (statements.filter (·.2.typeId = findingType)).map (·.2.payload)

/-- The last check, after every predicate: what the transition says this ledger found itself. -/
def checkFindings (c : BatchContext) (s : LedgerState) (statements : List (Digest32 × StatementCore)) : Result Unit := do
  let f := c.findings.getD ⟨[], fun _ _ _ => false⟩
  require ((findingsOf statements).length = f.evidence.length) "finding:mismatch"
  require (∀ p ∈ (findingsOf statements).zip f.evidence, f.holds s p.1 p.2 = true) "finding:not_found"

/-! ## Stage 6: commit -/

/-- What a marker keeps of the object it is for. -/
def objectHash (o : VersionedObject) : Digest32 :=
  match encodeLedgerCbor o.encode with | .ok b => sha256 b | .error _ => ByteArray.empty

def receiptFor (id : Digest32) : Receipt :=
  ⟨id, match encodeLedgerCbor (.array [.text "accepted", .bytes id]) with | .ok b => sha256 b | .error _ => ByteArray.empty⟩

/-- The outputs that are objects: all but the payments into accounts. -/
def keptOutputs (b : IntentBody) (outputs : List VersionedObject) : List VersionedObject :=
  ((outputs.zip b.proposedOutputs).filter (!·.2.isPayment)).map Prod.fst

def commit (c : BatchContext) (s : LedgerState) (b : IntentBody) (p : Prepared) (a : Authorized) (balance : Balance)
    (accounts : Accounts) (grants : Grants) (effects : List EffectIntent) : LedgerState where
  logId := s.logId
  domainId := s.domainId
  objects := keptOutputs b p.outputs ++ s.objects.filter fun o => o.ref.objectId ∉ b.consumedInputs.map (·.objectId)
  accounts := accounts
  consumed := b.consumedInputs.map (fun r => (r, ⟨p.id, c.factId, c.effectiveTimeMs, ((s.object? r.objectId).map objectHash).getD ByteArray.empty⟩)) ++ s.consumed
  definitions := b.definitions ++ s.definitions
  supply := balance.supply ++ s.supply.filter fun x => x.resourceId ∉ balance.supply.map (·.resourceId)
  units := balance.minted.map (·, p.id) ++ s.units
  grants := grants
  programs := a.published.foldl (fun t (r, q) => put t r q) s.programs
  imports := a.imports.map (fun x => ((x.actor, x.id), ⟨p.id, c.effectiveTimeMs, x.carried.attestation.logId, x.carried.attestation.domainId⟩)) ++ s.imports
  requests := match p.key with
    | some k => put s.requests k (receiptFor p.id)
    | none => s.requests
  receipts := put s.receipts p.plan (receiptFor p.id)
  intentions := effects.map (fun e => ⟨c.effectId e.slot, e.topic, e.payload⟩) ++
    s.intentions.filter fun i => i.id ∉ effects.map (c.effectId ·.slot)

/-! ## The transition -/

/-- Everything an accepted transition did. -/
structure Accepted where
  next : LedgerState
  /-- What its predicates took. -/
  steps : Nat
  /-- With what it counted before (`BatchContext.count`). -/
  fuel : Nat
  prepared : Prepared
  statements : List (Digest32 × StatementCore)
  authorized : Authorized
  balance : Balance
  accounts : Accounts
  grants : Grants
  effects : List EffectIntent

inductive Outcome where
  | accepted (a : Accepted)
  | rejected (code : String) (stage fuel : Nat)

def checkedView (c : BatchContext) (s : LedgerState) (b : IntentBody) (p : Prepared) (statements : List (Digest32 × StatementCore))
    (a : Authorized) : CheckedTx :=
  ⟨b, p.id, c.effectiveTimeMs, a.loaded, statements, a.imports, c.sources, a.authority.acts, s.accounts, c.caps, s.grants⟩

/-- The pure six-stage transition. A refused one writes nothing, and counts all the same. -/
def transition (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) : Outcome :=
  let b := tx.body
  let count := c.count b
  match syntaxStage c s tx with
  | .error e => .rejected e 1 count
  | .ok p => match authenticate c tx p.id with
    | .error e => .rejected e 2 count
    | .ok statements => match readStage c s b p.outputs with
      | .error e => .rejected e 3 count
      | .ok a => match settleStage c s b a with
        | .error e => .rejected e 4 count
        | .ok (balance, accounts, grants) =>
          let k := knownTo s b a.published
          let required := requiredPredicates s.grants b a.loaded k
          match checkRedeemers required b.redeemersByTarget with
          | .error e => .rejected e 5 count
          | .ok () => match runPredicates (checkedView c s b p statements a) k (required.zip b.redeemersByTarget) with
            | (n, .error e) => .rejected e 5 (count + n)
            | (n, .ok effects) => match checkFindings c s statements with
              | .error e => .rejected e 5 (count + n)
              | .ok () => .accepted ⟨commit c s b p a balance accounts grants effects, n, count + n, p, statements, a, balance, accounts, grants, effects⟩

/-- Stage 0, and all that follows: `intent` as it came, and whether what came with it could be read. What costs
    too much by its bytes alone is not read, and what cannot be read counts its bytes. -/
def receive (c : BatchContext) (s : LedgerState) (intent : ByteArray) (whole : Bool) : Outcome :=
  let bytes := bytesCost c.bytes c.evidence
  if c.remainingFuel < bytes then .rejected "bounds:exceeded" 0 bytes
  else match decodePart Read.transitionIntent intent, whole with
    | .ok tx, true => transition c s tx
    | _, _ => .rejected Read.invalid 0 bytes

/-- The state after a transition, accepted or not. -/
def Outcome.state (s : LedgerState) : Outcome → LedgerState
  | .accepted a => a.next
  | .rejected .. => s
def Outcome.code : Outcome → String
  | .accepted _ => "accepted"
  | .rejected e _ _ => e
def Outcome.stage : Outcome → Nat
  | .accepted _ => 6
  | .rejected _ n _ => n
def Outcome.fuel : Outcome → Nat
  | .accepted a => a.fuel
  | .rejected _ _ n => n

/-! ## The state commitment -/

/-- The ledger's twelve tables as rows of bytes (`state.ts`): each table, also an empty one, once. -/
def LedgerState.tables (s : LedgerState) : Result Tables := do
  let table := fun (name : String) (rows : List (ByteArray × CborVal)) => do
    return (name, ← rows.mapM fun (k, v) => do return (k, ← encodeLedgerCbor v))
  let receipt := fun (r : Receipt) => fields [("txId", .bytes r.txId), ("outcomeDigest", .bytes r.outcomeDigest)]
  let consumed ← s.consumed.mapM fun (r, m) => do
    return (← encodeLedgerCbor (.array [.bytes r.objectId, .uint r.version]),
      fields [("txId", .bytes m.txId), ("factId", .bytes m.factId), ("authorTimeMs", .uint m.authorTimeMs), ("object", .bytes m.object)])
  return [← table "accounts" (s.accounts.map fun ((p, r), n) => (p ++ r, fields [("balance", amountBytes n.val)])), ← table "consumed" consumed,
    ← table "definitions" (s.definitions.map fun d => (d.resourceId, d.encode)), ← table "grants" (s.grants.map fun (id, g) => (id, g.encode)),
    ← table "imports" (s.imports.map fun ((actor, id), m) => (actor ++ id, fields [("txId", .bytes m.txId), ("atMs", .uint m.atMs),
      ("sourceLogId", .bytes m.sourceLogId), ("sourceDomainId", .text m.sourceDomainId)])),
    ← table "intentions" (s.intentions.map fun i => (i.id, fields [("id", .bytes i.id), ("topic", .text i.topic), ("payload", i.payload)])),
    ← table "objects" (s.objects.map fun o => (o.ref.objectId, o.encode)), ("programs", ← s.programs.mapM fun (r, p) => do return (r, ← p.encode)),
    ← table "receipts" (s.receipts.map fun (k, r) => (k, receipt r)), ← table "requests" (s.requests.map fun (k, r) => (k, receipt r)),
    ← table "supply" (s.supply.map fun x => (x.resourceId, x.encode)), ← table "units" (s.units.map fun ((r, u), id) => (r ++ u, fields [("mintTxId", .bytes id)]))]

/-- A ledger's state commitment, `domainStateRoot` everywhere: the root of its tables. -/
def LedgerState.root (commits : Commitment) (s : LedgerState) : Result Digest32 := do commits.rootOf (← s.tables)

end ChronologLedger
