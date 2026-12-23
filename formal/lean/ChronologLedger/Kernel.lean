import ChronologLedger.Work
import ChronologLedger.View
import ChronologLedger.Accounts
import ChronologLedger.Effects

/-!
# The transition kernel (Spec 03)

It decides one ledger transition against the ledger's tables, in six stages. It knows no module:
escrow, votes and every other feature are programs of the `programs` table, run on what the stages
before have checked. The stages, their order and their refusal codes are those of the module every replica
runs (`crates/ledger`); `conformance/transition-parity.test.ts` runs both on the same inputs.

Every row lies in one topic (`LedgerState.tables`). A transition names its topics by its bytes alone (`topicsOf`).
-/

namespace ChronologLedger

open CRL (Program checkProgram plan)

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

/-- What was carried out in an account's name and can be tried again until a time in this period, each with its
    transaction. They go together, once the next period but one begins. -/
structure Marks where
  period : Nat
  done : List (Digest32 × Digest32)

/-- What a ledger knows. -/
structure LedgerState where
  logId : Digest32
  domainId : String
  objects : List VersionedObject := []
  accounts : Accounts := []
  /-- The rows that were laid, by id, with something left in each. -/
  laid : LaidRows := []
  consumed : List (HeldRef × ConsumedMarker) := []
  definitions : List ResourceDescriptor := []
  supply : List SupplyRecord := []
  /-- Every non-fungible unit ever minted, with the transaction that minted it. -/
  units : List ((ResourceId × Digest32) × Digest32) := []
  /-- What is left of every capability ever issued, by whoever gave the first of its line and its object id. -/
  grants : Grants := []
  programs : List (Digest32 × Program) := []
  /-- Every import ever used: where, by who acted on it, and its `importId`. -/
  imports : List ((Topic × Digest32 × Digest32) × ImportRecord) := []
  /-- The marks of each account in two halves, that of the even periods and that of the odd ones. -/
  marks : List ((PrincipalId × Bool) × Marks) := []
  /-- What can happen only once at all, by account and id, with its transaction. -/
  forever : List ((PrincipalId × Digest32) × Digest32) := []
  /-- Each in the topic of the contract that was used. -/
  intentions : List (Topic × Intention) := []

/-- What this ledger can find out itself: whether a finding holds by its evidence, in its state. -/
structure Findings where
  evidence : List ByteArray
  holds : LedgerState → ByteArray → ByteArray → Bool
  /-- The objects of this ledger that the evidence rests on. -/
  looks : List HeldRef := []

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
  commits : Commitment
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
def BatchContext.looks (c : BatchContext) : List HeldRef := (c.findings.map (·.looks)).getD []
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
def maxGuards : Nat := 64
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
  b.definitions.length ≤ maxDefinitions ∧ b.programs.length ≤ maxPrograms ∧ b.guards.length ≤ maxGuards ∧
  b.sources.length ≤ maxRows ∧ b.takes.length ≤ maxTakes ∧ b.wants.length ≤ maxWants ∧
  (∀ o ∈ b.proposedOutputs, o.datum.size ≤ min b.declaredBounds.maxDatumBytes maxDatumBytes ∧
    o.resources.length ≤ maxObjectResources) ∧
  b.steps ≤ b.declaredBounds.maxFuel ∧ b.declaredBounds.maxFuel ≤ c.remainingFuel ∧ c.count b + b.steps ≤ c.remainingFuel
instance (c : BatchContext) (b : IntentBody) : Decidable (withinBounds c b) := by unfold withinBounds; infer_instance

/-- Every list that is a set is strictly sorted or free of repetition. That a transition is never anyone's follows from
    `once`, whose account has to agree. -/
def wellFormed (tx : TransitionIntent) : Prop :=
  sortedIds tx.body.requiredSigners ∧ sortedIds tx.body.guards ∧ sortedIds (tx.body.revocations.map (·.id)) ∧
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

/-! What is carried out at most once (Spec 14 §3). -/

/-- How long marks lie together, in minutes: 32 days. Nothing can be tried for longer. -/
def oncePeriod : Nat := 32 * 24 * 60

/-- How long it can be tried follows from its id, for whoever signs that again takes over the whole id. -/
def checkOnce (b : IntentBody) (nowMs : Nat) : Result Unit :=
  match b.once.until_ with
  | none => .ok ()
  | some n => do
    require (∃ t ∈ b.declaredBounds.validUntilMs, t ≤ n * 60000) "once:window"
    require (n ≤ nowMs / 60000 + oncePeriod) "once:too_far"

/-- The half of the marks where this one lies, and its period, if the mark goes some time. -/
def Once.half (o : Once) : Option ((PrincipalId × Bool) × Nat) :=
  o.until_.map fun n => ((o.at_, n / oncePeriod % 2 = 1), n / oncePeriod)

/-- Whether it was carried out. Marks of another period are all over: none of them can be tried any more. -/
def LedgerState.done (s : LedgerState) (o : Once) : Prop := match o.half with
  | none => (look s.forever (o.at_, o.id)).isSome
  | some (half, period) => ∃ m ∈ look s.marks half, m.period = period ∧ (look m.done o.id).isSome
instance (s : LedgerState) (o : Once) : Decidable (s.done o) := by unfold LedgerState.done; split <;> infer_instance

/-- Leaves the mark. The marks of a period that is over go with the first one of the next in their place. -/
def LedgerState.mark (s : LedgerState) (o : Once) (tx : Digest32) : LedgerState := match o.half with
  | none => { s with forever := put s.forever (o.at_, o.id) tx }
  | some (half, period) =>
    let before := match look s.marks half with
      | some m => if m.period = period then m.done else []
      | none => []
    { s with marks := put s.marks half ⟨period, put before o.id tx⟩ }

/-- The programs whose word a transition needs for what is there already, as far as the state tells: those that guard what
    it consumes, whatever version of it lies there, and those that decide over what it mints or burns. -/
def LedgerState.deciding (s : LedgerState) (b : IntentBody) : List Digest32 :=
  b.consumedInputs.filterMap (fun r => (s.objects.find? fun o => o.ref.objectId = r.objectId ∧ o.held.topic = r.topic).bind (·.ownership.program)) ++
  b.resourceDeltas.filterMap fun d =>
    ((b.definitions ++ s.definitions).find? (·.resourceId = d.entry.resourceId)).bind (·.policyPredicateRef)

structure Prepared where
  id : Digest32
  uses : Uses
  outputs : List VersionedObject

def syntaxStage (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) : Result Prepared := do
  let b := tx.body
  -- Every reader of a stored transition decodes what was signed, exactly
  let bytes ← recode Read.invalid (encodeLedgerCbor (encodeIntentBody b))
  let _ ← decodeAs Read.intentBody bytes
  let id ← recode Read.invalid (txId b)
  require (b.logId = s.logId ∧ b.domainId = s.domainId) "intent:wrong_domain"
  require ((∀ t ∈ b.declaredBounds.validFromMs, t ≤ c.effectiveTimeMs) ∧
    ∀ t ∈ b.declaredBounds.validUntilMs, c.effectiveTimeMs ≤ t) "bounds:invalid_window"
  checkOnce b c.effectiveTimeMs
  require (withinBounds c b) "bounds:exceeded"
  require (wellFormed tx) "intent:malformed_inputs"
  checkAccountShapes b
  checkRowShapes b
  each (checkOutputShape b) b.proposedOutputs
  let outputs ← materialize b id
  require (∀ o ∈ outputs, o.datum.size ≤ min b.declaredBounds.maxDatumBytes maxDatumBytes) "bounds:exceeded"
  let uses := topicsOf b id c.looks
  -- Which program decides about what is there is all that its author has to say of their own
  require (∀ p ∈ s.deciding b, (uses.how (.program p)).isSome = true) "topic:not_named"
  -- What consumes nothing could otherwise be repeated: a payment, a mint, or something that approvals let anyone
  -- carry out. Whoever signs it, and whatever statements it relies on, it happens once
  require (¬s.done b.once) "once:done"
  .ok ⟨id, uses, outputs⟩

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
def LedgerState.isConsumed (s : LedgerState) (r : HeldRef) : Prop := r ∈ s.consumed.map Prod.fst
instance (s : LedgerState) (r : HeldRef) : Decidable (s.isConsumed r) := by unfold LedgerState.isConsumed; infer_instance

/-- An object, where whoever names it says that it lies. -/
def readLive (s : LedgerState) (r : HeldRef) : Result VersionedObject :=
  match s.object? r.objectId with
  | some o => if o.held = r then .ok o else .error "object:not_found"
  | none => .error "object:not_found"

/-- Read an object to consume it: one already consumed is refused as such. -/
def readInput (s : LedgerState) (r : HeldRef) : Result VersionedObject := do
  require (¬s.isConsumed r) "object:already_consumed"
  readLive s r

structure References where
  objects : List VersionedObject := []
  /-- The imports read so far, each under the id the intent names and for the target it names. -/
  imports : List ((Digest32 × PredicateTarget) × LedgerImport) := []

def readReference (c : BatchContext) (s : LedgerState) (b : IntentBody) (a : References) : ReadOnlyRef → Result References
  | .statement _ => .ok a
  | .object r => do
    require (r.toObjectRef ∉ b.consumedInputs.map (·.toObjectRef) ∧ ∀ o ∈ a.objects, o.ref ≠ r.toObjectRef) "intent:malformed_inputs"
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

/-- Who acts on an import, and the topic where that is marked: the object, the owner of the account it pays from, or the
    resource, whose predicate runs for the import's target; none when no predicate does. An object and its account are
    two: a vault can begin to close by the same state that then pays. An output cannot act on one: every new object would
    be someone new. -/
def importActor (b : IntentBody) (l : Loaded) (definition : ResourceId → Option ResourceDescriptor) : PredicateTarget → Option (Topic × Digest32)
  | .input i => l.inputs[i]?.bind fun o => if o.ownership.program.isSome then some (o.held.topic, o.ref.objectId) else none
  | .output _ => none
  | .resourceDelta i => b.resourceDeltas[i]?.bind fun d =>
    ((definition d.entry.resourceId).bind (·.policyPredicateRef)).map fun _ => (.supply d.entry.resourceId, d.entry.resourceId)
  | .withdrawal i => b.withdrawals[i]?.bind fun w => (owningObject l w.principalId).map fun _ => (.account w.principalId, w.principalId)
  | .grant _ | .revocation _ => none

/-- An import is used up for its actor alone, so nobody can use up what is meant for someone else. -/
def useImport (s : LedgerState) (b : IntentBody) (l : Loaded) (definition : ResourceId → Option ResourceDescriptor)
    (x : (Digest32 × PredicateTarget) × LedgerImport) : Result ImportUse :=
  match importActor b l definition x.1.2 with
  | none => .error "import:bad_target"
  | some (topic, actor) => do
    require ((topic, actor, x.1.1) ∉ s.imports.map Prod.fst) "import:already_used"
    .ok ⟨topic, actor, x.1.1, x.1.2, x.2⟩

/-- That nothing new has the id of something else needs no look: it is made from this transaction, and `once` lets that
    happen a single time. -/
def checkNewOutput (o : VersionedObject) : Result Unit :=
  require (o.ownership = .immutable → o.ref.version = 0) "object:invalid_version"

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
  /-- The rows it takes from, as they were. -/
  rows : Rows.State
  imports : List ImportUse
  published : List (Digest32 × Program)
  /-- The uses, the acts among them, and `grants` with revocations and charges applied. -/
  authority : Authority

def readStage (c : BatchContext) (s : LedgerState) (b : IntentBody) (outputs : List VersionedObject) : Result Authorized := do
  let inputs ← collect (readInput s) b.consumedInputs
  let refs ← steps (readReference c s b) {} b.readOnlyRefs
  require (refs.imports.length = c.imports.length) "import:mismatch"
  let rows ← collect (loadRow s.accounts s.laid) b.sources
  require ((touchedAccounts b rows).length ≤ maxAccounts) "bounds:exceeded"
  let imports ← collect (useImport s b ⟨inputs, refs.objects, outputs⟩ (knownTo s b []).definition) refs.imports
  require (∀ o ∈ inputs, o.ownership ≠ .immutable) "object:immutable_consumed"
  each checkNewOutput outputs
  let published ← collect (publish c) b.programs
  let k := knownTo s b published
  each (checkDefinition s b k) b.definitions.zipIdx
  each (checkOutputGuard k inputs) b.proposedOutputs
  let loaded : Loaded := ⟨inputs, refs.objects, outputs⟩
  let authority ← authorize b c.effectiveTimeMs k.definition s.grants loaded
  .ok ⟨loaded, rows, imports, published, authority⟩

/-! ## Stage 4: conservation, accounts and capability outputs -/

def LedgerState.ledgered (s : LedgerState) (k : Known) : Ledgered := ⟨k.definition, s.supply, s.units.map Prod.fst⟩

def settleStage (c : BatchContext) (s : LedgerState) (b : IntentBody) (a : Authorized) : Result (Balance × Rows.State × Accounts × Grants) := do
  let balance ← checkConservation (s.ledgered (knownTo s b a.published)) b a.loaded.inputs
  let after ← deal c.effectiveTimeMs b a.rows
  let accounts ← settleAccounts s.accounts b a.rows
  let grants ← checkCapabilityOutputs b c.effectiveTimeMs a.loaded a.authority.grants
  .ok (balance, after, accounts, grants)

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
  b.revocations.zipIdx.filterMap fun (r, i) =>
    ((revokingObject g b.requiredSigners l r).bind (·.ownership.program)).map (PredicateTarget.revocation i, ·))))
/-- The predicates a transition must satisfy, from state and outputs alone: those of its inputs, then the others. -/
def requiredPredicates (g : Grants) (b : IntentBody) (l : Loaded) (k : Known) : List (PredicateTarget × Digest32) :=
  l.inputs.zipIdx.filterMap (fun (o, i) => o.ownership.program.map (PredicateTarget.input i, ·)) ++ otherPredicates g b l k

def checkRedeemers (required : List (PredicateTarget × Digest32)) (rs : List TargetedRedeemer) : Result Unit := do
  require (required.length ≤ rs.length) "predicate:missing_redeemer"
  require (rs.map (·.target) = required.map Prod.fst) "predicate:unexpected_redeemer"

/-- Whether a contract that takes part is the one in whose name something is carried out. -/
def answersFor (g : Grants) (b : IntentBody) (l : Loaded) : PredicateTarget × Digest32 → Bool := fun (target, _) =>
  let object := match target with
    | .input i => l.inputs[i]?
    | .output i => l.outputs[i]?
    | .resourceDelta _ => none
    | .withdrawal i => b.withdrawals[i]?.bind fun w => owningObject l w.principalId
    | .grant i => b.proposedOutputs[i]?.bind (grantingObject l)
    | .revocation i => b.revocations[i]?.bind (revokingObject g b.requiredSigners l)
  object.any fun o => objectPrincipal o.ref.objectId = b.once.at_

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

/-- The effect one satisfied predicate leaves, and where: a consumption for an input, nothing otherwise. -/
def effectOf (t : CheckedTx) (target : PredicateTarget) (predicate : Digest32) (redeemer : ByteArray) : List (Topic × EffectIntent) :=
  match target with
  | .input i => (t.loaded.inputs[i]?).toList.map fun o => (o.held.topic, consumption t o i predicate redeemer)
  | _ => []

/-- One predicate: the fuel it is charged, and whether it accepts. -/
def runPredicate (t : CheckedTx) (k : Known) (uses : Uses) (q : (PredicateTarget × Digest32) × TargetedRedeemer) : Nat × Result Unit :=
  -- That of an object which is only read is asked for no sooner than here, for it may have nothing to say
  if uses.how (.program q.1.2) = none then (0, .error "topic:not_named") else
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
def runPredicates (t : CheckedTx) (k : Known) (uses : Uses) : List ((PredicateTarget × Digest32) × TargetedRedeemer) → Nat × Result (List (Topic × EffectIntent))
  | [] => (0, .ok [])
  | q :: rest => match runPredicate t k uses q with
    | (n, .error e) => (n, .error e)
    | (n, .ok ()) => match runPredicates t k uses rest with
      | (m, .error e) => (n + m, .error e)
      | (m, .ok effects) => (n + m, .ok (effectOf t q.1.1 q.1.2 q.2.redeemer ++ effects))

/-- The findings among the statements, by their payloads. -/
def findingsOf (statements : List (Digest32 × StatementCore)) : List ByteArray :=
  (statements.filter (·.2.typeId = findingType)).map (·.2.payload)

/-- The last check, after every predicate: what the transition says this ledger found itself. -/
def checkFindings (c : BatchContext) (s : LedgerState) (statements : List (Digest32 × StatementCore)) : Result Unit := do
  let f := c.findings.getD ⟨[], fun _ _ _ => false, []⟩
  require ((findingsOf statements).length = f.evidence.length) "finding:mismatch"
  require (∀ p ∈ (findingsOf statements).zip f.evidence, f.holds s p.1 p.2 = true) "finding:not_found"

/-! ## Stage 6: commit -/

/-- What a marker keeps of the object it is for. -/
def objectHash (o : VersionedObject) : Digest32 :=
  match encodeLedgerCbor o.encode with | .ok b => sha256 b | .error _ => ByteArray.empty

/-- The outputs that are objects: all but the payments into accounts. -/
def keptOutputs (b : IntentBody) (outputs : List VersionedObject) : List VersionedObject :=
  ((outputs.zip b.proposedOutputs).filter (!·.2.isPayment)).map Prod.fst

def commit (c : BatchContext) (s : LedgerState) (b : IntentBody) (p : Prepared) (a : Authorized) (balance : Balance)
    (after : Rows.State) (accounts : Accounts) (grants : Grants) (effects : List (Topic × EffectIntent)) : LedgerState :=
  { s.mark b.once p.id with
    objects := keptOutputs b p.outputs ++ s.objects.filter fun o => o.ref.objectId ∉ b.consumedInputs.map (·.objectId)
    accounts := accounts
    laid := settleRows s.laid b p.id after
    consumed := b.consumedInputs.map (fun r => (r, ⟨p.id, c.factId, c.effectiveTimeMs, ((s.object? r.objectId).map objectHash).getD ByteArray.empty⟩)) ++ s.consumed
    definitions := b.definitions ++ s.definitions
    supply := balance.supply ++ s.supply.filter fun x => x.resourceId ∉ balance.supply.map (·.resourceId)
    units := balance.minted.map (·, p.id) ++ s.units
    grants := grants
    programs := a.published.foldl (fun t (r, q) => put t r q) s.programs
    imports := a.imports.map (fun x => ((x.topic, x.actor, x.id), ⟨p.id, c.effectiveTimeMs, x.carried.attestation.logId, x.carried.attestation.domainId⟩)) ++ s.imports
    intentions := effects.map (fun (topic, e) => (topic, ⟨c.effectId e.slot, e.topic, e.payload⟩)) ++
      s.intentions.filter fun i => (i.1, i.2.id) ∉ effects.map fun (topic, e) => (topic, c.effectId e.slot) }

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
  /-- The rows it took from with what is left in each, then those that its takes laid. -/
  after : Rows.State
  accounts : Accounts
  grants : Grants
  effects : List (Topic × EffectIntent)

inductive Outcome where
  | accepted (a : Accepted)
  | rejected (code : String) (stage fuel : Nat)

def checkedView (c : BatchContext) (s : LedgerState) (b : IntentBody) (p : Prepared) (statements : List (Digest32 × StatementCore))
    (a : Authorized) : CheckedTx :=
  ⟨b, p.id, c.effectiveTimeMs, a.loaded, statements, a.imports, c.sources, a.authority.acts, s.accounts, a.rows, c.caps, s.grants⟩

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
        | .ok (balance, after, accounts, grants) =>
          let k := knownTo s b a.published
          let required := requiredPredicates s.grants b a.loaded k
          match checkRedeemers required b.redeemersByTarget with
          | .error e => .rejected e 5 count
          | .ok () =>
            -- Nobody can use up what somebody else may want to carry out
            if ¬(b.once.at_ ∈ b.requiredSigners ∨ required.any (answersFor s.grants b a.loaded) = true) then .rejected "once:not_by_its_account" 5 count else
            match runPredicates (checkedView c s b p statements a) k p.uses (required.zip b.redeemersByTarget) with
            | (n, .error e) => .rejected e 5 (count + n)
            | (n, .ok effects) => match checkFindings c s statements with
              | .error e => .rejected e 5 (count + n)
              | .ok () => .accepted ⟨commit c s b p a balance after accounts grants effects, n, count + n, p, statements, a, balance, after, accounts, grants, effects⟩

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

/-- All rows of a ledger, each with its topic and its place there (Spec 14 §2). -/
def LedgerState.rows (s : LedgerState) : Result (List (Topic × ByteArray × Row)) := do
  let row (topic : Topic) (slot : Slot) (key : ByteArray) (v : CborVal) : Result (Topic × ByteArray × Row) := do
    return (topic, slot.key key, .bytes (← encodeLedgerCbor v))
  let account (r : HeldRef) (slot : Slot) (key : ByteArray) (v : CborVal) := row r.topic slot key v
  return List.flatten [
    s.accounts.map fun ((p, r), n) => (.account p, Slot.balances.key r, .record (balanceRow n)),
    ← s.consumed.mapM fun (r, m) => do
      account r .consumed (← encodeLedgerCbor (.array [.bytes r.objectId, .uint r.version]))
        (fields [("txId", .bytes m.txId), ("factId", .bytes m.factId), ("authorTimeMs", .uint m.authorTimeMs), ("object", .bytes m.object)]),
    ← s.definitions.mapM fun d => row (.asset d.resourceId) .definitions .empty d.encode,
    ← s.grants.mapM fun ((giver, id), g) => row (.account giver) .grants id g.encode,
    ← s.imports.mapM fun ((topic, actor, id), m) => row topic .imports (actor ++ id) (fields [("txId", .bytes m.txId), ("atMs", .uint m.atMs),
      ("sourceLogId", .bytes m.sourceLogId), ("sourceDomainId", .text m.sourceDomainId)]),
    ← s.intentions.mapM fun (topic, i) => row topic .intentions i.id (fields [("id", .bytes i.id), ("topic", .text i.topic), ("payload", i.payload)]),
    ← s.objects.mapM fun o => account o.held .objects o.ref.objectId o.encode,
    -- The period under the empty key, and each mark under its id
    ← s.marks.mapM fun ((p, odd), m) => do
      let done ← m.done.mapM fun (id, tx) => do return (id, ← encodeLedgerCbor (.bytes tx))
      return (.account p, (if odd then Slot.onceOdd else .onceEven).key .empty, .marks ((.empty, ← encodeLedgerCbor (.uint m.period)) :: done)),
    ← s.forever.mapM fun ((p, id), tx) => row (.account p) .onceEver id (.bytes tx),
    -- A program's bytes are its row as they are
    ← s.programs.mapM fun (r, p) => do return (.program r, Slot.programs.key .empty, .bytes (← p.encode)),
    ← s.laid.mapM fun (id, r) => row (.row id) .rows .empty (encodeRow r),
    ← s.supply.mapM fun x => row (.supply x.resourceId) .supply .empty x.encode,
    ← s.units.mapM fun ((r, u), id) => row (.supply r) .units u (fields [("mintTxId", .bytes id)])]

/-- The rows by topic, each topic once. -/
def LedgerState.tables (s : LedgerState) : Result Tables := do
  let rows ← s.rows
  return (rows.map (·.1)).eraseDups.map fun t => (t.name, (rows.filter (·.1 = t)).map (·.2))

/-- A ledger's state commitment, `domainStateRoot` everywhere: the root of its topics. -/
def LedgerState.root (commits : Commitment) (s : LedgerState) : Result Digest32 := do commits.rootOf (← s.tables)

end ChronologLedger
