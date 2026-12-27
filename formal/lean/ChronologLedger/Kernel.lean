import ChronologLedger.Asks
import ChronologLedger.Fees
import ChronologLedger.Freezing
import ChronologLedger.Size

/-!
# The transition kernel (Spec 03)

It decides one ledger transition against the ledger's tables, in six stages. It knows rows and things and nothing else:
escrow, votes and every other feature are programs of things, asked about what the stages
before have checked. The stages, their order and their refusal codes are those of the module every replica
runs (`crates/ledger`); `conformance/transition-parity.test.ts` runs both on the same inputs.

Every row lies in one topic (`LedgerState.tables`). A transition names its topics by its bytes alone (`topicsOf`).
-/

namespace ChronologLedger

/-- What a ledger knows. -/
structure LedgerState where
  logId : Digest32
  domainId : String
  accounts : Accounts := []
  /-- The rows that were laid, by id, with something left in each. -/
  laid : LaidRows := []
  definitions : List ResourceDescriptor := []
  supply : List SupplyRecord := []
  programs : List (Digest32 × ByteArray) := []
  /-- The state of its things. -/
  said : Said := []
  /-- What has happened and cannot happen again. -/
  marks : List ((Topic × Mark) × Marked) := []
  /-- The same for what could be tried only until some time: in two halves, that of the even periods and that of the odd
      ones. -/
  timed : List ((Topic × Bool) × TimedMarks) := []
  /-- Permanent law-governed program admission records by `admitted/<hash(laws, module)>`. -/
  admitted : AdmittedMap := []
  /-- Phase-1 anti-copying commitments by `(admittedId, checker)`. -/
  admitCommits : List ((Digest32 × PrincipalId) × Digest32) := []
  /-- Who is frozen in which asset. -/
  frozen : FrozenRows := []
  /-- Which seat of the log the key of an account has, and until when the ledger goes by that. -/
  seats : List (PrincipalId × (Nat × Nat)) := []
  /-- What each member used of their share. -/
  shares : List (Digest32 × Allowance.Row) := []
  /-- The numbers of the fees that somebody signed for entries of others. -/
  agreed : List (PrincipalId × Numbers) := []

/-- What this ledger can find out itself: whether a finding holds by its evidence, in its state. -/
structure Findings where
  evidence : List ByteArray
  holds : LedgerState → (finding evidence : ByteArray) → Result Bool
  /-- The things of this ledger whose state the evidence rests on. -/
  looks : List PrincipalId := []

/-- What the ledger's rules, the carrying fact and whoever runs them supply a transition. -/
structure BatchContext where
  effectiveTimeMs : Nat
  /-- Who signed the entry, by the word of whoever took it in. -/
  author : Option PrincipalId := none
  /-- Whether transitions may add programs. -/
  openPrograms : Bool := false
  maxFuel : Nat
  verify : VerifySignature
  answers : Answers
  /-- How the state of a ledger is committed to, this one's and those imports are of. -/
  commits : Commitment
  /-- What the fact carries, in the order the intent names it. -/
  statements : List SignedStatement := []
  /-- What Chronolog checked of other logs for this fact (`docs/SHOWN.md`). -/
  shown : List ShownPart := []
  /-- None where no finding can stand. -/
  findings : Option Findings := none
  /-- How many bytes the fact brings beside evidence and what it shows: the intent and the statements. -/
  bytes : Nat := 0
  /-- What the rules it runs under are known by. -/
  rules : Digest32 := ByteArray.empty
  /-- Optional enrolled proof-checker policy for law-governed program admission (Spec 17 §5–§6). -/
  admission : Option AdmissionPolicy := none
  /-- What the ledger takes for work, how the entry pays, and what the log says of its author (`Enter.lean`). -/
  fees : Option Fees := none
  pays : Option PaysFee := none
  right : Option Right := none
  /-- The ledger where others check this one's steps (Spec 07 §7), if any. -/
  home : Option Home := none

def BatchContext.evidence (c : BatchContext) : List ByteArray := (c.findings.map (·.evidence)).getD []
def BatchContext.looks (c : BatchContext) : List PrincipalId := (c.findings.map (·.looks)).getD []
/-- What it costs to check how the entry pays. -/
def BatchContext.payWork (c : BatchContext) : Nat := (c.pays.map (·.work)).getD 0
/-- All that the entry does with topics, with what it pays. -/
def BatchContext.uses (c : BatchContext) (b : IntentBody) (id : Digest32) : Uses :=
  (match c.fees, c.pays with
    | some f, some p => feeUses f p
    | _, _ => []).foldl Uses.use (topicsOf b id c.looks)
/-- What the transition counts (`Work.lean`). -/
def BatchContext.count (c : BatchContext) (b : IntentBody) : Nat := b.count c.bytes c.evidence + c.payWork

/-- How many bytes the fact shows: as many as each thing that is asked is given of it. -/
def BatchContext.shownSize (c : BatchContext) : Nat :=
  if c.shown = [] then 0 else match encodeLedgerCbor (.array (c.shown.map (·.encode))) with
    | .ok bytes => bytes.size
    -- What has no bytes is over any amount
    | .error _ => 2 ^ 64

/-! ## Stage 1: syntax -/

def maxSigners : Nat := 16
def maxStatements : Nat := 16
def maxDefinitions : Nat := 8
def maxPrograms : Nat := 4
def maxAdmissions : Nat := 4
def maxReasonBytes : Nat := 256
def maxPayloadBytes : Nat := 4096

def checkAdmissionShape (a : AdmissionAct) : Result Unit := match a with
  | .commit .. => .ok ()
  | .letIn _ _ _ cs =>
    require (cs ≠ [] ∧ cs.length ≤ maxSigners ∧ sortedIds (cs.map (·.checker))) "admit:malformed"
  | .convict _ _ rs _ =>
    require (rs ≠ [] ∧ rs.length ≤ maxSigners ∧ sortedIds rs) "admit:malformed"

def checkAdmissionShapes (acts : List AdmissionAct) : Result Unit := do
  require (acts.length ≤ maxAdmissions) "bounds:exceeded"
  require (acts.map (·.target)).Nodup "admit:malformed"
  each checkAdmissionShape acts

def withinBounds (c : BatchContext) (b : IntentBody) (uses : Uses) : Prop :=
  b.signers.length ≤ maxSigners ∧ b.statements.length ≤ maxStatements ∧
  b.definitions.length ≤ maxDefinitions ∧ b.programs.length ≤ maxPrograms ∧
  b.sources.length ≤ maxRows ∧ b.takes.length ≤ maxTakes ∧ b.wants.length ≤ maxWants ∧
  b.freezes.length ≤ maxFreezes ∧ b.holders.length ≤ maxRows ∧
  uses.length ≤ maxNamed ∧ c.count b ≤ c.maxFuel
instance (c : BatchContext) (b : IntentBody) (uses : Uses) : Decidable (withinBounds c b uses) := by unfold withinBounds; infer_instance

/-- Every list that is a set is strictly sorted or free of repetition. That a transition is never anyone's follows from
    `once`, whose account has to agree. -/
def wellFormed (tx : TransitionIntent) : Prop :=
  sortedIds tx.body.signers ∧ tx.body.signers.length = tx.signatures.length ∧ tx.body.statements.Nodup
instance (tx : TransitionIntent) : Decidable (wellFormed tx) := by unfold wellFormed; infer_instance

/-! What is carried out at most once (Spec 14 §3). -/

/-- How long it can be tried follows from its id, for whoever signs that again takes over the whole id. -/
def checkOnce (b : IntentBody) (nowMs : Nat) : Result Unit :=
  match b.once.until_ with
  | none => .ok ()
  | some n => do
    require (∃ t ∈ b.validUntilMs, t ≤ n * 60000) "once:window"
    require (n ≤ nowMs / 60000 + oncePeriod) "once:too_far"

/-- Whether something has happened, and by which transaction. Marks of another period are all over: none of what they are for
    can be tried any more. -/
def LedgerState.marked (s : LedgerState) (t : Topic) (m : Mark) : Option Marked := match m.half with
  | none => look s.marks (t, m)
  | some (odd, period) => (look s.timed (t, odd)).bind fun x => if x.period = period then look x.done m else none

/-- Leaves the mark. The marks of a period that is over go with the first one of the next in their place. -/
def LedgerState.mark (s : LedgerState) (x : Topic × Mark × Marked) : LedgerState :=
  let (t, m, by_) := x
  match m.half with
  | none => { s with marks := put s.marks (t, m) by_ }
  | some (odd, period) =>
    let before := match look s.timed (t, odd) with
      | some x => if x.period = period then x.done else []
      | none => []
    { s with timed := put s.timed (t, odd) ⟨period, put before m by_⟩ }

def Once.mark (o : Once) : Topic × Mark := (.account o.at_, .once o.id)
def LedgerState.done (s : LedgerState) (o : Once) : Prop := (s.marked o.mark.1 o.mark.2).isSome = true
instance (s : LedgerState) (o : Once) : Decidable (s.done o) := by unfold LedgerState.done; infer_instance

/-- Whoever has a say in a transition, from its bytes alone: those who sign it, and the things it asks. -/
def hasSay (b : IntentBody) (tx : Digest32) (who : PrincipalId) : Prop := who ∈ b.signers ∨ who ∈ b.asks.zipIdx.map fun x => x.1.id tx x.2
instance (b : IntentBody) (tx : Digest32) (who : PrincipalId) : Decidable (hasSay b tx who) := by unfold hasSay; infer_instance
/-- It takes from nobody's balance and leaves its mark with nobody who has no say in it. So no account waits for what can never go through. -/
def onlySayers (b : IntentBody) (tx : Digest32) : Prop :=
  hasSay b tx b.once.at_ ∧ ∀ who ∈ b.sources.filterMap (fun | .balance k => some k.1 | _ => none), hasSay b tx who
instance (b : IntentBody) (tx : Digest32) : Decidable (onlySayers b tx) := by unfold onlySayers; infer_instance

/-- What the size of a step rests on. -/
def LedgerState.sizes (s : LedgerState) : Sizes :=
  ⟨fun id => ((s.programs.lookup id).map (·.size)).getD 0, fun id => (s.laid.lookup id).map fun r => resourceOf r.what⟩
/-- Whether those who check this ledger can be shown the step, if there are any. -/
def canBeShown (c : BatchContext) (s : LedgerState) (b : IntentBody) (tx : Digest32) (uses : Uses) : Prop :=
  c.home = none ∨ stepSize s.sizes b tx (b.brings c.bytes) uses.length ≤ maxStepBytes
instance (c : BatchContext) (s : LedgerState) (b : IntentBody) (tx : Digest32) (uses : Uses) : Decidable (canBeShown c s b tx uses) := by unfold canBeShown; infer_instance

/-- What follows from the bytes alone. -/
structure Prepared where
  id : Digest32
  plan : Digest32
  /-- The programs it brings, by their names. -/
  brought : List (Digest32 × ByteArray)
  uses : Uses

/-- That these are the values whose encoding was signed: whoever reads them from it reads the same. -/
def readsBack (b : IntentBody) : Bool := match encodeLedgerCbor (encodeIntentBody b) with
  | .ok bytes => match decodeAs Read.intentBody bytes with
    | .ok b' => b' = b
    | .error _ => false
  | .error _ => false

def syntaxStage (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) : Result Prepared := do
  let b := tx.body
  require (readsBack b = true) Read.invalid
  -- What no state changes is refused for good
  require (c.home = none ∨ b.brings c.bytes ≤ maxStepBytes) "bounds:exceeded"
  let id ← recode Read.invalid (txId b)
  let plan ← recode Read.invalid (planId b)
  require (b.logId = s.logId ∧ b.domainId = s.domainId) "intent:wrong_domain"
  require (∀ only ∈ b.rules, only = c.rules) "intent:other_rules"
  require (∀ t ∈ b.validFromMs, t ≤ c.effectiveTimeMs) "bounds:not_yet"
  require (∀ t ∈ b.validUntilMs, c.effectiveTimeMs ≤ t) "bounds:over"
  checkOnce b c.effectiveTimeMs
  let uses := c.uses b id
  require (withinBounds c b uses) "bounds:exceeded"
  require (c.shownSize ≤ b.shows) "bounds:shown"
  require (wellFormed tx) "intent:malformed_inputs"
  checkRowShapes b
  checkFreezeShapes b
  checkAskShapes b
  checkAdmissionShapes b.admissions
  require (onlySayers b id) "intent:no_say"
  require (canBeShown c s b id uses) "bounds:not_checkable"
  -- What consumes nothing could otherwise be repeated: a payment, a mint, or something that approvals let anyone
  -- carry out. Whoever signs it, and whatever statements it relies on, it happens once
  require (¬s.done b.once) "once:done"
  .ok ⟨id, plan, b.programs.map fun p => (programName p, p), uses⟩

/-! ## Stage 2: signatures -/

def checkSignature (c : BatchContext) (message : Digest32) (p : PrincipalId × ByteArray) : Result Unit :=
  require (p.2.size = 3309 ∧ c.verify p.1 message p.2 = true) "auth:invalid_signature"

/-- A signer's place in the transaction. The signature on the entry covers its body, so its author has none here, and nobody else can do without. -/
def checkSigner (c : BatchContext) (message : Digest32) (p : PrincipalId × Option ByteArray) : Result Unit := do
  match p.2 with
  | some signature => do
    require (c.author ≠ some p.1) "auth:signed_twice"
    checkSignature c message (p.1, signature)
  | none => require (c.author = some p.1) "auth:not_signed"

def checkStatement (c : BatchContext) (b : IntentBody) (p : Digest32 × SignedStatement) : Result (Digest32 × StatementCore) := do
  let core := p.2.core
  let digest ← recode Read.invalid (statementDigest core)
  require (digest = p.1) "statement:mismatch"
  require (core.logId = b.logId ∧ core.domainId = b.domainId) "statement:wrong_domain"
  -- Someone signs every statement but a finding, which nobody does, and which there is none of where others check the steps
  require ((if core.typeId = findingType then core.signers = [] ∧ c.findings.isSome ∧ c.home = none else core.signers ≠ []) ∧ core.signers.length ≤ maxSigners ∧ sortedIds core.signers ∧
    core.signers.length = p.2.signatures.length ∧ core.payload.size ≤ maxPayloadBytes) "statement:malformed"
  each (checkSignature c p.1) (core.signers.zip p.2.signatures)
  .ok (p.1, core)

def authenticate (c : BatchContext) (tx : TransitionIntent) (id : Digest32) : Result (List (Digest32 × StatementCore)) := do
  let b := tx.body
  each (checkSigner c (sigPayload b.logId b.domainId id)) (b.signers.zip tx.signatures)
  require (c.statements.length = b.statements.length) "statement:mismatch"
  collect (checkStatement c b) (b.statements.zip c.statements)

/-! ## Stage 3: what the transition reads, and whose word it has -/

def checkProgram (c : BatchContext) (raw : ByteArray) : Result Unit := do
  require (c.openPrograms = true) "program:closed"
  require (isProgram raw = true) "program:invalid"

def checkDefinition (s : LedgerState) (b : IntentBody) (speaks : PrincipalId → Bool) (p : ResourceDescriptor × Nat) : Result Unit := do
  let d := p.1
  require (d.originLogId = b.logId ∧ d.originDomainId = b.domainId) "resource:invalid_descriptor"
  checkDescriptor d
  require (speaks d.issuerPrincipalId = true) "resource:issuer_unsigned"
  require ((∀ x ∈ s.definitions, x.resourceId ≠ d.resourceId) ∧ ∀ x ∈ b.definitions.take p.2, x.resourceId ≠ d.resourceId)
    "resource:already_defined"

/-- Somebody in whose name something is taken signed, or the issuer of what is made did. -/
def checkTake (l : Ledgered) (signers : List PrincipalId) (t : Go) : Result Unit := match t.mints with
  | some of_ => mayMint l (· ∈ signers) of_ t.by_
  | none => require (t.by_ ∈ signers) "row:not_signed"

inductive PlannedAdmission where
  | commit (target : Digest32) (checker commitment : Digest32)
  | letIn (target : Digest32) (record : AdmittedRecord)
  | convict (target : Digest32) (record : AdmittedRecord)

def checkCheckerClaim (s : LedgerState) (target laws module proof : Digest32) (statements : List (Digest32 × StatementCore)) (c : CheckerClaim) : Result Unit := do
  let some core := look statements c.statement | throw "admit:invalid_claim"
  require (core.typeId = admitClaimType ∧ core.signers = [c.checker]) "admit:invalid_claim"
  let payload ← recode "admit:invalid_claim" (decodeAs Read.admitClaimPayload core.payload)
  require (payload.passed = true ∧ payload.laws = laws ∧ payload.module = module ∧ payload.proof = proof ∧ payload.marks = c.marks) "admit:invalid_claim"
  let some committed := look s.admitCommits (target, c.checker) | throw "admit:uncommitted"
  require (committed = admitCommit laws module proof c.checker c.marks) "admit:invalid_claim"

def checkAdmissionAct (s : LedgerState) (p : AdmissionPolicy) (signers : List PrincipalId) (statements : List (Digest32 × StatementCore)) (nowMs : Nat) (a : AdmissionAct) :
    Result PlannedAdmission :=
  let target := a.target
  match a with
  | .commit _ _ checker commitment => do
    require (checker ∈ p.checkers) "admit:not_checker"
    require (checker ∈ signers) "admit:not_signed"
    require ((look s.admitted target).isNone = true) "admit:already_done"
    require ((look s.admitCommits (target, checker)).isNone = true) "admit:already_done"
    .ok (.commit target checker commitment)
  | .letIn laws module proof claims => do
    require (p.liars + 1 ≤ claims.length) "admit:too_few_claims"
    each (fun c => require (c.checker ∈ p.checkers) "admit:not_checker") claims
    require ((look s.admitted target).isNone = true) "admit:already_done"
    require (∀ c ∈ claims, ∀ d ∈ claims, c.marks = d.marks) "admit:other_marks"
    each (checkCheckerClaim s target laws module proof statements) claims
    .ok (.letIn target ⟨laws, module, proof, claims.map (·.checker), claims.map (·.marks), nowMs, none⟩)
  | .convict laws module refuters statement => do
    require (p.liars + 1 ≤ refuters.length) "admit:too_few_claims"
    each (fun r => require (r ∈ p.checkers) "admit:not_checker") refuters
    let some core := look statements statement | throw "admit:invalid_claim"
    require (core.typeId = admitRefuteType ∧ core.signers = refuters) "admit:invalid_claim"
    let payload ← recode "admit:invalid_claim" (decodeAs Read.admitRefutePayload core.payload)
    require (payload.laws = laws ∧ payload.module = module ∧ payload.reason.toUTF8.size ≤ maxReasonBytes) "admit:invalid_claim"
    let some current := look s.admitted target | throw "admit:not_admitted"
    require current.convicted.isNone "admit:already_done"
    require (current.proof = payload.proof) "admit:invalid_claim"
    .ok (.convict target { current with convicted := some ⟨nowMs, current.claims, refuters, payload.reason⟩ })

def checkAdmissions (s : LedgerState) (policy : Option AdmissionPolicy) (acts : List AdmissionAct) (signers : List PrincipalId) (statements : List (Digest32 × StatementCore)) (nowMs : Nat) :
    Result (List PlannedAdmission) :=
  if acts.isEmpty then .ok []
  else match policy with
    | none => .error "admit:disabled"
    | some p => collect (checkAdmissionAct s p signers statements nowMs) acts

structure Loaded where
  things : List Thing
  /-- What the signers take with everybody they name, and the rows they take from, as they were. -/
  takes : List Go
  rows : Rows.State
  admitted : List PlannedAdmission

def LedgerState.ledgered (s : LedgerState) (b : IntentBody) : Ledgered :=
  ⟨b.definitions, s.definitions, s.supply, fun r u => (s.marked (.supply r) (.unit u)).isSome⟩

def readStage (c : BatchContext) (s : LedgerState) (b : IntentBody) (p : Prepared) (statements : List (Digest32 × StatementCore)) : Result Loaded := do
  let things ← collect (readThing s.said s.admitted p.id) b.asks.zipIdx
  let admitted ← checkAdmissions s c.admission b.admissions b.signers statements c.effectiveTimeMs
  let speaks (who : PrincipalId) : Bool := who ∈ b.signers ∨ who ∈ things.map (·.id)
  each (checkProgram c) b.programs
  each (checkDefinition s b speaks) b.definitions.zipIdx
  let takes := b.gos p.id
  let l := s.ledgered b
  let rows ← loadRows l b.sources s.accounts s.laid takes
  each (checkTake l b.signers) takes
  .ok ⟨things, takes, rows, admitted⟩

/-! ## Stage 4: what the things answer -/

/-- A program by its name: what the transition brings, then what the ledger has. -/
def hasProgram (s : LedgerState) (p : Prepared) (id : Digest32) : Bool := (p.brought.lookup id).isSome || (s.programs.lookup id).isSome

def told (c : BatchContext) (b : IntentBody) (p : Prepared) (statements : List (Digest32 × StatementCore)) (a : Loaded) : Told :=
  ⟨p.id, p.plan, c.effectiveTimeMs, b, a.things, a.rows, a.takes, c.shown, statements⟩
def askStage (c : BatchContext) (s : LedgerState) (b : IntentBody) (p : Prepared) (statements : List (Digest32 × StatementCore)) (a : Loaded) :
    Result (List Heard) := do
  require (∀ t ∈ a.things, hasProgram s p t.ask.program = true) "ask:unknown_program"
  let answers ← collect (putQuestion c.answers (told c b p statements a)) a.things
  let heard ← collect (hearThing ⟨s.ledgered b, p.uses, b.sources, a.rows, p.brought.map Prod.fst, s.admitted⟩) (a.things.zip answers).zipIdx
  -- Nobody can use up what somebody else may want to carry out
  require (b.once.at_ ∈ b.signers ∨ ∃ h ∈ heard, h.thing.id = b.once.at_ ∧ h.said.once = true) "once:not_by_its_account"
  .ok heard

/-! ## Stage 5: the deal

What the signers said and what the things answered is one deal. -/

/-- The rows it takes from with what is left in each, then those that its takes leave; and the supplies that are new. -/
structure Settled where
  atMs : Nat
  takes : List Go
  after : Rows.State
  supply : List SupplyRecord
  frozen : List (AccountKey × Option Frozen)

/-- Whose word a freeze needs: that of somebody who signs, or of a thing that decides about all that is carried out here. -/
def decides (b : IntentBody) (heard : List Heard) (who : PrincipalId) : Bool := who ∈ b.signers ∨ ∃ h ∈ heard, h.thing.id = who ∧ h.said.once = true

/-- The findings among the statements, by their payloads. -/
def findingsOf (statements : List (Digest32 × StatementCore)) : List ByteArray :=
  (statements.filter (·.2.typeId = findingType)).map (·.2.payload)

/-- The last check, after every program: what the transition says this ledger found itself. -/
def checkFindings (c : BatchContext) (s : LedgerState) (statements : List (Digest32 × StatementCore)) : Result Unit := do
  let f := c.findings.getD ⟨[], fun _ _ _ => .ok false, []⟩
  require ((findingsOf statements).length = f.evidence.length) "finding:mismatch"
  each (fun p => f.holds s p.1 p.2 >>= fun holds => require (holds = true) "finding:not_found") ((findingsOf statements).zip f.evidence)

def settleStage (c : BatchContext) (s : LedgerState) (b : IntentBody) (statements : List (Digest32 × StatementCore)) (a : Loaded) (heard : List Heard) :
    Result Settled := do
  let takes := a.takes ++ heard.flatMap (·.takes)
  let after ← deal c.effectiveTimeMs a.rows (b.wants ++ heard.flatMap (·.wants)) takes
  checkFrozen s.frozen b a.rows takes (c.effectiveTimeMs / 86400000)
  let frozen ← collect (settleFreeze s.frozen (s.ledgered b).definitions (decides b heard) c.effectiveTimeMs) b.freezes
  let supply ← settleSupplies (s.ledgered b) takes
  checkFindings c s statements
  .ok ⟨c.effectiveTimeMs, takes, after, supply, frozen⟩

/-! ## Stage 6: commit -/

/-- The marks a transition leaves. -/
def marksOf (b : IntentBody) (id : Digest32) (x : Settled) : List (Topic × Mark × Marked) :=
  (madeUnits x.takes).map (fun (r, u) => (.supply r, .unit u, ⟨id⟩)) ++
  [(b.once.mark.1, b.once.mark.2, ⟨id⟩)]

def applyAdmitted (m : AdmittedMap) : PlannedAdmission → AdmittedMap
  | .commit .. => m
  | .letIn target rec | .convict target rec => put m target rec

def applyAdmitCommits (m : List ((Digest32 × PrincipalId) × Digest32)) : PlannedAdmission → List ((Digest32 × PrincipalId) × Digest32)
  | .commit target checker commitment => put m (target, checker) commitment
  | .letIn .. | .convict .. => m

def commit (s : LedgerState) (b : IntentBody) (p : Prepared) (a : Loaded) (heard : List Heard) (x : Settled) : LedgerState :=
  { (marksOf b p.id x).foldl LedgerState.mark s with
    accounts := settleAccounts s.accounts b.sources a.rows x.takes
    laid := settleRows x.atMs s.laid b.sources x.takes p.id x.after
    definitions := b.definitions ++ s.definitions
    supply := x.supply ++ s.supply.filter fun r => r.resourceId ∉ x.supply.map (·.resourceId)
    programs := p.brought.foldl (fun t (r, q) => put t r q) s.programs
    said := heard.foldl (fun said h => h.write said) s.said
    frozen := x.frozen.foldl writeFrozen s.frozen
    admitted := a.admitted.foldl applyAdmitted s.admitted
    admitCommits := a.admitted.foldl applyAdmitCommits s.admitCommits }

/-! ## The transition -/

/-- Everything an accepted transition did. -/
structure Accepted where
  next : LedgerState
  fuel : Nat
  prepared : Prepared
  statements : List (Digest32 × StatementCore)
  loaded : Loaded
  heard : List Heard
  settled : Settled

inductive Outcome where
  | accepted (a : Accepted)
  | rejected (code : String) (stage fuel : Nat)

/-- The pure six-stage transition. A refused one writes nothing, and counts all the same. -/
def transition (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) : Outcome :=
  let b := tx.body
  let count := c.count b
  match syntaxStage c s tx with
  | .error e => .rejected e 1 count
  | .ok p => match authenticate c tx p.id with
    | .error e => .rejected e 2 count
    | .ok statements => match readStage c s b p statements with
      | .error e => .rejected e 3 count
      | .ok a => match askStage c s b p statements a with
        | .error e => .rejected e 4 count
        | .ok heard => match settleStage c s b statements a heard with
          | .error e => .rejected e 5 count
          | .ok x => .accepted ⟨commit s b p a heard x, count, p, statements, a, heard, x⟩

/-- Stage 0, and all that follows: `intent` as it came, and whether what came with it could be read. What costs
    too much by its bytes alone is not read, and what cannot be read counts no more than that. -/
def receive (c : BatchContext) (s : LedgerState) (intent : ByteArray) (whole : Bool) : Outcome :=
  let bytes := bytesCost c.bytes c.evidence
  if c.maxFuel < bytes then .rejected "bounds:exceeded" 0 bytes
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

/-! ## Refused for good -/

/-- What a later state or a later time may still make good, of all that is refused before the programs are asked. -/
def changes : List String :=
  ["admit:not_admitted", "admit:uncommitted", "ask:absent", "ask:other_laws", "ask:other_program", "bounds:not_checkable", "bounds:not_yet", "fee:above_most", "fee:not_a_member", "fee:not_covered", "fee:other_number", "once:too_far", "program:not_admitted", "program:not_convicted", "row:absent", "supply:unknown_resource", "supply:wrong_asset"]
/-- Whether a refusal is for good (`refused_for_good`). -/
def lasts (code : String) (stage : Nat) : Bool := stage ≤ 3 ∧ code ∉ changes

/-! ## The state commitment -/

/-- All rows of a ledger, each with its topic and its place there (Spec 14 §2). -/
def LedgerState.rows (s : LedgerState) : Result (List (Topic × ByteArray × Row)) := do
  let row (topic : Topic) (slot : Slot) (key : ByteArray) (v : CborVal) : Result (Topic × ByteArray × Row) := do
    return (topic, slot.key key, .bytes (← encodeLedgerCbor v))
  return List.flatten [
    s.accounts.map fun ((p, r), n) => (.account p, Slot.balances.key r, .bytes (balanceRow n)),
    ← s.definitions.mapM fun d => row (.asset d.resourceId) .definitions .empty d.encode,
    ← s.marks.mapM fun ((t, m), by_) => row t .marks m.key by_.encode,
    -- The period under the empty key, and each mark under its own
    ← s.timed.mapM fun ((t, odd), x) => do
      let done ← x.done.mapM fun (m, by_) => do return (m.key, ← encodeLedgerCbor by_.encode)
      return (t, (if odd then Slot.marksOdd else .marksEven).key .empty, .marks ((.empty, ← encodeLedgerCbor (.uint x.period)) :: done)),
    -- A program's bytes are its row as they are, and so is what a thing has written
    s.programs.map fun (r, p) => (.program r, Slot.programs.key .empty, .bytes p),
    s.said.map fun ((id, key), v) => (.account id, Slot.state.key key, .bytes v),
    ← s.laid.mapM fun (id, r) => row (.row id) .rows .empty (encodeRow r),
    ← s.supply.mapM fun x => row (.supply x.resourceId) .supply .empty x.encode,
    ← s.admitted.mapM fun (id, r) => row (.admitted id) .admitted .empty r.encode,
    ← s.admitCommits.mapM fun ((id, checker), cm) => row (.admitted id) .admitted (admitCommitKey checker) (.bytes cm),
    ← s.frozen.mapM fun (k, f) => row (frozenTopic k) .frozen .empty (f.encode k),
    s.seats.map fun (who, seat, until_) => (.account who, Slot.seat.key .empty, .bytes (lowestFirst 4 seat ++ lowestFirst 8 until_)),
    s.agreed.map fun (who, x) => (.account who, Slot.agreed.key .empty, .bytes (lowestFirst 8 x.next ++ lowestFirst 8 x.marks)),
    s.shares.map fun (id, r) => (.member id, Slot.work.key .empty, .bytes ⟨(Allowance.encodeRow r).toArray⟩)]

/-- The rows by topic, each topic once. -/
def LedgerState.tables (s : LedgerState) : Result Tables := do
  let rows ← s.rows
  return (rows.map (·.1)).eraseDups.map fun t => (t.name, (rows.filter (·.1 = t)).map (·.2))

/-- A ledger's state commitment: the root of its topics. -/
def LedgerState.root (commits : Commitment) (s : LedgerState) : Result Digest32 := do commits.rootOf (← s.tables)

end ChronologLedger
