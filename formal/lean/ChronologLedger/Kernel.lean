import ChronologLedger.Asks
import ChronologLedger.Freezing
import ChronologLedger.StepSize

/-!
# The transition kernel (Spec 03, Spec 11 §2)

Three-layer architecture:
- Layer 1 (`rules`): checks `Own` (`rules` pinning, freezing shapes, checkable step evidence bound),
  checks `frozen/<id>` against `leftHolders`, and writes `frozen/<id>` rows.
- Layer 2 (`book`): checks `Deal`, signatures (those of all signers, whoever wrote the entry among them), `once`, statements,
  definitions, rows, hears contracts' `Word` answers, strikes the deal, settles supplies/balances/rows/marks.
- Layer 3 (`contracts`): each contract owns `book/state/<id>` and answers `Word { gives, keeps, wants, agrees, relies }`.

`transition` composes layer 1 + layer 2; `strike` (`Book.lean`) is layer 2 alone.
-/

namespace ChronologLedger

/-- Which program stands at a topic that has one of its own, what it is told each time, and how long before another one stands there that is announced. -/
structure ProgramRow where
  program : Digest32
  config : ByteArray
  noticeMs : Nat

/-- What a ledger knows across its layers. -/
structure LedgerState where
  logId : Digest32
  domainId : String
  accounts : Accounts := []
  definitions : List ResourceDescriptor := []
  supply : List SupplyRecord := []
  /-- Contract state rows under `book/state/<id>` (read by others through `ask.reads`). -/
  states : States := []
  /-- Which program stands at a topic below another program: the book, which is none of the accounts, or an account's state. Chronolog's runner writes it. -/
  programs : List (Option PrincipalId × ProgramRow) := []
  /-- What has happened and cannot happen again. -/
  marks : List ((Topic × Mark) × Marked) := []
  /-- The same for what could be tried only until some time: in two halves, that of the even periods and that of the odd ones. -/
  timed : List ((Topic × Bool) × TimedMarks) := []
  /-- Who is frozen in which asset (the rules' table `frozen/<id>`). -/
  frozen : FrozenRows := []

/-- What the ledger's rules, the carrying fact and whoever runs them supply a transition. -/
structure BatchContext where
  effectiveTimeMs : Nat
  maxFuel : Nat
  /-- What the book's own config lets one deal take. -/
  bookMaxFuel : Nat := maxFuel
  verify : VerifySignature
  answers : Answers
  /-- How the state of a ledger is committed to. -/
  commits : Commitment
  /-- What the fact carries, in the order the deal names it. -/
  statements : List SignedStatement := []
  /-- What Chronolog checked of other logs for this fact (`docs/SHOWN.md`). -/
  shown : List ShownPart := []
  /-- Who wrote the entry, by the word of the log, whose id for it covers all of it. -/
  author : Option PrincipalId := none
  /-- How large the book's part of the entry is, and the whole of it. -/
  bookBytes : Nat := 0
  entryBytes : Nat := 0
  /-- Of each contract that is asked, whom it wants to see among the signers. -/
  needs : List (List PrincipalId) := []
  /-- What the rules it runs under are known by (`rules_hash`). -/
  rules : Digest32 := ByteArray.empty
  /-- The ledger where others check this one's steps (Spec 07 §3 and §7), if any. -/
  home : Option Home := none
  /-- From when on the money book stands that the rules name, if it isn't the one that the ledger began with. -/
  bookFrom : Option Nat := none

/-- Whose signature on the entry counts for the deal. Those who check a ledger from elsewhere don't see its entries, so there everybody signs the deal itself. -/
def BatchContext.writer (c : BatchContext) : Option PrincipalId := if c.home.isSome then none else c.author

/-- All that the entry does with topics across layers. -/
def BatchContext.uses (_c : BatchContext) (d : Deal) (o : Own) : Uses := topicsOf d o
def BatchContext.brought (c : BatchContext) : Brings := ⟨c.bookBytes, c.statements.map (·.core.signers), c.needs⟩
/-- What the book may take for a deal, with all that it asks. -/
def BatchContext.bookCount (c : BatchContext) (d : Deal) : Nat := d.totalBookFuel c.brought
/-- What an entry counts: what the rules take themselves, and what it lets the book take. -/
def BatchContext.count (c : BatchContext) (e : Entry) : Nat := rulesFuel c.entryBytes e.deal.shows e.own.lookedUp + e.bookMay
/-- What is counted for an entry, whatever becomes of it: where that is more than there may be, only its bytes, as for one that can't be read. -/
def BatchContext.counted (c : BatchContext) (e : Entry) : Nat := if c.count e ≤ c.maxFuel then c.count e else bytesCost c.entryBytes
/-- How many topics below `book` an entry touches, that of the book itself among them. -/
def Entry.bookTopics (e : Entry) : Nat := ((topicsOf e.deal e.own).filter fun x => match x.1 with | .frozen _ | .book => false | _ => true).length + 1

/-- How many bytes the fact shows: as many as each thing that is asked is given of it. -/
def BatchContext.shownSize (c : BatchContext) : Nat :=
  if c.shown = [] then 0 else match encodeLedgerCbor (.array (c.shown.map (·.encode))) with
    | .ok bytes => bytes.size
    | .error _ => 2 ^ 64

/-! ## Stage 1: syntax -/

def maxSigners : Nat := 16
def maxStatements : Nat := 16
def maxDefinitions : Nat := 8
def maxPayloadBytes : Nat := 4096

/-- Whether none of a deal's lists is longer than it may be. -/
def Deal.fits (d : Deal) : Prop :=
  d.signers.length ≤ maxSigners ∧ d.statements.length ≤ maxStatements ∧
  d.definitions.length ≤ maxDefinitions ∧
  d.sources.length ≤ maxFrom ∧ d.gives.length ≤ maxGives ∧ d.wants.length ≤ maxWants ∧
  d.asks.length ≤ maxAsks
instance (d : Deal) : Decidable d.fits := by unfold Deal.fits; infer_instance

/-- Whether the rules' part fits within its list limits. -/
def Own.fits (o : Own) : Prop :=
  o.freezes.length ≤ maxFreezes
instance (o : Own) : Decidable o.fits := by unfold Own.fits; infer_instance

def withinBounds (c : BatchContext) (e : Entry) : Prop :=
  e.deal.fits ∧ c.needs.length = e.deal.asks.length ∧ e.bookTopics ≤ maxNamed + 1 ∧ c.bookCount e.deal ≤ c.bookMaxFuel ∧
    (e.deal.lookedAt c.brought).length ≤ maxLookedAt ∧ e.deal.canBeTold c.bookBytes
instance (c : BatchContext) (e : Entry) : Decidable (withinBounds c e) := by unfold withinBounds; infer_instance

/-- Every list that is a set is strictly sorted or free of repetition, and every signer has a place for their signature. -/
def wellFormed (d : Deal) (sigs : List (Option ByteArray)) : Prop :=
  sortedIds d.signers ∧ d.signers.length = sigs.length ∧ d.statements.Nodup
instance (d : Deal) (sigs : List (Option ByteArray)) : Decidable (wellFormed d sigs) := by unfold wellFormed; infer_instance

/-! What is carried out at most once (Spec 14 §3). -/

/-- How long it can be tried follows from its id, for whoever signs that again takes over the whole id. -/
def checkOnce (d : Deal) (nowMs : Nat) : Result Unit :=
  match d.once.until_ with
  | none => .ok ()
  | some n => do
    require (∃ t ∈ d.validUntilMs, t ≤ n * 60000) "once:window"
    require (n ≤ nowMs / 60000 + oncePeriod) "once:too_far"

/-- Whether something has happened, and by which transaction. Marks of another period are all over. -/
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

/-- Whoever has a say in a deal, from its bytes alone: those who sign it, and the accounts it asks. -/
def hasSay (d : Deal) (who : PrincipalId) : Prop := who ∈ d.signers ∨ who ∈ d.asks.map (·.at_)
instance (d : Deal) (who : PrincipalId) : Decidable (hasSay d who) := by unfold hasSay; infer_instance
/-- It gives from nobody's account and leaves its mark with nobody who has no say in it. -/
def onlySayers (d : Deal) : Prop :=
  hasSay d d.once.at_ ∧ ∀ who ∈ d.sources.filterMap (fun | .account k => some k.1 | _ => none), hasSay d who
instance (d : Deal) : Decidable (onlySayers d) := by unfold onlySayers; infer_instance

/-- Whether a step of a ledger that others check can be shown to them, whatever stands in the state (Spec 07 §7.2). -/
def canBeShown (c : BatchContext) (e : Entry) : Prop :=
  c.home = none ∨ (stepEvidenceBound e.bookTopics (c.bookCount e.deal) ≤ maxStepBytes ∧ c.bookBytes ≤ maxStepBytes)
instance (c : BatchContext) (e : Entry) : Decidable (canBeShown c e) := by unfold canBeShown; infer_instance

/-- What follows from the bytes alone. -/
structure Prepared where
  id : Digest32
  plan : Digest32
  ownDigest : Digest32
  brings : List (Option ByteArray)
  uses : Uses

/-- That these are the values whose encoding was signed: whoever reads them from it reads the same. -/
def readsBack (d : Deal) : Bool := match encodeLedgerCbor (encodeDeal d) with
  | .ok bytes => match decodeAs Read.deal bytes with
    | .ok d' => d' = d
    | .error _ => false
  | .error _ => false

def readsBackOwn (o : Own) : Bool := match encodeLedgerCbor o.encode with
  | .ok bytes => match decodeAs Read.own bytes with
    | .ok o' => o' = o
    | .error _ => false
  | .error _ => false

/-- What a ledger whose steps others check may be shown: contract state rows of its home under `book/state/<id>`, and nothing of any other ledger. -/
def forHome (c : BatchContext) : Result Unit := match c.home with
  | none => .ok ()
  | some h => require (homeCanLook h c.shown) "import:not_checkable"

/-- What the rules check before the book does, and what the book checks before it looks at a signature, each in its order. -/
def syntaxStage (c : BatchContext) (s : LedgerState) (e : Entry) : Result Prepared := do
  let d := e.deal
  let o := e.own
  require (readsBack d = true ∧ readsBackOwn o = true) Read.invalid
  let ownDigest ← recode Read.invalid (ownHash o)
  let id ← recode Read.invalid (txId d ownDigest)
  let plan ← recode Read.invalid (planId d ownDigest)
  require (∀ only ∈ o.rules, only = c.rules) "intent:other_rules"
  require (c.count e ≤ c.maxFuel) "bounds:exceeded"
  forHome c
  require (o.book = true → c.bookFrom.isSome = true) "book:stays"
  require o.fits "bounds:exceeded"
  checkFreezeShapes o
  require (withinBounds c e ∧ canBeShown c e) "bounds:exceeded"
  require (d.logId = s.logId ∧ d.domainId = s.domainId) "intent:wrong_domain"
  require (∀ t ∈ d.validFromMs, t ≤ c.effectiveTimeMs) "bounds:not_yet"
  require (∀ t ∈ d.validUntilMs, c.effectiveTimeMs ≤ t) "bounds:over"
  checkOnce d c.effectiveTimeMs
  require (c.shownSize ≤ d.shows) "bounds:shown"
  require (wellFormed d e.signatures) "intent:malformed_inputs"
  checkDealShapes d
  checkAskShapes d
  require (onlySayers d) "intent:no_say"
  let brings ← resolveBrings d.asks e.brings
  require (¬s.done d.once) "once:done"
  .ok ⟨id, plan, ownDigest, brings, c.uses d o⟩

/-! ## Stage 2: signatures -/

def checkSignature (c : BatchContext) (message : Digest32) (p : PrincipalId × ByteArray) : Result Unit :=
  require (p.2.size = 3309 ∧ c.verify p.1 message p.2 = true) "auth:invalid_signature"

/-- `who` agreed to what `message` names: they signed that, or wrote the entry that it stands in, and signed all of that. -/
def agreedBy (c : BatchContext) (sigs : List (Option ByteArray)) (message : Digest32) (who : PrincipalId) : Prop :=
  c.writer = some who ∨ ∃ sig ∈ sigs.filterMap id, c.verify who message sig = true
instance (c : BatchContext) (sigs : List (Option ByteArray)) (message : Digest32) (who : PrincipalId) : Decidable (agreedBy c sigs message who) := by
  unfold agreedBy; infer_instance

/-- Each signer signed the deal, but for whoever wrote the entry: they signed all of it, and their place is empty. -/
def checkPlace (c : BatchContext) (message : Digest32) (p : PrincipalId × Option ByteArray) : Result Unit := match p.2 with
  | some sig => do
    require (c.writer ≠ some p.1) "auth:signed_twice"
    checkSignature c message (p.1, sig)
  | none => require (c.writer = some p.1) "auth:not_signed"

def checkStatement (c : BatchContext) (d : Deal) (p : Digest32 × SignedStatement) : Result (Digest32 × StatementCore) := do
  let core := p.2.core
  let digest ← recode Read.invalid (statementDigest core)
  require (digest = p.1) "statement:mismatch"
  require (core.logId = d.logId ∧ core.domainId = d.domainId) "statement:wrong_domain"
  -- Every statement must be signed by at least one signer (no unsigned findings in the kernel)
  require (core.signers ≠ [] ∧ core.signers.length ≤ maxSigners ∧ sortedIds core.signers ∧
    core.signers.length = p.2.signatures.length ∧ core.payload.size ≤ maxPayloadBytes) "statement:malformed"
  each (checkSignature c p.1) (core.signers.zip p.2.signatures)
  .ok (p.1, core)

/-- Everybody agreed to the deal, and to each statement whoever it names (Spec 03 §2.1). -/
def authenticate (c : BatchContext) (d : Deal) (sigs : List (Option ByteArray)) (id : Digest32) : Result (List (Digest32 × StatementCore)) := do
  each (checkPlace c (sigPayload d.logId d.domainId id)) (d.signers.zip sigs)
  require (c.statements.length = d.statements.length) "statement:mismatch"
  collect (checkStatement c d) (d.statements.zip c.statements)

/-! ## Stage 3: what the transition reads, and whose word it has -/

def checkDefinition (s : LedgerState) (d : Deal) (speaks : PrincipalId → Bool) (p : ResourceDescriptor × Nat) : Result Unit := do
  let def_ := p.1
  require (def_.originLogId = d.logId ∧ def_.originDomainId = d.domainId) "resource:invalid_descriptor"
  checkDescriptor def_
  require (speaks def_.issuerPrincipalId = true) "resource:issuer_unsigned"
  require ((∀ x ∈ s.definitions, x.resourceId ≠ def_.resourceId) ∧ ∀ x ∈ d.definitions.take p.2, x.resourceId ≠ def_.resourceId)
    "resource:already_defined"

/-- Each give of the signers' is out of an account that signs, or made by an issuer that does. -/
def checkGiver (l : Ledgered) (signers : List PrincipalId) (sources : List Source) (g : Give) : Result Unit := match sources[g.from_]? with
  | none => .error "deal:malformed"
  | some (.account k) => require (k.1 ∈ signers) "word:not_signed"
  | some (.supply y) => mayMint l (· ∈ signers) y (assetPrincipal y.resourceId)

/-- What a contract said must be left with it is there once all is through: what was left in its account and what came in. -/
def keptThere (sources : List Source) (lots after : Strike.State) (gives : List Give) (x : PrincipalId × Keep) : Prop :=
  ∀ i ∈ sources.idxOf? (.account (x.1, x.2.of_)), ∀ q ∈ after[i]?, x.2.amount.val ≤ q.n + paidIn lots gives (x.1, x.2.of_)
instance (sources lots after gives x) : Decidable (keptThere sources lots after gives x) := by unfold keptThere; infer_instance
/-- What the contracts said must be left with them. -/
def keptBy (heard : List Heard) : List (PrincipalId × Keep) := heard.flatMap fun h => h.said.keeps.map fun k => (h.contract.id, k)
def checkKeeps (sources : List Source) (keeps : List (PrincipalId × Keep)) (lots after : Strike.State) (gives : List Give) : Result Unit :=
  each (fun x => require (keptThere sources lots after gives x) "deal:not_kept") keeps

structure Loaded where
  contracts : List Contract
  /-- What lies where the deal gives from, as it was. -/
  lots : Strike.State

def LedgerState.ledgered (s : LedgerState) (d : Deal) : Ledgered :=
  ⟨d.definitions, s.definitions, s.supply, fun r u => (s.marked (.supply r) (.unit u)).isSome⟩

def readStage (s : LedgerState) (d : Deal) (p : Prepared) : Result Loaded := do
  let contracts ← collect (readContract s.states) (d.asks.zip p.brings)
  let speaks (who : PrincipalId) : Bool := who ∈ d.signers ∨ who ∈ contracts.map (·.id)
  each (checkDefinition s d speaks) d.definitions.zipIdx
  let l := s.ledgered d
  let lots ← loadSources l d.sources s.accounts d.gives
  each (checkGiver l d.signers d.sources) d.gives
  .ok ⟨contracts, lots⟩

/-! ## Stage 4: what the contracts answer -/

def told (c : BatchContext) (d : Deal) (p : Prepared) (statements : List (Digest32 × StatementCore)) (a : Loaded) : Told :=
  ⟨p.id, p.plan, c.effectiveTimeMs, d, a.contracts, statements⟩

/-- Whose word a freeze or a new asset needs: that of somebody who signs, or of a thing that decides about all that is carried out here. -/
def decides (d : Deal) (heard : List Heard) (who : PrincipalId) : Bool :=
  who ∈ d.signers ∨ ∃ h ∈ heard, h.contract.id = who ∧ h.said.agrees = .deal

/-- The answers, in the order in which the deal asks. Chronolog's runner asks in the order of the topics' names, so where several say no, the no of the first of those is heard. -/
def putAll (put : Contract → Result Word) (asked : List Contract) : Result (List Word) := do
  let _ ← collect put (asked.mergeSort fun x y => decide (lowerHex x.id ≤ lowerHex y.id))
  collect put asked

theorem collect_of_each {α β : Type} {f : α → Result β} : ∀ {xs : List α}, (∀ x ∈ xs, ∃ y, f x = .ok y) → ∃ ys, collect f xs = .ok ys
  | [], _ => ⟨[], rfl⟩
  | x :: xs, each => by
    obtain ⟨y, one⟩ := each x (List.mem_cons_self ..)
    obtain ⟨ys, rest⟩ := collect_of_each fun z hz => each z (List.mem_cons_of_mem _ hz)
    exact ⟨y :: ys, by simp only [collect, one, rest]; rfl⟩

/-- The order says which no is heard and nothing else: all of them answer in this order where they do in that one. -/
theorem putAll_ok {put : Contract → Result Word} {asked : List Contract} {answers : List Word} :
    putAll put asked = .ok answers ↔ collect put asked = .ok answers := by
  simp only [putAll, bind_ok]
  refine ⟨fun ⟨_, _, h⟩ => h, fun h => ?_⟩
  have each : ∀ x ∈ asked, ∃ y, put x = .ok y := by
    intro x hx
    obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨y, _, ok⟩ := collect_get h found
    exact ⟨y, ok⟩
  obtain ⟨sorted, ok⟩ := collect_of_each (xs := asked.mergeSort fun x y => decide (lowerHex x.id ≤ lowerHex y.id))
    fun x hx => each x (List.mem_mergeSort.mp hx)
  exact ⟨sorted, ok, h⟩

def askStage (c : BatchContext) (s : LedgerState) (d : Deal) (p : Prepared) (statements : List (Digest32 × StatementCore)) (a : Loaded) :
    Result (List Heard) := do
  let answers ← putAll (putQuestion c.answers (told c d p statements a)) a.contracts
  let agreed := (a.contracts.zip answers).map fun x => (x.1.id, x.2.agrees)
  let heard ← collect (hearContract ⟨s.ledgered d, p.uses, d.sources, a.lots, agreed⟩) (a.contracts.zip answers).zipIdx
  -- Nobody can use up what somebody else may want to carry out
  require (d.once.at_ ∈ d.signers ∨ ∃ h ∈ heard, h.contract.id = d.once.at_ ∧ h.said.agrees = .deal) "once:not_by_its_account"
  -- To be asked is not to agree: a contract is the issuer of a new asset only where it decides
  each (fun x => require (decides d heard x.issuerPrincipalId = true) "resource:issuer_unsigned") d.definitions
  .ok heard

/-! ## Stage 5: the deal & rules settle -/

/-- All that is given, what is left where it was given from and what arrived; supplies; and freezes. -/
structure Settled where
  atMs : Nat
  gives : List Give
  after : Strike.State
  supply : List SupplyRecord
  frozen : List (AccountKey × Option Frozen)

def settleStage (c : BatchContext) (s : LedgerState) (e : Entry) (a : Loaded) (heard : List Heard) :
    Result Settled := do
  let d := e.deal
  let gives := d.gives ++ heard.flatMap (·.said.gives)
  let after ← deal a.lots (d.wants ++ heard.flatMap (·.wants)) gives
  checkKeeps d.sources (keptBy heard) a.lots after gives
  -- The book has settled all that is its own before the rules hear what it came to
  let supply ← settleSupplies (s.ledgered d) d.sources gives
  checkFrozen s.frozen d.sources gives
  let frozen ← collect (settleFreeze s.frozen (s.ledgered d).definitions (decides d heard) c.effectiveTimeMs) e.own.freezes
  .ok ⟨c.effectiveTimeMs, gives, after, supply, frozen⟩

/-! ## Stage 6: commit -/

/-- The marks a transition leaves. -/
def marksOf (d : Deal) (id : Digest32) (x : Settled) : List (Topic × Mark × Marked) :=
  (madeUnits d.sources x.gives).map (fun (r, u) => (.supply r, .unit u, ⟨id⟩)) ++
  [(d.once.mark.1, d.once.mark.2, ⟨id⟩)]

def commit (s : LedgerState) (d : Deal) (p : Prepared) (a : Loaded) (x : Settled) : LedgerState :=
  { (marksOf d p.id x).foldl LedgerState.mark s with
    accounts := settleAccounts s.accounts d.sources a.lots x.gives
    definitions := d.definitions ++ s.definitions
    supply := x.supply ++ s.supply.filter fun r => r.resourceId ∉ x.supply.map (·.resourceId)
    frozen := x.frozen.foldl writeFrozen s.frozen }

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

/-- The pure transition combining the rules and the money book. A refused one writes nothing, and counts all the same. -/
def transition (c : BatchContext) (s : LedgerState) (e : Entry) : Outcome :=
  let count := c.counted e
  match syntaxStage c s e with
  | .error err => .rejected err 1 count
  | .ok p => match authenticate c e.deal e.signatures p.id with
    | .error err => .rejected err 2 count
    | .ok statements => match readStage s e.deal p with
      | .error err => .rejected err 3 count
      | .ok a => match askStage c s e.deal p statements a with
        | .error err => .rejected err 4 count
        | .ok heard => match settleStage c s e a heard with
          | .error err => .rejected err 5 count
          | .ok x => .accepted ⟨commit s e.deal p a x, count, p, statements, a, heard, x⟩

/-- The parts as they came, and all that follows: `whole`, if the rest of the entry can be read. -/
def receive (c : BatchContext) (s : LedgerState) (dealBytes ownBytes : ByteArray) (signatures : List (Option ByteArray)) (brings : List ByteArray) (bookMay : Nat) (whole : Bool) : Outcome :=
  match decodePart Read.deal dealBytes, decodePart Read.own ownBytes, whole with
    | .ok d, .ok o, true => transition c s ⟨d, o, signatures, brings, bookMay⟩
    | _, _, _ => .rejected Read.invalid 1 (bytesCost c.entryBytes)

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
  ["bounds:not_yet", "once:too_far", "supply:unknown_resource", "supply:wrong_asset", "supply:wrong_kind"]
/-- Whether a refusal is for good (`refused_for_good`). -/
def lasts (code : String) (stage : Nat) : Bool := stage ≤ 3 ∧ code ∉ changes

/-! ## The state commitment (Spec 05 §1) -/

/-- All rows of a ledger. `top`: the steps to a topic, by the parts of its name. -/
def LedgerState.rowsAt (s : LedgerState) (top : List String → List ByteArray) : Result StateRows := do
  let own (segments : List String) : List ByteArray := top segments ++ [StateTree.textStep ""]
  let row (topic : Topic) (table : Table) (key : ByteArray) (v : CborVal) : Result (List ByteArray × Cell) := do
    return (own topic.segments ++ table.path key, .bytes (← encodeLedgerCbor v))
  let half (odd : Bool) : Table := if odd then .marksOdd else .marksEven
  let held (x : Option PrincipalId × ProgramRow) : StateRows :=
    let at_ (name : String) := own ((x.1.map fun id => (Topic.state id).segments).getD ["book"]) ++ [StateTree.textStep "", StateTree.textStep name]
    [(at_ "program", .bytes x.2.program), (at_ "config", .bytes x.2.config), (at_ "notice", .amount x.2.noticeMs)]
  return List.flatten [
    s.programs.flatMap held,
    s.accounts.map fun ((p, r), n) => (own (Topic.account p).segments ++ Table.balances.path r, .amount n),
    ← s.definitions.mapM fun d => row (.asset d.resourceId) .definitions .empty d.encode,
    ← s.marks.mapM fun ((t, m), by_) => row t .marks m.key by_.encode,
    ← s.timed.mapM fun ((t, odd), x) => row t (half odd) .empty (.uint x.period),
    (← s.timed.mapM fun ((t, odd), x) => x.done.mapM fun (m, by_) => row t (half odd) m.key by_.encode).flatten,
    s.states.map fun ((id, key), v) => (own (Topic.state id).segments ++ [StateTree.bytesStep key], .bytes v),
    ← s.supply.mapM fun x => row (.supply x.resourceId) .supply .empty x.encode,
    ← s.frozen.mapM fun (k, f) => row (frozenTopic k) .frozen .empty (f.encode k)]
/-- Those under `["tree", ...domainSegments, ...topicSegments, "", ...tableAndKey]`, as the signers of the ledger's domain sign them. -/
def LedgerState.rows (s : LedgerState) : Result StateRows :=
  s.rowsAt fun segments => StateTree.textStep "tree" :: (domainSegments s.domainId ++ segments).map StateTree.textStep
/-- What stands in the book and below it alone. -/
def LedgerState.bookRows (s : LedgerState) : Result StateRows :=
  { s with frozen := [] }.rowsAt fun segments => (segments.drop 1).map StateTree.textStep

/-- A ledger's state commitment: the root of all its rows. -/
def LedgerState.root (commits : Commitment) (s : LedgerState) : Result Digest32 := do commits.rootOf (← s.rows)

/-- A ledger's `book` branch root (Spec 07 §3.1). -/
def LedgerState.bookRoot (commits : Commitment) (s : LedgerState) : Result Digest32 := do commits.rootOf (← s.bookRows)

end ChronologLedger
