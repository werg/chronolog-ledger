import ChronologLedger.ImportHistory
import ChronologLedger.VaultData

/-!
# Checking another ledger's steps (`judge.ts`, `findings.ts`; Spec 07)

What a ledger finds itself about another: that a step follows that ledger's rules, or that a state of
it refuses a transaction. The rules are run by the same `transition` this ledger runs its own by.

What a finding is worth: `step_ran`, `refused_by_rules`. A claim every step of which can be shown is
true (`claim_true`), so for some step of a false claim nobody has evidence, and one honest member can ask for it.

`Judge` holds what is not modelled here: how evidence is read, the hashes things are known by, the
signature check, the size bound, and which evidence anybody ever comes up with (`known`). A witness is the whole state it opens, or nothing: bytes that lack a
node the run reads open nothing.
-/

namespace ChronologLedger.Disputes

open Bridge

/-! ## What is claimed and found -/

/-- That `count` steps, committed to by `steps`, lead by `rules` from one state to another. -/
@[ext] structure Claim where
  rules : Digest32
  start : Digest32
  startMs : Nat
  to : Digest32
  toMs : Nat
  throughMs : Nat
  count : Nat
  steps : Digest32

inductive Finding where
  | step (claim : Claim) (index : Nat)
  | refused (rules root : Digest32) (atMs : Nat) (input : Digest32)
  /-- The others: that a transaction or all steps are carried, or that a committee signed. No theorem here rests on them. -/
  | other

/-- All that decides what a transaction does on a ledger, but for the transaction and the state. -/
structure Rules where
  logId : Digest32
  domainId : String
  authorityCutMs : Nat
  maxFuel : Nat
  openPrograms : Bool
  revokedPrincipals : List PrincipalId
  sources : List ImportSource
  holders : Table
  homeLog : Digest32
  homeDomain : String

structure Transaction where
  intent : TransitionIntent
  keys : List ByteArray
  statements : List SignedStatement
  imports : List LedgerImport

structure StepInput where
  transaction : Transaction
  atMs : Nat
  factId : Digest32
  author : String
  commandId : String
  part : String

/-- A step as a claim commits to it. -/
@[ext] structure Leaf where
  input : Digest32
  after : Digest32
  clockMs : Nat

structure StepEvidence where
  rules : Rules
  input : StepInput
  after : Digest32
  clockMs : Nat
  path : List Digest32
  before : Option (Leaf × List Digest32)
  witness : ByteArray

inductive Evidence where
  | step (e : StepEvidence)
  | refused (rules : Rules) (t : Transaction) (witness : ByteArray)
  | other

structure Judge where
  verify : VerifySignature
  /-- How the ledgers whose steps are checked commit to their states. -/
  commits : Commitment := Prolly.commitment
  evidence : ByteArray → Option Evidence
  /-- The state with this root that a witness opens as far as a run reads it. -/
  opened : ByteArray → Digest32 → Option LedgerState
  opened_root : ∀ {w r s}, opened w r = some s → s.root commits = .ok r
  /-- Whether a transaction, with all it reads of a state, is within the size bound. -/
  fits : LedgerState → Transaction → Bool
  /-- How many bytes it brings (`BatchContext.bytes`). -/
  bytes : Transaction → Nat
  /-- What the other findings ask. -/
  others : LedgerState → ByteArray → ByteArray → Bool
  nameRules : Rules → Digest32
  nameTransaction : Transaction → Digest32
  nameInput : StepInput → Digest32
  leaf : Leaf → Digest32
  node : Digest32 → Digest32 → Digest32
  effectId : Rules → StepInput → String → Digest32
  /-- The evidence for the step at a place that anybody comes up with. Every hash has collisions, but that says nothing as
      long as nobody has one: so what can be shown, and what the hash is trusted for, is asked of this evidence alone.
      The theorems hold for every such set. So it may be all that was ever handed in or could have been, by people who
      had seen the claims and everything before. -/
  known : Nat → StepEvidence → Prop

/-! ## Running another ledger's rules -/

def Rules.context (r : Rules) (j : Judge) (t : Transaction) (atMs : Nat) (factId : Digest32) (effectId : String → Digest32) (vouches : LedgerImport → Bool) : BatchContext where
  effectiveTimeMs := atMs
  factId := factId
  authorityCutMs := r.authorityCutMs
  keys := t.keys.map fun k => (principalId k, k)
  revokedPrincipals := r.revokedPrincipals
  caps := r.holders.filter fun h => h.1 ∈ t.intent.body.requiredSigners ++ t.statements.flatMap (·.core.signers)
  openPrograms := r.openPrograms
  remainingFuel := r.maxFuel
  bytes := j.bytes t
  verify := j.verify
  commits := j.commits
  effectId := effectId
  statements := t.statements
  sources := r.sources
  imports := t.imports
  vouches := vouches

/-- Of its home a ledger others check takes only objects: of nothing else could home tell whether it was so. -/
def Rules.takes (r : Rules) (x : LedgerImport) : Bool := match x.row with
  | .object _ => true
  | _ => ¬(x.attestation.logId = r.homeLog ∧ x.attestation.domainId = r.homeDomain)

def runByRules (j : Judge) (r : Rules) (s : LedgerState) (t : Transaction) (c : BatchContext) : Outcome :=
  if j.fits s t then if t.imports.all r.takes then transition c s t.intent else .rejected "import:not_checkable" 1 (c.count t.intent.body)
  else .rejected "bounds:not_checkable" 1 (c.count t.intent.body)

def sameObject (a b : VersionedObject) : Bool := match encodeLedgerCbor a.encode, encodeLedgerCbor b.encode with
  | .ok x, .ok y => x = y
  | _, _ => false
/-- The version of `o` was used up here, and said what `o` says. -/
def usedUp (here : LedgerState) (o : VersionedObject) : Bool := match here.consumed.lookup o.ref with
  | some m => m.object = objectHash o
  | none => false
/-- Whether what another ledger shows of this one is so. -/
def isSo (here : LedgerState) (x : LedgerImport) : Bool :=
  if x.attestation.logId = here.logId ∧ x.attestation.domainId = here.domainId then match x.row with
    | .object o => match here.object? o.ref.objectId with
      | some now => if now.ref.version = o.ref.version then sameObject now o else usedUp here o
      | none => usedUp here o
    | _ => false
  else true

/-! ## The steps a claim commits to -/

def Judge.climb (j : Judge) : Nat → List Digest32 → Digest32 → Digest32
  | _, [], x => x
  | i, s :: path, x => j.climb (i / 2) path (if i % 2 = 1 then j.node s x else j.node x s)

/-- `leaf` is step `index` of the `count` under `root`. -/
def Judge.isStep (j : Judge) (root : Digest32) (count index : Nat) (leaf : Leaf) (path : List Digest32) : Bool :=
  index < count ∧ path.length ≤ 63 ∧ count ≤ 2 ^ path.length ∧ (0 < path.length → 2 ^ (path.length - 1) < count) ∧ j.climb index path (j.leaf leaf) = root

/-- The pairs `climb` names on its way. -/
def Judge.along (j : Judge) : Nat → List Digest32 → Digest32 → List (Digest32 × Digest32)
  | _, [], _ => []
  | i, s :: path, x => (if i % 2 = 1 then (s, x) else (x, s)) :: j.along (i / 2) path (if i % 2 = 1 then j.node s x else j.node x s)

def StepEvidence.leaf (e : StepEvidence) (j : Judge) : Leaf := ⟨j.nameInput e.input, e.after, e.clockMs⟩
/-- What is hashed in checking the evidence for step `i`: leaves and pairs of nodes. -/
def StepEvidence.leaves (e : StepEvidence) (j : Judge) : List Leaf := e.leaf j :: (e.before.map Prod.fst).toList
def StepEvidence.nodes (e : StepEvidence) (j : Judge) (i : Nat) : List (Digest32 × Digest32) := j.along i e.path (j.leaf (e.leaf j)) ++ match e.before with
  | some (l, path) => j.along (i - 1) path (j.leaf l)
  | none => []

/-- The hash that names steps and nodes has no collision among what is hashed in checking the evidence somebody has:
    `NoCollision`, as for a state's tree, but that how steps are hashed is not modelled here. -/
structure Judge.Apart (j : Judge) : Prop where
  leaf : ∀ {i i' e e'}, j.known i e → j.known i' e' → ∀ a ∈ e.leaves j, ∀ b ∈ e'.leaves j, j.leaf a = j.leaf b → a = b
  node : ∀ {i i' e e'}, j.known i e → j.known i' e' → ∀ a ∈ e.nodes j i, ∀ b ∈ e'.nodes j i', j.node a.1 a.2 = j.node b.1 b.2 → a = b

/-! ## What holds -/

def slackMs : Nat := 3600000
def latest (clockMs atMs : Nat) : Nat := max clockMs atMs

/-- The state `root` of a ledger with these rules, as `witness` opens it. -/
def Judge.stateAt (j : Judge) (r : Rules) (root : Digest32) (witness : ByteArray) : Option LedgerState :=
  (j.opened witness root).map fun s => { s with logId := r.logId, domainId := r.domainId }

def Judge.stepHolds (j : Judge) (c : Claim) (index : Nat) (e : StepEvidence) (here : LedgerState) : Bool :=
  let start : Digest32 × Nat := match e.before with
    | some (l, _) => (l.after, l.clockMs)
    | none => (c.start, c.startMs)
  j.isStep c.steps c.count index (e.leaf j) e.path &&
  (match index, e.before with
    | 0, none => true
    | i+1, some (l, path) => j.isStep c.steps c.count i l path
    | _, _ => false) &&
  decide (start.2 ≤ e.input.atMs + slackMs ∧ e.input.atMs ≤ c.throughMs ∧ e.clockMs = latest start.2 e.input.atMs) &&
  decide (index + 1 = c.count → e.after = c.to ∧ e.clockMs = c.toMs) &&
  decide (j.nameRules e.rules = c.rules) &&
  match j.stateAt e.rules start.1 e.witness with
  | none => false
  | some s => match runByRules j e.rules s e.input.transaction (e.rules.context j e.input.transaction e.input.atMs e.input.factId (j.effectId e.rules e.input) (isSo here)) with
    | .rejected .. => false
    | .accepted a => match a.next.root j.commits with
      | .ok root => root = e.after
      | .error _ => false

def Judge.refusedHolds (j : Judge) (rules root : Digest32) (atMs : Nat) (input : Digest32) (r : Rules) (t : Transaction) (witness : ByteArray) (here : LedgerState) : Bool :=
  decide (j.nameTransaction t = input) && decide (j.nameRules r = rules) &&
  match j.stateAt r root witness with
  | none => false
  | some s => match runByRules j r s t (r.context j t atMs input (fun _ => input) (isSo here)) with
    | .rejected .. => true
    | .accepted _ => false

/-! ## Reading a finding, as the kernel does and as a predicate does -/

def readBytes (v : CborVal) (name : String) : Option Digest32 := match v.field? name with
  | some (.bytes b) => some b
  | _ => none
def readNat (v : CborVal) (name : String) : Option Nat := match v.field? name with
  | some (.uint n) => some n
  | _ => none
def readClaim (v : CborVal) : Option Claim := do
  return ⟨← readBytes v "rules", ← readBytes v "from", ← readNat v "fromMs", ← readBytes v "to", ← readNat v "toMs", ← readNat v "throughMs", ← readNat v "count", ← readBytes v "steps"⟩
def readFinding (v : CborVal) : Option Finding := match v with
  | .array [.text "Step", x] => do return .step (← readClaim (← x.field? "claim")) (← readNat x "index")
  | .array [.text "Refused", x] => do return .refused (← readBytes x "rules") (← readBytes x "root") (← readNat x "atMs") (← readBytes x "input")
  | _ => some .other

def Claim.Is (c : Claim) (x : CborVal) : Prop := FieldIs x "rules" (BytesIs c.rules) ∧ FieldIs x "from" (BytesIs c.start) ∧ FieldIs x "fromMs" (NatIs c.startMs) ∧
  FieldIs x "to" (BytesIs c.to) ∧ FieldIs x "toMs" (NatIs c.toMs) ∧ FieldIs x "throughMs" (NatIs c.throughMs) ∧ FieldIs x "count" (NatIs c.count) ∧
  FieldIs x "steps" (BytesIs c.steps)

/-- `findingHolds`: whatever is missing or malformed means no. -/
def Judge.holds (j : Judge) (here : LedgerState) (finding evidence : ByteArray) : Bool := match decodeLedgerCbor finding with
  | .error _ => false
  | .ok v => match readFinding v, j.evidence evidence with
    | some (.step c i), some (.step e) => j.stepHolds c i e here
    | some (.refused rules root atMs input), some (.refused r t w) => j.refusedHolds rules root atMs input r t w here
    | some .other, some .other => j.others here finding evidence
    | _, _ => false

/-! ## What findings are worth -/

/-- One step of a ledger by its rules, from the state `x` to the state `y`: root and latest time each. `So` is what it may
    have been told of other ledgers. This is the ledger's own run: nothing in it asks a home. -/
def Ran (j : Judge) (So : LedgerImport → Prop) (rules : Digest32) (x y : Digest32 × Nat) : Prop :=
  ∃ (r : Rules) (i : StepInput) (s : LedgerState) (a : Accepted), j.nameRules r = rules ∧ s.logId = r.logId ∧ s.domainId = r.domainId ∧
    s.root j.commits = .ok x.1 ∧ transition (r.context j i.transaction i.atMs i.factId (j.effectId r i) fun _ => true) s i.transaction.intent = .accepted a ∧
    a.next.root j.commits = .ok y.1 ∧ x.2 ≤ i.atMs + slackMs ∧ y.2 = latest x.2 i.atMs ∧ ∀ m ∈ i.transaction.imports, So m

/-- Steps by the rules, one after the other. -/
inductive Lead (j : Judge) (So : LedgerImport → Prop) (rules : Digest32) (x : Digest32 × Nat) : Digest32 × Nat → Prop
  | start : Lead j So rules x x
  | more {y z : Digest32 × Nat} (sofar : Lead j So rules x y) (next : Ran j So rules y z) : Lead j So rules x z

theorem Lead.trans {j : Judge} {So : LedgerImport → Prop} {rules : Digest32} {x y z : Digest32 × Nat} (a : Lead j So rules x y) (b : Lead j So rules y z) : Lead j So rules x z := by
  induction b with
  | start => exact a
  | more _ next ih => exact .more ih next

/-- Somebody can show step `i` of the claim to a ledger, whose state `here` tells truly what it held. -/
def Shown (j : Judge) (So : LedgerImport → Prop) (c : Claim) (i : Nat) : Prop :=
  ∃ (e : StepEvidence) (here : LedgerState), j.known i e ∧ j.stepHolds c i e here = true ∧ ∀ x, isSo here x = true → So x

/-- The rules refuse that transaction in that state: in the kernel, or because no home could check it, too much as it reads or taking from home what home cannot look up. -/
def Refuses (j : Judge) (So : LedgerImport → Bool → Prop) (rules root : Digest32) (atMs : Nat) (input : Digest32) : Prop :=
  ∃ (r : Rules) (t : Transaction) (s : LedgerState), j.nameRules r = rules ∧ j.nameTransaction t = input ∧ s.logId = r.logId ∧ s.domainId = r.domainId ∧ s.root j.commits = .ok root ∧
    (j.fits s t = false ∨ (∃ x ∈ t.imports, r.takes x = false) ∨
      ∃ vouches, (∀ x, So x (vouches x)) ∧ ∃ code stage fuel, transition (r.context j t atMs input (fun _ => input) vouches) s t.intent = .rejected code stage fuel)

/-! ### A ledger that is not asked accepts what one that is asked accepts -/

theorem lax_reference {c : BatchContext} {s : LedgerState} {b : IntentBody} {a a' : References} {r : ReadOnlyRef} (h : readReference c s b a r = .ok a') :
    readReference { c with vouches := fun _ => true } s b a r = .ok a' := by
  unfold readReference at h ⊢
  split at h
  · exact h
  · exact h
  · split at h
    · simp at h
    · rename_i x found
      simp only [bind_ok, require_ok, recode_ok, Except.ok.injEq] at h
      obtain ⟨named, isId, u, same, u', checked, _, _, rfl⟩ := h
      simp only [found]
      simp [bind_ok, require_ok, recode_ok, isId, same, checked]

theorem lax_references {c : BatchContext} {s : LedgerState} {b : IntentBody} : ∀ {rs : List ReadOnlyRef} {a a' : References},
    steps (readReference c s b) a rs = .ok a' → steps (readReference { c with vouches := fun _ => true } s b) a rs = .ok a'
  | [], _, _, h => h
  | r :: rs, a, a', h => by
    simp only [steps, bind_ok] at h ⊢
    obtain ⟨m, hm, rest⟩ := h
    exact ⟨m, lax_reference hm, lax_references rest⟩

theorem lax_read {c : BatchContext} {s : LedgerState} {b : IntentBody} {outputs : List VersionedObject} {a : Authorized}
    (h : readStage c s b outputs = .ok a) : readStage { c with vouches := fun _ => true } s b outputs = .ok a := by
  simp only [readStage, bind_ok] at h ⊢
  obtain ⟨i, hi, r, hr, rest⟩ := h
  exact ⟨i, hi, r, lax_references hr, rest⟩

theorem lax_transition {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : transition c s tx = .accepted a) :
    transition { c with vouches := fun _ => true } s tx = .accepted a := by
  have st := accepted_stages h
  have e1 : syntaxStage { c with vouches := fun _ => true } s tx = .ok a.prepared := st.syntaxOk
  have e2 : authenticate { c with vouches := fun _ => true } tx a.prepared.id = .ok a.statements := st.authenticOk
  have e3 := lax_read st.readOk
  have e4 : settleStage { c with vouches := fun _ => true } s tx.body a.authorized = .ok (a.balance, a.accounts, a.grants) := st.settleOk
  have e5 := st.redeemersOk
  have e6 : runPredicates (checkedView { c with vouches := fun _ => true } s tx.body a.prepared a.statements a.authorized) (knownTo s tx.body a.authorized.published)
    ((requiredPredicates s.grants tx.body a.authorized.loaded (knownTo s tx.body a.authorized.published)).zip tx.body.redeemersByTarget) = (a.steps, .ok a.effects) := st.runOk
  have e7 : checkFindings { c with vouches := fun _ => true } s a.statements = .ok () := st.foundOk
  have e8 : a.next = commit { c with vouches := fun _ => true } s tx.body a.prepared a.authorized a.balance a.accounts a.grants a.effects := st.nextIs
  have e9 : a.fuel = ({ c with vouches := fun _ => true } : BatchContext).count tx.body + a.steps := st.fuelIs
  unfold transition
  simp only [e1, e2, e3, e4, e5, e6, e7, ← e8, ← e9]

/-! ### Steps -/

theorem climb_once {j : Judge} : ∀ {p q : List Digest32} {i : Nat} {x y : Digest32}, (∀ a ∈ j.along i p x, ∀ b ∈ j.along i q y, j.node a.1 a.2 = j.node b.1 b.2 → a = b) →
    p.length = q.length → j.climb i p x = j.climb i q y → x = y
  | [], [], _, _, _, _, _, h => h
  | a :: p, b :: q, i, x, y, apart, len, h => by
    have := climb_once (fun m hm n hn => apart m (List.mem_cons_of_mem _ hm) n (List.mem_cons_of_mem _ hn)) (by simpa using len) (show j.climb (i / 2) p _ = j.climb (i / 2) q _ from h)
    have one := apart _ List.mem_cons_self _ List.mem_cons_self
    split at this
    · rename_i odd
      simp only [odd, ↓reduceIte] at one
      exact (Prod.mk.inj (one this)).2
    · rename_i even
      simp only [even, ↓reduceIte] at one
      exact (Prod.mk.inj (one this)).1

private theorem height_once {n m k : Nat} (hn : k ≤ 2 ^ n) (hm : k ≤ 2 ^ m) (ln : 0 < n → 2 ^ (n - 1) < k) (lm : 0 < m → 2 ^ (m - 1) < k) : n = m := by
  have one : ∀ {a b : Nat}, k ≤ 2 ^ a → (0 < b → 2 ^ (b - 1) < k) → b ≤ a := fun {a b} ha hb => by
    rcases Nat.lt_or_ge a b with lt | ge
    · have := Nat.pow_le_pow_right (n := 2) (by omega) (show a ≤ b - 1 by omega)
      have := hb (by omega)
      omega
    · exact ge
  exact Nat.le_antisymm (one hm ln) (one hn lm)

/-- `l` is step `i` of the claim, by evidence somebody has. -/
def Judge.Commits (j : Judge) (c : Claim) (i : Nat) (l : Leaf) : Prop :=
  ∃ (path : List Digest32) (k : Nat) (e : StepEvidence), j.known k e ∧ j.isStep c.steps c.count i l path = true ∧ l ∈ e.leaves j ∧ ∀ n ∈ j.along i path (j.leaf l), n ∈ e.nodes j k

/-- A claim commits to one step at each place. -/
theorem commits_once {j : Judge} (apart : j.Apart) {c : Claim} {i : Nat} {l l' : Leaf} (h : j.Commits c i l) (h' : j.Commits c i l') : l = l' := by
  obtain ⟨p, k, e, known, h, mem, within⟩ := h
  obtain ⟨p', k', e', known', h', mem', within'⟩ := h'
  simp only [Judge.isStep, decide_eq_true_eq] at h h'
  exact apart.leaf known known' _ mem _ mem' (climb_once (fun a ha b hb => apart.node known known' a (within a ha) b (within' b hb))
    (height_once h.2.2.1 h'.2.2.1 h.2.2.2.1 h'.2.2.2.1) (h.2.2.2.2.trans h'.2.2.2.2.symm))

theorem runByRules_ok {j : Judge} {r : Rules} {s : LedgerState} {t : Transaction} {c : BatchContext} {a : Accepted} (h : runByRules j r s t c = .accepted a) :
    transition c s t.intent = .accepted a := by
  unfold runByRules at h
  split at h
  · split at h
    · exact h
    · cases h
  · cases h

theorem stateAt_ok {j : Judge} {r : Rules} {root : Digest32} {w : ByteArray} {s : LedgerState} (h : j.stateAt r root w = some s) :
    s.logId = r.logId ∧ s.domainId = r.domainId ∧ s.root j.commits = .ok root := by
  simp only [Judge.stateAt, Option.map_eq_some_iff] at h
  obtain ⟨s', opened, rfl⟩ := h
  exact ⟨rfl, rfl, show s'.root j.commits = _ from j.opened_root opened⟩

/-- **A shown step ran**: from where the step before it in the claim ended, or from the claim's start, to
    where the claim says it did, by the rules the claim names. -/
theorem step_ran {j : Judge} {So : LedgerImport → Prop} {c : Claim} {i : Nat} (h : Shown j So c i) :
    ∃ (l : Leaf), j.Commits c i l ∧ (i + 1 = c.count → (l.after, l.clockMs) = (c.to, c.toMs)) ∧
      ((i = 0 ∧ Ran j So c.rules (c.start, c.startMs) (l.after, l.clockMs)) ∨
        ∃ k b, i = k + 1 ∧ j.Commits c k b ∧ Ran j So c.rules (b.after, b.clockMs) (l.after, l.clockMs)) := by
  obtain ⟨e, here, known, h, so⟩ := h
  simp only [Judge.stepHolds, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨isStep, before⟩, times⟩, last⟩, rules⟩, run⟩ := h
  refine ⟨e.leaf j, ⟨_, i, e, known, isStep, List.mem_cons_self, fun n hn => List.mem_append_left _ hn⟩, fun e' => Prod.ext (last e').1 (last e').2, ?_⟩
  split at run
  · cases run
  rename_i s opened
  split at run
  · cases run
  rename_i a ran
  split at run
  rotate_left
  · cases run
  rename_i root after
  simp only [decide_eq_true_eq] at run
  subst run
  obtain ⟨log, domain, root⟩ := stateAt_ok opened
  have ran := runByRules_ok ran
  have told := (imports_attested ran)
  have all : ∀ m ∈ e.input.transaction.imports, So m := fun m hm => by
    rw [show e.input.transaction.imports = (e.rules.context j e.input.transaction e.input.atMs e.input.factId (j.effectId e.rules e.input) (isSo here)).imports from rfl, ← told.1] at hm
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    exact so _ (told.2.2 u hu).2.2
  have done : ∀ x, x = (match e.before with | some (l, _) => (l.after, l.clockMs) | none => (c.start, c.startMs)) → Ran j So c.rules x (e.after, e.clockMs) := fun x hx => by
    subst hx
    exact ⟨e.rules, e.input, s, a, rules, log, domain, root, lax_transition ran, after, times.1, times.2.2, all⟩
  cases hb : e.before with
  | none =>
    rw [hb] at before done
    cases i with
    | zero => exact .inl ⟨rfl, done _ rfl⟩
    | succ => simp at before
  | some b =>
    rw [hb] at before done
    cases i with
    | zero => simp at before
    | succ k => exact .inr ⟨k, b.1, rfl, ⟨b.2, k + 1, e, known, before, by simp [StepEvidence.leaves, hb], fun n hn => by
        simp only [StepEvidence.nodes, hb]
        exact List.mem_append_right _ hn⟩, done _ rfl⟩

/-- **A claim every step of which can be shown is true**: its steps lead by its rules from its first state to its last. -/
theorem claim_true {j : Judge} (apart : j.Apart) {So : LedgerImport → Prop} {c : Claim} (empty : c.count = 0 → (c.start, c.startMs) = (c.to, c.toMs))
    (all : ∀ i < c.count, Shown j So c i) : Lead j So c.rules (c.start, c.startMs) (c.to, c.toMs) := by
  have upTo : ∀ n, n < c.count → ∃ l, j.Commits c n l ∧ (n + 1 = c.count → (l.after, l.clockMs) = (c.to, c.toMs)) ∧
      Lead j So c.rules (c.start, c.startMs) (l.after, l.clockMs) := fun n => by
    induction n with
    | zero =>
      intro lt
      obtain ⟨l, is, last, ⟨_, ran⟩ | ⟨k, _, e, _⟩⟩ := step_ran (all 0 lt)
      · exact ⟨l, is, last, .more .start ran⟩
      · omega
    | succ n ih =>
      intro lt
      obtain ⟨b, isB, _, sofar⟩ := ih (by omega)
      obtain ⟨l, is, last, ⟨e, _⟩ | ⟨k, b', e, isB', ran⟩⟩ := step_ran (all (n + 1) lt)
      · omega
      · obtain rfl : n = k := by omega
        obtain rfl := commits_once apart isB isB'
        exact ⟨l, is, last, .more sofar ran⟩
  rcases Nat.eq_zero_or_pos c.count with zero | pos
  · rw [← empty zero]; exact .start
  · obtain ⟨l, _, last, lead⟩ := upTo (c.count - 1) (by omega)
    rw [← last (by omega)]
    exact lead

/-- **Of a false claim, there is a step for which nobody has evidence.** So who has the history always has something to ask. -/
theorem false_claim {j : Judge} (apart : j.Apart) {So : LedgerImport → Prop} {c : Claim} (empty : c.count = 0 → (c.start, c.startMs) = (c.to, c.toMs))
    (lie : ¬ Lead j So c.rules (c.start, c.startMs) (c.to, c.toMs)) : ∃ i < c.count, ¬ Shown j So c i :=
  Classical.byContradiction fun none_ => lie (claim_true apart empty fun i lt => Classical.byContradiction fun no => none_ ⟨i, lt, no⟩)

/-- **What is found refused, the rules refuse.** -/
theorem refused_by_rules {j : Judge} {So : LedgerImport → Bool → Prop} {rules root : Digest32} {atMs : Nat} {input : Digest32} {r : Rules} {t : Transaction} {w : ByteArray} {here : LedgerState}
    (so : ∀ x, So x (isSo here x)) (h : j.refusedHolds rules root atMs input r t w here = true) : Refuses j So rules root atMs input := by
  simp only [Judge.refusedHolds, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨named, isRules⟩, run⟩ := h
  split at run
  · cases run
  rename_i s opened
  obtain ⟨log, domain, isRoot⟩ := stateAt_ok opened
  refine ⟨r, t, s, isRules, named, log, domain, isRoot, ?_⟩
  split at run
  rotate_left
  · cases run
  rename_i code stage fuel ran
  unfold runByRules at ran
  split at ran
  · split at ran
    · exact .inr (.inr ⟨_, so, code, stage, fuel, ran⟩)
    · rename_i takes
      simp only [List.all_eq_true, Classical.not_forall] at takes
      obtain ⟨x, hx, no⟩ := takes
      exact .inr (.inl ⟨x, hx, by simpa using no⟩)
  · exact .inl (by simp_all)

/-! ### Reading -/

theorem Claim.agrees : Agrees Claim.Is := fun e a b => Claim.ext (agrees_field agrees_bytes e a.1 b.1) (agrees_field agrees_bytes e a.2.1 b.2.1) (agrees_field agrees_nat e a.2.2.1 b.2.2.1)
  (agrees_field agrees_bytes e a.2.2.2.1 b.2.2.2.1) (agrees_field agrees_nat e a.2.2.2.2.1 b.2.2.2.2.1) (agrees_field agrees_nat e a.2.2.2.2.2.1 b.2.2.2.2.2.1)
  (agrees_field agrees_nat e a.2.2.2.2.2.2.1 b.2.2.2.2.2.2.1) (agrees_field agrees_bytes e a.2.2.2.2.2.2.2 b.2.2.2.2.2.2.2)
theorem Claim.once : Once Claim.Is := fun _ _ _ a b => Claim.ext (once_field once_bytes a.1 b.1) (once_field once_bytes a.2.1 b.2.1) (once_field once_nat a.2.2.1 b.2.2.1)
  (once_field once_bytes a.2.2.2.1 b.2.2.2.1) (once_field once_nat a.2.2.2.2.1 b.2.2.2.2.1) (once_field once_nat a.2.2.2.2.2.1 b.2.2.2.2.2.1)
  (once_field once_nat a.2.2.2.2.2.2.1 b.2.2.2.2.2.2.1) (once_field once_bytes a.2.2.2.2.2.2.2 b.2.2.2.2.2.2.2)

theorem readBytes_is {v : CborVal} {name : String} {b : Digest32} (h : FieldIs v name (BytesIs b)) : readBytes v name = some b := by
  obtain ⟨_, e, rfl⟩ := h
  simp [readBytes, e]
theorem readNat_is {v : CborVal} {name : String} {n : Nat} (h : FieldIs v name (NatIs n)) : readNat v name = some n := by
  obtain ⟨_, e, rfl⟩ := h
  simp [readNat, e]
theorem readClaim_is {v : CborVal} {c : Claim} (h : c.Is v) : readClaim v = some c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp [readClaim, readBytes_is h1, readBytes_is h2, readNat_is h3, readBytes_is h4, readNat_is h5, readNat_is h6, readNat_is h7, readBytes_is h8]

/-- What the judge holds of a payload a predicate reads as a step. -/
theorem holds_step {j : Judge} {here : LedgerState} {raw ev : ByteArray} {x : CborVal} {c : Claim} {i : Nat} (h : j.holds here raw ev = true)
    (dec : decodeLedgerCbor raw = .ok (.array [.text "Step", x])) (isC : FieldIs x "claim" c.Is) (isI : FieldIs x "index" (NatIs i)) :
    ∃ e, readFinding (.array [.text "Step", x]) = some (.step c i) ∧ j.evidence ev = some (.step e) ∧ j.stepHolds c i e here = true := by
  obtain ⟨y, hy, isC⟩ := isC
  have : readFinding (.array [.text "Step", x]) = some (.step c i) := by simp [readFinding, hy, readClaim_is isC, readNat_is isI]
  simp only [Judge.holds, dec, this] at h
  split at h
  · rename_i e' _ same reads
    cases same
    exact ⟨_, this, reads, h⟩
  · rename_i same _; cases same
  · rename_i same _; cases same
  · cases h

theorem holds_refused {j : Judge} {here : LedgerState} {raw ev : ByteArray} {x : CborVal} {rules root input : Digest32} {atMs : Nat} (h : j.holds here raw ev = true)
    (dec : decodeLedgerCbor raw = .ok (.array [.text "Refused", x])) (h1 : FieldIs x "rules" (BytesIs rules)) (h2 : FieldIs x "root" (BytesIs root))
    (h3 : FieldIs x "atMs" (NatIs atMs)) (h4 : FieldIs x "input" (BytesIs input)) : ∃ r t w, j.refusedHolds rules root atMs input r t w here = true := by
  have : readFinding (.array [.text "Refused", x]) = some (.refused rules root atMs input) := by
    simp [readFinding, readBytes_is h1, readBytes_is h2, readNat_is h3, readBytes_is h4]
  simp only [Judge.holds, dec, this] at h
  split at h
  · rename_i same _; cases same
  · rename_i same _
    cases same
    exact ⟨_, _, _, h⟩
  · rename_i same _; cases same
  · cases h

/-! ## A statement of the type `finding` -/

/-- **What an accepted transition says this ledger found, it found**: nobody can sign it instead. -/
theorem found_itself {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : transition c s tx = .accepted a) {x : Digest32 × StatementCore}
    (hx : x ∈ a.statements) (type : x.2.typeId = findingType) :
    x.2.signers = [] ∧ ∃ f ev, c.findings = some f ∧ (x.2.payload, ev) ∈ (findingsOf a.statements).zip f.evidence ∧ f.holds s x.2.payload ev = true := by
  have st := accepted_stages h
  have form : (if x.2.typeId = findingType then x.2.signers = [] ∧ c.findings.isSome else x.2.signers ≠ []) := by
    have := st.authenticOk
    simp only [authenticate, bind_ok] at this
    obtain ⟨_, _, _, _, _, _, got⟩ := this
    obtain ⟨y, _, e⟩ := collect_mem got hx
    simp only [checkStatement, bind_ok, require_ok, Except.ok.injEq] at e
    obtain ⟨_, _, _, _, _, _, _, _, _, formed, _, _, rfl⟩ := e
    exact formed.1
  rw [ite_eq_left type] at form
  refine ⟨form.1, ?_⟩
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp form.2
  have found := st.foundOk
  simp only [checkFindings, hf, Option.getD_some, bind_ok, require_ok] at found
  obtain ⟨_, len, all⟩ := found
  have mem : x.2.payload ∈ findingsOf a.statements := List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simpa using type⟩, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp hi).1
  have pair : (x.2.payload, f.evidence[i]'(len ▸ lt)) ∈ (findingsOf a.statements).zip f.evidence := List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hi, List.getElem?_eq_getElem _⟩)
  exact ⟨f, _, hf, pair, all _ pair⟩

/-! ## What a ledger can tell of its past -/

/-- An object of this ledger in one of these states of it. -/
def Held (states : List LedgerState) (o : VersionedObject) : Prop := ∃ s ∈ states, ∃ o' ∈ s.objects, o'.ref = o.ref ∧ objectHash o' = objectHash o

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] : ∀ {t : List (α × β)} {k : α} {v : β}, t.lookup k = some v → (k, v) ∈ t
  | [], _, _, h => by simp at h
  | (k', v') :: t, k, v, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; cases beq_iff_eq.mp e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- Every marker is of an object some state held. -/
def Marked (states : List LedgerState) (s : LedgerState) : Prop := ∀ r m, s.consumed.lookup r = some m → ∃ t ∈ states, ∃ o ∈ t.objects, o.ref = r ∧ objectHash o = m.object

theorem marked_next {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} {states : List LedgerState} (h : transition c s tx = .accepted a)
    (sofar : Marked states s) (here : s ∈ states) : Marked states a.next := by
  intro r m hm
  rw [(accepted_stages h).nextIs] at hm
  simp only [commit, List.lookup_append, Option.or_eq_some_iff] at hm
  rcases hm with new | ⟨_, old⟩
  · obtain ⟨q, hq, e⟩ : ∃ q ∈ tx.body.consumedInputs, (q, (⟨a.prepared.id, c.factId, c.effectiveTimeMs, ((s.object? q.objectId).map objectHash).getD ByteArray.empty⟩ : ConsumedMarker)) = (r, m) := by
      simpa using mem_of_lookup new
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
    obtain ⟨o, _, read⟩ := collect_get (read_ok (accepted_stages h).readOk).inputs hi
    obtain ⟨live, is, _⟩ := input_mem read
    simp only [readInput, bind_ok] at read
    obtain ⟨_, _, read⟩ := read
    have found : s.object? q.objectId = some o := by
      unfold readLive at read
      split at read
      · rename_i found
        split at read
        · cases read; exact found
        · cases read
      · cases read
    exact ⟨s, here, o, live, is, by simp [found]⟩
  · exact sofar r m old

/-- **What a ledger says is so, was**: of its own it confirms only an object it once held, that said just this. -/
theorem so_was_held {states : List LedgerState} {here : LedgerState} (marked : Marked states here) (mem : here ∈ states) {x : LedgerImport} (h : isSo here x = true) :
    x.attestation.logId = here.logId → x.attestation.domainId = here.domainId → ∃ o, x.row = .object o ∧ Held states o := by
  intro log domain
  unfold isSo at h
  rw [ite_eq_left ⟨log, domain⟩] at h
  split at h
  rotate_left
  · cases h
  rename_i o row
  refine ⟨o, row, ?_⟩
  have used : usedUp here o = true → Held states o := fun h => by
    unfold usedUp at h
    split at h
    · rename_i m found
      obtain ⟨t, ht, o', ho', is, hash⟩ := marked _ _ found
      exact ⟨t, ht, o', ho', is, hash.trans (by simpa using h)⟩
    · cases h
  split at h
  · rename_i now found
    split at h
    · rename_i version
      have id := List.find?_some found
      simp only [decide_eq_true_eq] at id
      refine ⟨here, mem, now, List.mem_of_find?_eq_some found, ?_, ?_⟩
      · cases hn : now.ref; cases ho : o.ref; simp_all
      · unfold sameObject at h
        unfold objectHash
        split at h
        · rename_i e1 e2; simp only [decide_eq_true_eq] at h; rw [e1, e2, h]
        · cases h
    · exact used h
  · exact used h

end ChronologLedger.Disputes
