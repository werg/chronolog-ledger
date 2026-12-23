import ChronologLedger.Checked
import ChronologLedger.Disputes
import ChronologLedger.VaultPays

/-!
# What the guards of posts and checked vaults read, and what they allow

Their data as Lean structures, as `VaultData.lean` has it for the vault that trusts a committee, and
every way a post, a question and a checked vault come about, change and go. Bonds, fees and most times
are left out: no theorem here is about them. `CheckedRules.lean` shows that the programs allow no more.
-/

namespace ChronologLedger.Bridge

open CRL Build
open Disputes (Claim)

/-! ## Their data -/

/-- What a vault knows of the ledger it checks. -/
@[ext] structure Away where
  domain : Digest32
  era : Nat
  log : Digest32
  rules : Digest32
  trust : Digest32
def Away.Is (a : Away) (x : Val) : Prop := FieldIs x "domain" (BytesIs a.domain) ∧ FieldIs x "era" (NatIs a.era) ∧ FieldIs x "log" (BytesIs a.log) ∧
  FieldIs x "rules" (BytesIs a.rules) ∧ FieldIs x "trust" (BytesIs a.trust)

/-- The last state that stood, and by which post. -/
@[ext] structure Tip where
  clockMs : Nat
  post : Digest32
  root : Digest32
  throughMs : Nat
def Tip.Is (s : Tip) (x : Val) : Prop := FieldIs x "clockMs" (NatIs s.clockMs) ∧ FieldIs x "post" (BytesIs s.post) ∧ FieldIs x "root" (BytesIs s.root) ∧
  FieldIs x "throughMs" (NatIs s.throughMs)

/-- Of a vault's terms, what it holds, how long closing takes, and how long a post lies there before it can stand. -/
@[ext] structure CheckedTerms where
  asset : ResourceId
  closeMs : Nat
  finalMs : Nat
def CheckedTerms.Is (s : CheckedTerms) (x : Val) : Prop := FieldIs x "asset" (BytesIs s.asset) ∧ FieldIs x "closeMs" (NatIs s.closeMs) ∧ FieldIs x "finalMs" (NatIs s.finalMs)

@[ext] structure CheckedVault where
  away : Away
  claim : ResourceId
  closing : Option Nat
  founder : PrincipalId
  terms : CheckedTerms
  tip : Option Tip
def CheckedVault.Is (v : CheckedVault) (x : Val) : Prop := FieldIs x "away" (Away.Is v.away) ∧ FieldIs x "claim" (BytesIs v.claim) ∧
  FieldIs x "closing" (OptIs NatIs v.closing) ∧ FieldIs x "founder" (BytesIs v.founder) ∧ FieldIs x "terms" (CheckedTerms.Is v.terms) ∧ FieldIs x "tip" (OptIs Tip.Is v.tip)

/-- What a post claims, for which vault, on what terms, and from which post it goes on. All of it stays. -/
@[ext] structure Post where
  away : Away
  base : Digest32
  claim : Claim
  vault : Digest32
  terms : CheckedTerms
def Post.Is (p : Post) (x : Val) : Prop := FieldIs x "away" (Away.Is p.away) ∧ FieldIs x "base" (BytesIs p.base) ∧ FieldIs x "claim" (Claim.Is p.claim) ∧
  FieldIs x "vault" (BytesIs p.vault) ∧ FieldIs x "terms" (CheckedTerms.Is p.terms)

inductive Asks where
  | data
  /-- What became of the transaction with this name. -/
  | omitted (input : Digest32)
  | step (index : Nat)
def Asks.Is : Asks → Val → Prop
  | .data, x => ∃ y, x = variantVal "Data" y
  | .omitted b, x => x = variantVal "Omitted" (.bytes b)
  | .step i, x => x = variantVal "Step" (.uint i)
structure Question where
  asks : Asks
  backMs : Nat
  post : Digest32
def Question.Is (q : Question) (x : Val) : Prop := FieldIs x "asks" (Asks.Is q.asks) ∧ FieldIs x "backMs" (NatIs q.backMs) ∧ FieldIs x "post" (BytesIs q.post)

/-- Whom an exit pays: someone, or whoever holds a ticket by then. -/
inductive Payee where
  | account (who : PrincipalId)
  | ticket (id : Digest32)
def Payee.Is : Payee → Val → Prop
  | .account p, x => x = variantVal "Account" (.bytes p)
  | .ticket i, x => x = variantVal "Ticket" (.bytes i)
structure CheckedExit where
  amount : Nat
  claim : ResourceId
  to : Payee
  vault : Digest32
def CheckedExit.Is (m : CheckedExit) (x : Val) : Prop := FieldIs x "amount" (AmountIs m.amount) ∧ FieldIs x "claim" (BytesIs m.claim) ∧
  FieldIs x "to" (Payee.Is m.to) ∧ FieldIs x "vault" (BytesIs m.vault)
structure Ticket where
  holder : PrincipalId
  vault : Digest32
def Ticket.Is (m : Ticket) (x : Val) : Prop := FieldIs x "holder" (BytesIs m.holder) ∧ FieldIs x "vault" (BytesIs m.vault)

theorem Away.agrees : Agrees Away.Is := fun e a b => Away.ext (agrees_field agrees_bytes e a.1 b.1) (agrees_field agrees_nat e a.2.1 b.2.1)
  (agrees_field agrees_bytes e a.2.2.1 b.2.2.1) (agrees_field agrees_bytes e a.2.2.2.1 b.2.2.2.1) (agrees_field agrees_bytes e a.2.2.2.2 b.2.2.2.2)
theorem Tip.agrees : Agrees Tip.Is := fun e a b => Tip.ext (agrees_field agrees_nat e a.1 b.1) (agrees_field agrees_bytes e a.2.1 b.2.1)
  (agrees_field agrees_bytes e a.2.2.1 b.2.2.1) (agrees_field agrees_nat e a.2.2.2 b.2.2.2)
theorem CheckedTerms.agrees : Agrees CheckedTerms.Is := fun e a b => CheckedTerms.ext (agrees_field agrees_bytes e a.1 b.1) (agrees_field agrees_nat e a.2.1 b.2.1) (agrees_field agrees_nat e a.2.2 b.2.2)

theorem Away.once : Once Away.Is := fun _ _ _ a b => Away.ext (once_field once_bytes a.1 b.1) (once_field once_nat a.2.1 b.2.1)
  (once_field once_bytes a.2.2.1 b.2.2.1) (once_field once_bytes a.2.2.2.1 b.2.2.2.1) (once_field once_bytes a.2.2.2.2 b.2.2.2.2)
theorem Tip.once : Once Tip.Is := fun _ _ _ a b => Tip.ext (once_field once_nat a.1 b.1) (once_field once_bytes a.2.1 b.2.1)
  (once_field once_bytes a.2.2.1 b.2.2.1) (once_field once_nat a.2.2.2 b.2.2.2)
theorem CheckedTerms.once : Once CheckedTerms.Is := fun _ _ _ a b => CheckedTerms.ext (once_field once_bytes a.1 b.1) (once_field once_nat a.2.1 b.2.1) (once_field once_nat a.2.2 b.2.2)
theorem CheckedVault.once : Once CheckedVault.Is := fun _ _ _ a b => CheckedVault.ext (once_field Away.once a.1 b.1) (once_field once_bytes a.2.1 b.2.1)
  (once_field (once_opt once_nat) a.2.2.1 b.2.2.1) (once_field once_bytes a.2.2.2.1 b.2.2.2.1) (once_field CheckedTerms.once a.2.2.2.2.1 b.2.2.2.2.1) (once_field (once_opt Tip.once) a.2.2.2.2.2 b.2.2.2.2.2)
theorem Post.once : Once Post.Is := fun _ _ _ a b => Post.ext (once_field Away.once a.1 b.1) (once_field once_bytes a.2.1 b.2.1)
  (once_field Claim.once a.2.2.1 b.2.2.1) (once_field once_bytes a.2.2.2.1 b.2.2.2.1) (once_field CheckedTerms.once a.2.2.2.2 b.2.2.2.2)
theorem Asks.once : Once Asks.Is := by
  intro a b x ha hb
  cases a <;> cases b <;> simp_all [Asks.Is, variantVal]
theorem Question.once : Once Question.Is := fun ⟨_, _, _⟩ ⟨_, _, _⟩ _ a b => by
  cases once_field Asks.once a.1 b.1; cases once_field once_nat a.2.1 b.2.1; cases once_field once_bytes a.2.2 b.2.2; rfl

theorem Claim.read {d : Nat} {x : Val} (h : conformsAt (d+2) claimTy x = true) : ∃ c : Claim, c.Is x := by
  obtain ⟨_, h1⟩ := read_field h (name := "rules") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h2⟩ := read_field h (name := "from") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h3⟩ := read_field h (name := "fromMs") (t := .u64) (by simp) read_nat
  obtain ⟨_, h4⟩ := read_field h (name := "to") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h5⟩ := read_field h (name := "toMs") (t := .u64) (by simp) read_nat
  obtain ⟨_, h6⟩ := read_field h (name := "throughMs") (t := .u64) (by simp) read_nat
  obtain ⟨_, h7⟩ := read_field h (name := "count") (t := .u64) (by simp) read_nat
  obtain ⟨_, h8⟩ := read_field h (name := "steps") (t := .bytes32) (by simp) read_bytes
  exact ⟨⟨_, _, _, _, _, _, _, _⟩, h1, h2, h3, h4, h5, h6, h7, h8⟩
theorem Away.read {d : Nat} {x : Val} (h : conformsAt (d+2) awayTy x = true) : ∃ a : Away, a.Is x := by
  obtain ⟨_, h1⟩ := read_field h (name := "domain") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h2⟩ := read_field h (name := "era") (t := .u64) (by simp) read_nat
  obtain ⟨_, h3⟩ := read_field h (name := "log") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h4⟩ := read_field h (name := "rules") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h5⟩ := read_field h (name := "trust") (t := .bytes32) (by simp) read_bytes
  exact ⟨⟨_, _, _, _, _⟩, h1, h2, h3, h4, h5⟩
theorem Tip.read {d : Nat} {x : Val} (h : conformsAt (d+2) tipTy x = true) : ∃ a : Tip, a.Is x := by
  obtain ⟨_, h1⟩ := read_field h (name := "clockMs") (t := .u64) (by simp) read_nat
  obtain ⟨_, h2⟩ := read_field h (name := "post") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h3⟩ := read_field h (name := "root") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h4⟩ := read_field h (name := "throughMs") (t := .u64) (by simp) read_nat
  exact ⟨⟨_, _, _, _⟩, h1, h2, h3, h4⟩
theorem CheckedTerms.read {d : Nat} {x : Val} (h : conformsAt (d+2) termsTy x = true) : ∃ a : CheckedTerms, a.Is x := by
  obtain ⟨_, h1⟩ := read_field h (name := "asset") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h2⟩ := read_field h (name := "closeMs") (t := .u64) (by simp) read_nat
  obtain ⟨_, h3⟩ := read_field h (name := "finalMs") (t := .u64) (by simp) read_nat
  exact ⟨⟨_, _, _⟩, h1, h2, h3⟩
theorem CheckedVault.read {d : Nat} {x : Val} (h : conformsAt (d+4) checkedVaultTy x = true) : ∃ v : CheckedVault, v.Is x := by
  obtain ⟨_, h1⟩ := read_field h (name := "away") (t := awayTy) (by simp) Away.read
  obtain ⟨_, h2⟩ := read_field h (name := "claim") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h3⟩ := read_field h (name := "closing") (t := .option .u64) (by simp) (read_opt read_nat)
  obtain ⟨_, h4⟩ := read_field h (name := "terms") (t := termsTy) (by simp) CheckedTerms.read
  obtain ⟨_, h5⟩ := read_field h (name := "tip") (t := .option tipTy) (by simp) (read_opt Tip.read)
  obtain ⟨_, h6⟩ := read_field h (name := "founder") (t := .bytes32) (by simp) read_bytes
  exact ⟨⟨_, _, _, _, _, _⟩, h1, h2, h3, h6, h4, h5⟩
theorem Post.read {d : Nat} {x : Val} (h : conformsAt (d+3) postTy x = true) : ∃ p : Post, p.Is x := by
  obtain ⟨_, h1⟩ := read_field h (name := "away") (t := awayTy) (by simp) Away.read
  obtain ⟨_, h2⟩ := read_field h (name := "base") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h3⟩ := read_field h (name := "claim") (t := claimTy) (by simp) Claim.read
  obtain ⟨_, h4⟩ := read_field h (name := "vault") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h5⟩ := read_field h (name := "terms") (t := termsTy) (by simp) CheckedTerms.read
  exact ⟨⟨_, _, _, _, _⟩, h1, h2, h3, h4, h5⟩

/-- A value of a variant is one of its cases. -/
theorem read_case {d : Nat} {cs : List (String × Ty)} {x : Val} (h : conformsAt (d+1) (.variant cs) x = true) :
    ∃ name y t, x = variantVal name y ∧ cs.lookup name = some t ∧ conformsAt d t y = true := by
  unfold conformsAt at h
  split at h <;> simp_all [Option.any_eq_true, variantVal]
  obtain ⟨t, case, ok⟩ := h
  exact ⟨_, _, ⟨rfl, rfl⟩, t, case, ok⟩
theorem Asks.read {d : Nat} {x : Val} (h : conformsAt (d+2) asksTy x = true) : ∃ a : Asks, a.Is x := by
  obtain ⟨name, y, t, rfl, case, ok⟩ := read_case h
  simp only [List.lookup_cons] at case
  split at case
  · rename_i e; cases beq_iff_eq.mp e; exact ⟨.data, _, rfl⟩
  split at case
  · rename_i e; cases beq_iff_eq.mp e; cases case; obtain ⟨b, rfl⟩ := read_bytes ok; exact ⟨.omitted b, rfl⟩
  split at case
  · rename_i e; cases beq_iff_eq.mp e; cases case; obtain ⟨n, rfl⟩ := read_nat ok; exact ⟨.step n, rfl⟩
  · cases case
theorem Question.read {d : Nat} {x : Val} (h : conformsAt (d+3) questionTy x = true) : ∃ q : Question, q.Is x := by
  obtain ⟨_, h1⟩ := read_field h (name := "asks") (t := asksTy) (by simp) Asks.read
  obtain ⟨_, h2⟩ := read_field h (name := "backMs") (t := .u64) (by simp) read_nat
  obtain ⟨_, h3⟩ := read_field h (name := "post") (t := .bytes32) (by simp) read_bytes
  exact ⟨⟨_, _, _⟩, h1, h2, h3⟩
theorem Payee.read {d : Nat} {x : Val} (h : conformsAt (d+2) payeeTy x = true) : ∃ a : Payee, a.Is x := by
  obtain ⟨name, y, t, rfl, case, ok⟩ := read_case h
  simp only [List.lookup_cons] at case
  split at case
  · rename_i e; cases beq_iff_eq.mp e; cases case; obtain ⟨b, rfl⟩ := read_bytes ok; exact ⟨.account b, rfl⟩
  split at case
  · rename_i e; cases beq_iff_eq.mp e; cases case; obtain ⟨b, rfl⟩ := read_bytes ok; exact ⟨.ticket b, rfl⟩
  · cases case
theorem CheckedExit.read {d : Nat} {x : Val} (h : conformsAt (d+3) checkedExitTy x = true) : ∃ m : CheckedExit, m.Is x := by
  obtain ⟨_, h1⟩ := read_field h (name := "amount") (t := .u256) (by simp) read_amount
  obtain ⟨_, h2⟩ := read_field h (name := "claim") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h3⟩ := read_field h (name := "to") (t := payeeTy) (by simp) Payee.read
  obtain ⟨_, h4⟩ := read_field h (name := "vault") (t := .bytes32) (by simp) read_bytes
  exact ⟨⟨_, _, _, _⟩, h1, h2, h3, h4⟩
theorem Ticket.read {d : Nat} {x : Val} (h : conformsAt (d+2) ticketTy x = true) : ∃ m : Ticket, m.Is x := by
  obtain ⟨_, h1⟩ := read_field h (name := "holder") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h2⟩ := read_field h (name := "vault") (t := .bytes32) (by simp) read_bytes
  exact ⟨⟨_, _⟩, h1, h2⟩

/-! ## What the rules say -/

/-- The datum `raw` decodes as this case of the posts' data, or of the vault's. -/
def Reads (raw : ByteArray) (tag : String) (P : Val → Prop) : Prop := ∃ y, decodeLedgerCbor raw = .ok (variantVal tag y) ∧ P y
theorem Says.reads {ref : Digest32} {own : OwnershipGuard} {raw : ByteArray} {tag : String} {P : Val → Prop} (h : Says ref own raw tag P) : Reads raw tag P := h.2
theorem reads_once {raw : ByteArray} {tag tag' : String} {P Q : Val → Prop} (h : Reads raw tag P) (h' : Reads raw tag' Q) : tag = tag' ∧ ∃ y, P y ∧ Q y := by
  obtain ⟨y, e, p⟩ := h
  obtain ⟨_, e', q⟩ := h'
  rw [e] at e'
  obtain ⟨rfl, rfl⟩ := variantVal_inj (Except.ok.inj e')
  exact ⟨rfl, y, p, q⟩

def IsPost (ref : Digest32) (o : VersionedObject) (p : Post) : Prop := Says ref o.ownership o.datum "Post" p.Is
/-- The time of the post `o` runs from `since`: when it was made, or when all its steps were shown. -/
def PostSince (ref : Digest32) (o : VersionedObject) (since : Nat) : Prop := Says ref o.ownership o.datum "Post" fun y => FieldIs y "atMs" (NatIs since)
def IsQuestion (ref : Digest32) (o : VersionedObject) (q : Question) : Prop := Says ref o.ownership o.datum "Question" q.Is
def IsCheckedVault (ref : Digest32) (o : VersionedObject) (v : CheckedVault) : Prop := Says ref o.ownership o.datum "Vault" v.Is

/-- The transition says that its ledger found this. -/
def Found (t : CheckedTx) (tag : String) (P : Val → Prop) : Prop :=
  ∃ x ∈ t.statements, x.2.typeId = findingType ∧ x.2.signers = [] ∧ Reads x.2.payload tag P

/-- What answers a question about a post that claims `c`. That all steps were shown is no matter here. -/
def Answer (t : CheckedTx) (c : Claim) : Asks → Prop
  | .data => True
  | .omitted input => Found t "Refused" fun y => FieldIs y "rules" (BytesIs c.rules) ∧ FieldIs y "root" (BytesIs c.to) ∧ FieldIs y "atMs" (NatIs c.throughMs) ∧ FieldIs y "input" (BytesIs input)
  | .step i => Found t "Step" fun y => FieldIs y "claim" c.Is ∧ FieldIs y "index" (NatIs i)

/-- No output is the next version of input `i`. -/
def Gone (t : CheckedTx) (i : Nat) : Prop := ∀ x ∈ t.loaded.outputs.zip t.body.proposedOutputs, x.2.identity ≠ .successor i

/-- Every way a question goes. -/
inductive QuestionGoes (t : CheckedTx) (ref : Digest32) (q : Question) : Prop
  | answered (r : VersionedObject) (p : Post) (mem : r ∈ t.loaded.refs) (is : IsPost ref r p) (about : r.ref.objectId = q.post) (answer : Answer t p.claim q.asks)
  /-- Not answered in time: its post goes too, and nothing goes on as a post. -/
  | struck (r : VersionedObject) (p : Post) (mem : r ∈ t.loaded.inputs) (is : IsPost ref r p) (about : r.ref.objectId = q.post)
      (none_ : ∀ x ∈ t.loaded.outputs.zip t.body.proposedOutputs, ∀ y, conforms postsDatumTy (variantVal "Post" y) = true → decodeLedgerCbor x.1.datum ≠ .ok (variantVal "Post" y))
  | shown (asks : q.asks = .data)
  | late (over : q.backMs ≤ t.effectiveTimeMs)

/-- The transition writes a vault, under whatever guard, that goes by the post `id`. -/
def GoneBy (t : CheckedTx) (id : Digest32) : Prop :=
  ∃ x ∈ t.loaded.outputs.zip t.body.proposedOutputs, ∃ y w S, decodeLedgerCbor x.1.datum = .ok (variantVal "Vault" y) ∧ conforms checkedDatumTy (variantVal "Vault" y) = true ∧
    CheckedVault.Is w y ∧ w.tip = some S ∧ S.post = id

/-- Every way the post `id`, whose time runs from `since`, goes, or goes on. -/
inductive PostGoes (t : CheckedTx) (i : Nat) (ref id : Digest32) (p : Post) (since : Nat) : Prop
  /-- Its time is up: a vault goes by it, or whoever made it takes it back. -/
  | over (gone : Gone t i) (waited : since + p.terms.finalMs ≤ t.effectiveTimeMs)
  /-- Before that it is struck, and no vault goes by it. -/
  | struck (gone : Gone t i) (idle : ¬ GoneBy t id)
  /-- Or its steps are shown, and it goes on with the same claim. No vault goes by it then either. -/
  | shown (idle : ¬ GoneBy t id) (on : ∃ x ∈ t.loaded.outputs.zip t.body.proposedOutputs, x.2.identity = .successor i ∧ IsPost ref x.1 p)

/-- What a new post goes on from: the last state that stood, or what another post about this vault claims. -/
def Goes (t : CheckedTx) (ref : Digest32) (p : Post) (v : CheckedVault) : Prop :=
  (∃ s, v.tip = some s ∧ s.post = p.base ∧ s.root = p.claim.start ∧ s.clockMs = p.claim.startMs) ∨
  ∃ r ∈ t.loaded.refs, ∃ b, IsPost ref r b ∧ r.ref.objectId = p.base ∧ b.vault = p.vault ∧ b.claim.to = p.claim.start ∧ b.claim.toMs = p.claim.startMs

/-- What makes a post. Whether the vault it names is one, only the vault itself can tell. -/
def PostMade (t : CheckedTx) (ref : Digest32) (p : Post) : Prop :=
  (p.claim.count = 0 → (p.claim.start, p.claim.startMs) = (p.claim.to, p.claim.toMs)) ∧
  ∃ r ∈ t.loaded.refs, ∃ v, Reads r.datum "Vault" (CheckedVault.Is v) ∧ r.ref.objectId = p.vault ∧ v.away = p.away ∧ p.away.rules = p.claim.rules ∧ Goes t ref p v

/-- Every way a checked vault with the terms `v` changes. -/
inductive CheckedMoves (t : CheckedTx) (postsRef vault : Digest32) (v : CheckedVault) : CheckedVault → Prop
  /-- Once, its founder says where the other ledger starts. -/
  | begins (s : Tip) (new : v.tip = none) (from_ : s.post = CheckedProgram.noPost) (by_ : v.founder ∈ t.body.requiredSigners) :
      CheckedMoves t postsRef vault v { v with tip := some s }
  /-- A post stands: it goes on from the last that stood, and its time is up by the vault's own terms. -/
  | stands (r : VersionedObject) (p : Post) (s : Tip) (closing : Option Nat) (since : Nat) (from_ : PostSince postsRef r since) (terms : p.terms = v.terms)
      (waited : since + v.terms.finalMs ≤ t.effectiveTimeMs) (mem : r ∈ t.loaded.inputs) (is : IsPost postsRef r p) (about : p.vault = vault) (away : p.away = v.away)
      (last : v.tip = some s) (next : s.post = p.base) :
      CheckedMoves t postsRef vault v { v with closing := closing, tip := some ⟨p.claim.toMs, r.ref.objectId, p.claim.to, p.claim.throughMs⟩ }
  /-- The other ledger's next committee, by a handover of the one believed. The ledger and its rules stay. -/
  | follows (h : Handover) (says : HandsOver t.statements t.effectiveTimeMs vault v.away.trust v.away.era h) :
      CheckedMoves t postsRef vault v { v with away := { v.away with trust := h.to, era := v.away.era + 1 } }
  | closes (since : Nat) (isOpen : v.closing = none) : CheckedMoves t postsRef vault v { v with closing := some since }

/-- What the guard of a checked vault lets be made, as far as a vault is: new, with no state yet, or the next version of one. -/
def CheckedOpened (t : CheckedTx) (ref : Digest32) (q : ProposedObject) (v : CheckedVault) : Prop :=
  ((∀ j, q.identity ≠ .successor j) ∧ v.tip = none) ∨ Continues t ref q "Vault"

/-! ## Payouts -/

/-- `u`, the transition's one import, is of the ledger the vault checks, from the last state that stood. -/
def OfTip (t : CheckedTx) (place : PredicateTarget) (v : CheckedVault) (s : Tip) (u : ImportUse) : Prop :=
  ActsOn t place u ∧ u.carried.attestation.logId = v.away.log ∧ hashText u.carried.attestation.domainId = v.away.domain ∧
    u.carried.attestation.domainStateRoot = s.root ∧ u.carried.attestation.executedThroughMs = s.throughMs

/-- The outputs pay `amount` to whom an exit names: them, or the holder of the ticket consumed here. -/
def PaidTo (t : CheckedTx) (notesRef vault : Digest32) (v : CheckedVault) (amount : Nat) : Payee → Prop
  | .account who => amount ≤ paidOut t.loaded.outputs who v.terms.asset
  | .ticket id => ∃ i k, t.loaded.inputs = [i] ∧ i.ref.objectId = id ∧ Says notesRef i.ownership i.datum "Ticket" (Ticket.Is k) ∧ k.vault = vault ∧
      amount ≤ paidOut t.loaded.outputs k.holder v.terms.asset

/-- Closing began and has run out. -/
def CheckedVault.Closed (v : CheckedVault) (now : Nat) : Prop := ∃ c, v.closing = some c ∧ c + v.terms.closeMs ≤ now

/-- What a payout of `amount` from the vault `vault` rests on. All of it is in one state of the other ledger, the last that stood. -/
inductive CheckedBacked (t : CheckedTx) (notesRef ref vault : Digest32) (v : CheckedVault) (amount : Nat) (u : ImportUse) : Prop
  | exit (o : VersionedObject) (m : CheckedExit) (row : u.carried.row = .object o) (is : Says ref o.ownership o.datum "Exit" m.Is)
      (names : m.vault = vault ∧ m.claim = v.claim ∧ m.amount = amount) (paid : PaidTo t notesRef vault v amount m.to)
  | claim (closed : v.Closed t.effectiveTimeMs) (claimed : Claimed t v.claim amount u)
  /-- That state shows that the deposit was never taken up there. -/
  | deposit (closed : v.Closed t.effectiveTimeMs) (o : VersionedObject) (m : Deposit) (id : Digest32) (only_ : t.loaded.inputs = [o]) (is : Says ref o.ownership o.datum "Deposit" m.Is)
      (names : m.vault = vault ∧ m.amount = amount ∧ amount ≤ paidOut t.loaded.outputs m.payer v.terms.asset) (unused_ : u.carried.row = .unused v.claim id)
      (named : importId t.body.logId t.body.domainId (.object ⟨o.ref.objectId, 0⟩) = .ok id)

end ChronologLedger.Bridge
