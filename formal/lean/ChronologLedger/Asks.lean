import ChronologLedger.Shown
import ChronologLedger.Work

/-!
# Contracts below the money book (Spec 04 §2 and §6; `crates/book/src/ask.rs`)

A contract is an account with a program, a Chronolog batch program at `book/state/<id>`. It reads and writes its own state
directly via Chronolog's host words, receives `Question` (`all`) and `Mine` (`each`) from the book,
and answers with `Word { gives, keeps, wants, agrees, relies }` or refuses with `no:<number>` (Spec 28 §13).

What a program says to a question is given here as a function of its name, the work it may take,
the shared `Question` bytes, and its per-contract `Mine` bytes (`Answers`). So everything proved
about the book holds whatever programs there are.
-/

namespace ChronologLedger

/-- What the contract with this name says to the book, asked `(fuel, question, mine)`, or the word with which it refuses: its own, such as `no:<number>`, or that of
Chronolog's runner, where no such program stands there or it came to no end. -/
abbrev Answers := (program : Digest32) → (fuel : Nat) → (question mine : ByteArray) → Result ByteArray

def maxAsks : Nat := 16
def maxAskedRows : Nat := 64
def maxInputBytes : Nat := 16 * 1024
def maxKeyBytes : Nat := 64
def maxValueBytes : Nat := 4096
def maxAnswerBytes : Nat := 64 * 1024

/-! ## Stage 1: shapes -/

/-- The signers visible to one ask: its explicit `forSigners` scope if present, otherwise all deal signers. -/
def askSigners (d : Deal) (a : Ask) : List PrincipalId := a.forSigners.getD d.signers

/-- **Signature scope isolation (Spec 18 §6):** when an ask declares `forSigners = some ss` and `who ∉ ss`,
    `who` is never presented as a signer in `Mine.signers` handed to that ask's contract. -/
theorem signature_scope_isolated {d : Deal} {a : Ask} {ss : List PrincipalId} {who : PrincipalId}
    (hscope : a.forSigners = some ss) (hnot : who ∉ ss) : who ∉ askSigners d a := by
  simpa [askSigners, hscope] using hnot

/-- Whether an ask that begins an account names it by what it begins with. -/
def beginsWell (a : Ask) : Prop := ∀ f ∈ a.first, f.input.size ≤ maxInputBytes ∧ accountId a.program f.salt f.input = a.at_
instance (a : Ask) : Decidable (beginsWell a) := by unfold beginsWell; infer_instance
def askShape (signers : List PrincipalId) (a : Ask) : Prop :=
  (∀ i ∈ a.input, i.size ≤ maxInputBytes) ∧ (a.input.isSome = true ∨ a.first.isSome = true) ∧ beginsWell a ∧ a.lays ≤ maxOfAsk ∧ a.pays.length ≤ maxOfAsk ∧ a.reads.length ≤ maxOfAsk ∧ a.reads.Nodup ∧
  (∀ k ∈ a.reads, 0 < k.key.size ∧ k.key.size ≤ maxKeyBytes ∧ k.at_ ≠ a.at_) ∧
  (∀ caps ∈ a.maxGives, caps.length ≤ maxOfAsk ∧ sortedIds (caps.map (·.of_)) ∧ ∀ c ∈ caps, c.max.val < 2^128) ∧
  ∀ fs ∈ a.forSigners, sortedIds fs ∧ ∀ s ∈ fs, s ∈ signers
instance (signers : List PrincipalId) (a : Ask) : Decidable (askShape signers a) := by unfold askShape; infer_instance

/-- How many rows an ask names. -/
def Ask.rows (a : Ask) : Nat := a.lays + a.pays.length + a.reads.length
/-- Each account is asked once. -/
def checkAskShapes (d : Deal) : Result Unit :=
  require ((∀ a ∈ d.asks, askShape d.signers a) ∧ (d.asks.map (·.at_)).Nodup ∧ (d.asks.map (·.rows)).sum ≤ maxAskedRows)
    "ask:malformed"

/-- Match private `brings` blobs against `ask.brings` SHA-256 hashes in ask order (`crates/book/src/ask.rs::resolve_brings`). -/
def resolveBrings : List Ask → List ByteArray → Result (List (Option ByteArray))
  | [], [] => .ok []
  | [], _ :: _ => .error "ask:malformed"
  | a :: as_, bs => match a.brings with
    | none => (resolveBrings as_ bs).map (none :: ·)
    | some expected => match bs with
      | [] => .error "ask:malformed"
      | b :: rest => do
        require (sha256 b = expected) "ask:malformed"
        (resolveBrings as_ rest).map (some b :: ·)

/-! ## Stage 3: contracts and the state they read of others -/

/-- State rows held by contracts (`book/state/<id>`): keyed by `(account, key)`. -/
abbrev States := List ((PrincipalId × ByteArray) × ByteArray)

structure Contract where
  id : PrincipalId
  ask : Ask
  /-- Rows of other accounts' state read by the book (`ask.reads`), in that order. -/
  reads : List (StateKey × Option ByteArray)
  /-- Optional private blob matched against `ask.brings`. -/
  brings : Option ByteArray

def readContract (states : States) (x : Ask × Option ByteArray) : Result Contract :=
  .ok ⟨x.1.at_, x.1, x.1.reads.map fun k => (k, look states (k.at_, k.key)), x.2⟩

/-! ## Stage 4: what a contract is told (`Question` + `Mine`, Spec 04 §3) -/

/-- What all contracts asked in a deal are told alike (`Question`). What the entry is shown of other logs Chronolog's runner gives them itself, so here it is part of what
`Answers` stands for. -/
structure Told where
  tx : Digest32
  plan : Digest32
  atMs : Nat
  deal : Deal
  contracts : List Contract
  rows : Rows.State
  /-- What the signers let go. -/
  takes : List Go
  statements : List (Digest32 × StatementCore)

def Dest.goes : Dest → Goes
  | .one p => .one p
  | .supply x => .supply x

/-- A row as contracts see it: with its terms, if it was laid. -/
def shownRow (x : RowSource × Rows.Row) : CborVal := fields [
  ("laid", match x.1 with | .row _ => (Laying.mk x.2.toCond x.2.form none x.2.standing).encode | _ => .null),
  ("owner", .bytes (principalOf x.2.owner)), ("resourceId", .bytes (resourceOf x.2.what))]
def shownTake (t : Go) : CborVal := fields [("by", .bytes t.by_), ("to", t.to_.goes.encode), ("row", .uint t.row),
  ("laid", nullable Laying.encode t.laid), ("owed", .bool t.owed), ("amount", amountBytes t.amount.val)]

/-- Shared `Question` broadcast from `book` to all contracts (`admitted.all`). -/
def Told.question (q : Told) : CborVal := fields [
  ("tx", .bytes q.tx), ("log", .bytes q.deal.logId), ("domain", .text q.deal.domainId), ("atMs", .uint q.atMs), ("plan", .bytes q.plan),
  ("asks", .array (q.contracts.map fun x => fields [("at", .bytes x.id), ("first", nullable Begins.encode x.ask.first), ("input", nullable .bytes x.ask.input),
    ("program", .bytes x.ask.program)])),
  ("rows", .array ((q.deal.sources.zip q.rows).map shownRow)),
  ("takes", .array (q.takes.map shownTake)), ("wants", .array (q.deal.wants.map (·.encode))),
  ("defined", .array (q.deal.definitions.map fun d => fields [("id", .bytes d.resourceId), ("definition", d.encode)])),
  ("statements", .array (q.statements.map fun (id, s) => fields [("id", .bytes id), ("core", encodeStatementCore s)]))]

/-- Per-contract `Mine` message handed from `book` to one contract (`admitted.each`). -/
def Told.mine (q : Told) (t : Contract) : CborVal := fields [
  ("me", .bytes t.id),
  ("reads", .array (t.reads.map fun (k, v) => fields [("at", .bytes k.at_), ("key", .bytes k.key), ("value", nullable .bytes v)])),
  ("brings", nullable .bytes t.brings),
  ("signers", byteStrings (askSigners q.deal t.ask))]

/-! ## What a contract answers (`Word`, Spec 28 §13) -/

/-- So much of a row goes to somebody, by the contract's word. -/
structure Gives where
  row : Nat
  amount : U256
  to_ : Goes
  laid : Option Laying
  /-- Whether it is theirs already. -/
  owed : Bool
/-- At least so much of this asset is left with the contract once the deal is through. -/
structure Keep where
  of_ : ResourceId
  amount : U256
/-- How far a word goes beyond its own account: nowhere, to the whole deal, or to what these accounts are asked here. -/
inductive Agrees where
  | no
  | deal
  | to (accounts : List PrincipalId)
  deriving DecidableEq
/-- Whether it is a yes to what `who` does here. -/
def Agrees.covers : Agrees → PrincipalId → Bool
  | .no, _ => false
  | .deal, _ => true
  | .to accounts, who => decide (who ∈ accounts)

/-- What a contract that says yes tells the book. What it keeps in its own topic it writes there itself. -/
structure Word where
  gives : List Gives
  keeps : List Keep
  wants : List RowWant
  agrees : Agrees
  /-- Whose agreement this word rests on. Each is asked before it. -/
  relies : List PrincipalId

namespace Read
def gives (v : CborVal) : Result Gives := do
  let [r, n, t, l, o] ← record ["row", "amount", "to", "laid", "owed"] v | throw invalid
  return ⟨← u32 r, ← amount n, ← goes t, ← opt laying l, ← flag o⟩
def keep (v : CborVal) : Result Keep := do
  let [o, n] ← record ["of", "amount"] v | throw invalid
  return ⟨← digest o, ← amount n⟩
def agrees (v : CborVal) : Result Agrees := do
  match ← kind v with
  | "no" =>
    let [_] ← record ["kind"] v | throw invalid
    return .no
  | "deal" =>
    let [_] ← record ["kind"] v | throw invalid
    return .deal
  | "to" =>
    let [_, a] ← record ["kind", "accounts"] v | throw invalid
    return .to (← list digest a)
  | _ => throw invalid
def word (v : CborVal) : Result Word := do
  let [g, k, w, a, r] ← record ["gives", "keeps", "wants", "agrees", "relies"] v | throw invalid
  return ⟨← list gives g, ← list keep k, ← list rowWant w, ← agrees a, ← list digest r⟩
end Read

/-- Puts its question to a contract. Whatever is no answer refuses the transition. -/
def putQuestion (answers : Answers) (q : Told) (t : Contract) : Result Word := do
  let question ← recode "ask:no_answer" (encodeLedgerCbor q.question)
  let mine ← recode "ask:no_answer" (encodeLedgerCbor (q.mine t))
  let raw ← answers t.ask.program t.ask.fuel question mine
  require (raw.size ≤ maxAnswerBytes) "ask:no_answer"
  recode "ask:no_answer" (decodeAs Read.word raw)

def givesShape (t : Gives) : Prop := 0 < t.amount.val ∧ t.amount.val < 2^128 ∧
  (match t.to_ with | .one _ => True | .supply _ => t.laid = none ∧ t.owed = false) ∧
  ∀ l ∈ t.laid, l.lanes = none ∧ ∀ st ∈ l.standing, standingShape st
instance (t : Gives) : Decidable (givesShape t) := by
  unfold givesShape
  have : Decidable (match t.to_ with | .one _ => True | .supply _ => t.laid = none ∧ t.owed = false) := by split <;> infer_instance
  infer_instance

/-- A list of accounts that a word names, as agreed to or as relied on: a set, no longer than there are others to ask. -/
def namedShape (ids : List PrincipalId) : Prop := ids.length ≤ maxAsks ∧ sortedIds ids
instance (ids : List PrincipalId) : Decidable (namedShape ids) := by unfold namedShape; infer_instance
def agreesShape : Agrees → Prop
  | .to accounts => namedShape accounts
  | _ => True
instance (a : Agrees) : Decidable (agreesShape a) := by unfold agreesShape; split <;> infer_instance

/-- Whether a `Word` is well-formed, whatever the entry named. -/
def Word.formed (y : Word) : Prop :=
  y.gives.length ≤ maxTakes ∧ (∀ t ∈ y.gives, givesShape t) ∧ y.wants.length ≤ maxWants ∧ (∀ w ∈ y.wants, wantShape w) ∧
  y.keeps.length ≤ maxWants ∧ (∀ k ∈ y.keeps, 0 < k.amount.val ∧ k.amount.val < 2^128) ∧ namedShape y.relies ∧ agreesShape y.agrees
instance (y : Word) : Decidable y.formed := by unfold Word.formed; infer_instance

/-- What the answers are held against. -/
structure Allowed where
  ledger : Ledgered
  uses : Uses
  sources : List RowSource
  rows : Rows.State
  /-- What each contract that was asked agrees to, in the order in which they were asked. -/
  agreed : List (PrincipalId × Agrees)

/-- Whether `who` is among those asked before and agrees to what `me` does here. -/
def agreedBefore (before : List (PrincipalId × Agrees)) (me who : PrincipalId) : Bool := before.any fun x => x.1 = who && x.2.covers me

/-- In whose name a contract takes: its own, or that of an asset it issues, for what it makes of that. -/
def heardBy (a : Allowed) (t : Contract) : Option SupplyOf → Result PrincipalId
  | none => .ok t.id
  | some y => mayMint a.ledger (· == t.id) y (assetPrincipal y.resourceId) >>= fun _ => .ok (assetPrincipal y.resourceId)
/-- Where it goes: to whom the ask named, unless it lays a row. -/
def heardTo (a : Allowed) (t : Contract) (what : Rows.Asset) (mints : Option SupplyOf) (x : Gives) : Result Dest := match x.to_ with
  | .one id => require (x.laid.isSome ∨ ∃ p ∈ t.ask.pays, assetOf p.of_ = what ∧ p.to_.getD t.id = id) "ask:beyond" >>= fun _ => .ok (.one id)
  | .supply y => do
    require (a.uses.how (.supply y.resourceId) = some .write ∧ mints = none) "ask:beyond"
    require (what = assetOf y.what) "supply:wrong_asset"
    .ok (.supply y)
/-- One take of ask `i`'s contract, which lays no more rows than the ask allowed. `x.2`: how many it laid before. -/
def hearTake (a : Allowed) (t : Contract) (i : Nat) (x : Gives × Nat) : Result Go := match a.rows[x.1.row]? with
  | none => .error "ask:beyond"
  | some row => do
    let mints := mintsOf a.sources x.1.row
    let by_ ← heardBy a t mints
    let to_ ← heardTo a t row.what mints x.1
    require (x.1.laid.isSome → x.2 < t.ask.lays) "ask:beyond"
    .ok { row := x.1.row, amount := x.1.amount, by_, to_, laid := x.1.laid, owed := x.1.owed, mints, place := laidPlace i x.2 }
/-- How many rows were laid before each. -/
def withLaid : Nat → List Gives → List (Gives × Nat)
  | _, [] => []
  | n, t :: ts => (t, n) :: withLaid (if t.laid.isSome then n + 1 else n) ts

/-- What a contract has answered, once it keeps to what the entry named. -/
structure Heard where
  contract : Contract
  said : Word
  takes : List Go

/-- Spend ceiling declared for asset `a` in `caps`, or `0` if unlisted (Spec 18 §6). -/
def capOf (caps : List GivesCap) (a : Rows.Asset) : Nat :=
  match caps.find? (fun c => assetOf c.of_ == a) with
  | some c => c.max.val
  | none => 0

/-- Total amount of asset `a` moved by an ask's takes `takes`. -/
def askMoved (rows : Rows.State) (takes : List Go) (a : Rows.Asset) : Nat :=
  (takes.map fun g => match rows[g.row]? with | some r => if r.what = a then g.amount.val else 0 | none => 0).sum

/-- Enforce an ask's optional per-asset spend ceiling `maxGives` (Spec 18 §6). -/
def checkMaxGives (rows : Rows.State) (maxGives : Option (List GivesCap)) (takes : List Go) : Result Unit :=
  match maxGives with
  | none => .ok ()
  | some caps =>
    require (∀ g ∈ takes, ∀ r ∈ rows[g.row]?, (caps.any fun c => decide (assetOf c.of_ = r.what)) = true ∧ askMoved rows takes r.what ≤ capOf caps r.what)
      "ask:exceeded_cap"

/-- **Ask spend ceiling (Spec 18 §6):** when an ask declares `maxGives = some caps` and its answer passes
    `checkMaxGives`, whatever the Wasm program returned, the total amount it moves of any asset `a` is `≤ capOf caps a`. -/
theorem ask_gives_bounded {rows : Rows.State} {caps : List GivesCap} {takes : List Go}
    (h : checkMaxGives rows (some caps) takes = .ok ()) (a : Rows.Asset) :
    askMoved rows takes a ≤ capOf caps a := by
  simp only [checkMaxGives, require_ok] at h
  by_cases hex : ∃ g ∈ takes, ∃ r ∈ rows[g.row]?, r.what = a
  · obtain ⟨g, hg, r, hr, rfl⟩ := hex
    exact (h g hg r hr).2
  · have sum_zero : ∀ {f : Go → Nat} {l : List Go}, (∀ x ∈ l, f x = 0) → (l.map f).sum = 0 := by
      intro f l
      induction l with
      | nil => intro _; rfl
      | cons g gs ih =>
        intro hz
        simp only [List.map_cons, List.sum_cons, hz g List.mem_cons_self, ih fun y hy => hz y (List.mem_cons_of_mem _ hy)]
    have hz : askMoved rows takes a = 0 := by
      unfold askMoved
      refine sum_zero fun g hg => ?_
      cases hr : rows[g.row]? with
      | none => rfl
      | some r =>
        simp only
        rw [ite_eq_right]
        intro heq
        exact hex ⟨g, hg, r, hr, heq⟩
    rw [hz]
    exact Nat.zero_le _

/-- One answer, held against what the entry named and what those asked before it agreed to. -/
def hearContract (a : Allowed) (x : (Contract × Word) × Nat) : Result Heard := do
  let (t, y) := x.1
  require y.formed "ask:no_answer"
  let takes ← collect (hearTake a t x.2) (withLaid 0 y.gives)
  checkMaxGives a.rows t.ask.maxGives takes
  -- What must be left is of an account that the deal takes from
  require (∀ k ∈ y.keeps, RowSource.balance (t.id, k.of_) ∈ a.sources) "ask:beyond"
  -- Whom it rests on was asked before it, and agrees
  require (∀ who ∈ y.relies, agreedBefore (a.agreed.take x.2) t.id who = true) "word:not_agreed"
  .ok ⟨t, y, takes⟩
def Heard.wants (h : Heard) : List RowWant := h.said.wants
def Heard.agrees (h : Heard) : PrincipalId × Agrees := (h.contract.id, h.said.agrees)

/-- What an answer that was heard relies on was asked before it, and agreed. -/
theorem relies_on_earlier {a : Allowed} {t : Contract} {y : Word} {i : Nat} {h : Heard} (ok : hearContract a ((t, y), i) = .ok h) :
    ∀ who ∈ y.relies, ∃ j < i, ∃ g, a.agreed[j]? = some (who, g) ∧ g.covers t.id = true := by
  intro who at_
  simp only [hearContract, bind_ok, require_ok] at ok
  obtain ⟨_, _, _, _, _, _, _, _, _, rely, _⟩ := ok
  have e := rely who at_
  simp only [agreedBefore, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨x, hx, rfl, c⟩ := e
  obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp hx
  rw [List.length_take] at hj
  refine ⟨j, by omega, x.2, ?_, c⟩
  rw [List.getElem_take] at ej
  rw [List.getElem?_eq_getElem (by omega), ej]

end ChronologLedger
