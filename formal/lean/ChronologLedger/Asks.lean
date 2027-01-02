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
def maxAsked : Nat := 64
def maxInputBytes : Nat := 16 * 1024
def maxKeyBytes : Nat := 64
def maxValueBytes : Nat := 18 * 1024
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
  (∀ i ∈ a.input, i.size ≤ maxInputBytes) ∧ (a.input.isSome = true ∨ a.first.isSome = true) ∧ beginsWell a ∧ a.pays.length ≤ maxOfAsk ∧ a.reads.length ≤ maxOfAsk ∧ a.reads.Nodup ∧
  (∀ k ∈ a.reads, 0 < k.key.size ∧ k.key.size ≤ maxKeyBytes ∧ k.at_ ≠ a.at_) ∧
  (∀ caps ∈ a.maxGives, caps.length ≤ maxOfAsk ∧ sortedIds (caps.map (·.of_)) ∧ ∀ c ∈ caps, c.max.val < 2^128) ∧
  ∀ fs ∈ a.forSigners, sortedIds fs ∧ ∀ s ∈ fs, s ∈ signers
instance (signers : List PrincipalId) (a : Ask) : Decidable (askShape signers a) := by unfold askShape; infer_instance

/-- How many rows of others an ask names. -/
def Ask.named (a : Ask) : Nat := a.pays.length + a.reads.length
/-- Each account is asked once. -/
def checkAskShapes (d : Deal) : Result Unit :=
  require ((∀ a ∈ d.asks, askShape d.signers a) ∧ (d.asks.map (·.at_)).Nodup ∧ (d.asks.map (·.named)).sum ≤ maxAsked)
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
`Answers` stands for. Nobody is told how much lies where the deal gives from: what a program says must not change when somebody pays in more. -/
structure Told where
  tx : Digest32
  plan : Digest32
  atMs : Nat
  deal : Deal
  contracts : List Contract
  statements : List (Digest32 × StatementCore)

/-- Shared `Question` broadcast from `book` to all contracts (`admitted.all`). -/
def Told.question (q : Told) : CborVal := fields [
  ("tx", .bytes q.tx), ("log", .bytes q.deal.logId), ("domain", .text q.deal.domainId), ("atMs", .uint q.atMs), ("plan", .bytes q.plan),
  ("asks", .array (q.contracts.map fun x => fields [("at", .bytes x.id), ("first", nullable Begins.encode x.ask.first), ("input", nullable .bytes x.ask.input),
    ("program", .bytes x.ask.program)])),
  ("from", .array (q.deal.sources.map (·.encode))),
  ("gives", .array (q.deal.gives.map (·.encode))), ("wants", .array (q.deal.wants.map (·.encode))),
  ("defined", .array (q.deal.definitions.map fun d => fields [("id", .bytes d.resourceId), ("definition", d.encode)])),
  ("statements", .array (q.statements.map fun (id, s) => fields [("id", .bytes id), ("core", encodeStatementCore s)]))]

/-- Per-contract `Mine` message handed from `book` to one contract (`admitted.each`). -/
def Told.mine (q : Told) (t : Contract) : CborVal := fields [
  ("me", .bytes t.id),
  ("reads", .array (t.reads.map fun (k, v) => fields [("at", .bytes k.at_), ("key", .bytes k.key), ("value", nullable .bytes v)])),
  ("brings", nullable .bytes t.brings),
  ("signers", byteStrings (askSigners q.deal t.ask))]

/-! ## What a contract answers (`Word`, Spec 28 §13) -/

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
  gives : List Give
  keeps : List Keep
  wants : List Want
  agrees : Agrees
  /-- Whose agreement this word rests on. Each is asked before it. -/
  relies : List PrincipalId

namespace Read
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
  return ⟨← list give g, ← list keep k, ← list want w, ← agrees a, ← list digest r⟩
end Read

/-- Puts its question to a contract. Whatever is no answer refuses the transition. -/
def putQuestion (answers : Answers) (q : Told) (t : Contract) : Result Word := do
  let question ← recode "ask:no_answer" (encodeLedgerCbor q.question)
  let mine ← recode "ask:no_answer" (encodeLedgerCbor (q.mine t))
  let raw ← answers t.ask.program t.ask.fuel question mine
  require (raw.size ≤ maxAnswerBytes) "ask:no_answer"
  recode "ask:no_answer" (decodeAs Read.word raw)

/-- Something, and what goes back to a supply is nobody's due. Out of which of the deal's it comes, is looked at when it is heard. -/
def wordGive (g : Give) : Prop := amountShape g.amount ∧ (g.owed = true → g.to_.supply? = none)
instance (g : Give) : Decidable (wordGive g) := by unfold wordGive; infer_instance

/-- A list of accounts that a word names, as agreed to or as relied on: a set, no longer than there are others to ask. -/
def namedShape (ids : List PrincipalId) : Prop := ids.length ≤ maxAsks ∧ sortedIds ids
instance (ids : List PrincipalId) : Decidable (namedShape ids) := by unfold namedShape; infer_instance
def agreesShape : Agrees → Prop
  | .to accounts => namedShape accounts
  | _ => True
instance (a : Agrees) : Decidable (agreesShape a) := by unfold agreesShape; split <;> infer_instance

/-- Whether a `Word` is well-formed, whatever the entry named. -/
def Word.formed (y : Word) : Prop :=
  y.gives.length ≤ maxGives ∧ (∀ g ∈ y.gives, wordGive g) ∧ y.wants.length ≤ maxWants ∧ (∀ w ∈ y.wants, amountShape w.amount) ∧
  y.keeps.length ≤ maxWants ∧ (∀ k ∈ y.keeps, amountShape k.amount) ∧ namedShape y.relies ∧ agreesShape y.agrees
instance (y : Word) : Decidable y.formed := by unfold Word.formed; infer_instance

/-- What the answers are held against. -/
structure Allowed where
  ledger : Ledgered
  uses : Uses
  sources : List Source
  lots : Strike.State
  /-- What each contract that was asked agrees to, in the order in which they were asked. -/
  agreed : List (PrincipalId × Agrees)

/-- Whether `who` is among those asked before and agrees to what `me` does here. -/
def agreedBefore (before : List (PrincipalId × Agrees)) (me who : PrincipalId) : Bool := before.any fun x => x.1 = who && x.2.covers me

/-- A contract gives out of its own account, or of what there isn't yet of an asset that it issues. -/
def heardFrom (a : Allowed) (t : Contract) : Source → Result Unit
  | .account k => require (k.1 = t.id) "ask:beyond"
  | .supply y => mayMint a.ledger (· == t.id) y (assetPrincipal y.resourceId)
/-- To whom the ask named, or back to a supply that the deal touches anyway. -/
def heardTo (a : Allowed) (t : Contract) (what : Strike.Asset) (from_ : Source) : To → Result Unit
  | .account p => require (∃ x ∈ t.ask.pays, assetOf x.of_ = what ∧ x.to_ = p) "ask:beyond"
  | .supply y => do
    require (a.uses.how (.supply y.resourceId) = some .write ∧ from_.supply? = none) "ask:beyond"
    let _ ← checkSupply a.ledger.definitions y
    require (what = assetOf y.what) "supply:wrong_asset"
/-- One give of a contract's. -/
def hearGive (a : Allowed) (t : Contract) (g : Give) : Result Unit := match a.sources[g.from_]?, a.lots[g.from_]? with
  | some x, some q => heardFrom a t x >>= fun _ => heardTo a t q.what x g.to_
  | _, _ => .error "ask:beyond"

/-- Spend ceiling declared for asset `a` in `caps`, or `0` if unlisted (Spec 18 §6). -/
def capOf (caps : List GivesCap) (a : Strike.Asset) : Nat :=
  match caps.find? (fun c => assetOf c.of_ == a) with
  | some c => c.max.val
  | none => 0

/-- Total amount of asset `a` that gives move. -/
def askMoved (lots : Strike.State) (gives : List Give) (a : Strike.Asset) : Nat :=
  (gives.map fun g => match lots[g.from_]? with | some q => if q.what = a then g.amount.val else 0 | none => 0).sum

/-- An ask's optional spend ceiling, at one give: what it and those before it move of its asset (Spec 18 §6). -/
def checkCap (lots : Strike.State) (maxGives : Option (List GivesCap)) (before : List Give) (g : Give) : Result Unit :=
  match maxGives with
  | none => .ok ()
  | some caps =>
    require (∀ q ∈ lots[g.from_]?, (caps.any fun c => decide (assetOf c.of_ = q.what)) = true ∧ askMoved lots (before ++ [g]) q.what ≤ capOf caps q.what)
      "ask:exceeded_cap"

/-- What a contract's gives come to, one after the other. `before`: those that have been heard. -/
def hearGives (a : Allowed) (t : Contract) : List Give → List Give → Result Unit
  | _, [] => .ok ()
  | before, g :: gs => do
    hearGive a t g
    checkCap a.lots t.ask.maxGives before g
    hearGives a t (before ++ [g]) gs

theorem hearGives_each {a : Allowed} {t : Contract} : ∀ {gs before : List Give}, hearGives a t before gs = .ok () → ∀ g ∈ gs, hearGive a t g = .ok ()
  | [], _, _, _, h => by cases h
  | x :: gs, before, ok, g, h => by
    simp only [hearGives, bind_ok] at ok
    obtain ⟨_, one, _, _, rest⟩ := ok
    rcases List.mem_cons.mp h with rfl | h
    · exact one
    · exact hearGives_each rest g h

/-- **Ask spend ceiling (Spec 18 §6):** when an ask declares `maxGives = some caps` and its gives are heard, whatever the Wasm program returned, the total amount
    it moves of any asset `a` is `≤ capOf caps a`. -/
theorem ask_gives_bounded {a : Allowed} {t : Contract} {caps : List GivesCap} {gs : List Give} (named : t.ask.maxGives = some caps)
    (h : hearGives a t [] gs = .ok ()) (of_ : Strike.Asset) : askMoved a.lots gs of_ ≤ capOf caps of_ := by
  have step : ∀ (rest before : List Give), hearGives a t before rest = .ok () → askMoved a.lots before of_ ≤ capOf caps of_ →
      askMoved a.lots (before ++ rest) of_ ≤ capOf caps of_ := by
    intro rest
    induction rest with
    | nil => intro before _ le; simpa using le
    | cons g rest ih =>
      intro before ok le
      simp only [hearGives, bind_ok] at ok
      obtain ⟨_, _, _, cap, more⟩ := ok
      have now : askMoved a.lots (before ++ [g]) of_ ≤ capOf caps of_ := by
        have one : askMoved a.lots (before ++ [g]) of_ = askMoved a.lots before of_ +
            (match a.lots[g.from_]? with | some q => if q.what = of_ then g.amount.val else 0 | none => 0) := by
          simp [askMoved]
        cases hq : a.lots[g.from_]? with
        | none => rw [one, hq]; simpa using le
        | some q =>
          by_cases same : q.what = of_
          · simp only [checkCap, named, require_ok] at cap
            exact same ▸ (cap q hq).2
          · rw [one, hq]; simpa [same] using le
      have := ih (before ++ [g]) more now
      simpa using this
  simpa using step gs [] h (by simp [askMoved])

/-- What a contract has answered, once it keeps to what the entry named. -/
structure Heard where
  contract : Contract
  said : Word

/-- One answer, held against what the entry named and what those asked before it agreed to. -/
def hearContract (a : Allowed) (x : (Contract × Word) × Nat) : Result Heard := do
  let (t, y) := x.1
  require y.formed "ask:no_answer"
  hearGives a t [] y.gives
  -- What must be left is of an account that the deal gives from
  require (∀ k ∈ y.keeps, Source.account (t.id, k.of_) ∈ a.sources) "ask:beyond"
  -- An ask that names the signers it hears, even none, hears no account either
  require (t.ask.forSigners = none ∨ y.relies = []) "word:not_agreed"
  -- Whom it rests on was asked before it, and agrees
  require (∀ who ∈ y.relies, agreedBefore (a.agreed.take x.2) t.id who = true) "word:not_agreed"
  .ok ⟨t, y⟩
def Heard.wants (h : Heard) : List Want := h.said.wants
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

/-- **A signature that is not for an ask is not for it by way of an account either:** where an ask names the signers it hears, its answer rests on nobody. -/
theorem named_signers_alone {a : Allowed} {t : Contract} {y : Word} {i : Nat} {h : Heard} (ok : hearContract a ((t, y), i) = .ok h)
    (named : t.ask.forSigners ≠ none) : y.relies = [] := by
  simp only [hearContract, bind_ok, require_ok] at ok
  obtain ⟨_, _, _, _, _, _, _, scope, _⟩ := ok
  exact scope.resolve_left named

end ChronologLedger
