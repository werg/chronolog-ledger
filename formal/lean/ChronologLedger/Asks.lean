import ChronologLedger.Shown
import ChronologLedger.Work

/-!
# Contracts below the money book (Spec 04 §2 and §6; `crates/book/src/ask.rs`)

A contract is a Chronolog batch program at `book/thing/<id>`. It reads and writes its own state
directly via Chronolog's host words, receives `Question` (`all`) and `Mine` (`each`) from the book,
and answers with `Said { once, takes, wants }` or refuses with `no:<number>`.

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

def askShape (signers : List PrincipalId) (a : Ask) : Prop :=
  a.input.size ≤ maxInputBytes ∧ a.lays ≤ maxOfAsk ∧ a.pays.length ≤ maxOfAsk ∧ a.reads.length ≤ maxOfAsk ∧ a.reads.Nodup ∧
  (∀ k ∈ a.reads, 0 < k.key.size ∧ k.key.size ≤ maxKeyBytes ∧ some k.at_ ≠ a.thing) ∧
  (∀ caps ∈ a.maxGives, caps.length ≤ maxOfAsk ∧ sortedIds (caps.map (·.of_)) ∧ ∀ c ∈ caps, c.max.val < 2^128) ∧
  ∀ fs ∈ a.forSigners, sortedIds fs ∧ ∀ s ∈ fs, s ∈ signers
instance (signers : List PrincipalId) (a : Ask) : Decidable (askShape signers a) := by unfold askShape; infer_instance

/-- How many rows an ask names. -/
def Ask.rows (a : Ask) : Nat := a.lays + a.pays.length + a.reads.length
/-- Each thing is asked once. -/
def checkAskShapes (d : Deal) : Result Unit :=
  require ((∀ a ∈ d.asks, askShape d.signers a) ∧ (d.asks.filterMap (·.thing)).Nodup ∧ (d.asks.map (·.rows)).sum ≤ maxAskedRows)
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

/-! ## Stage 3: things and cross-thing state reads -/

/-- State rows held by contracts (`book/thing/<id>`): keyed by `(thingId, key)`. -/
abbrev ThingState := List ((PrincipalId × ByteArray) × ByteArray)

structure Thing where
  id : PrincipalId
  ask : Ask
  /-- Cross-thing state rows read by the book (`ask.reads`), in that order. -/
  reads : List (StateKey × Option ByteArray)
  /-- Optional private blob matched against `ask.brings`. -/
  brings : Option ByteArray

def readThing (thingState : ThingState) (tx : Digest32) (x : (Ask × Option ByteArray) × Nat) : Result Thing :=
  let id := x.1.1.id tx x.2
  .ok ⟨id, x.1.1, x.1.1.reads.map fun k => (k, look thingState (k.at_, k.key)), x.1.2⟩

/-! ## Stage 4: what a contract is told (`Question` + `Mine`, Spec 04 §3) -/

/-- What all contracts asked in a deal are told alike (`Question`). What the entry is shown of other logs Chronolog's runner gives them itself, so here it is part of what
`Answers` stands for. -/
structure Told where
  tx : Digest32
  plan : Digest32
  atMs : Nat
  deal : Deal
  things : List Thing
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
  ("owner", .bytes (principalOf x.2.owner)), ("amount", amountBytes x.2.n), ("resourceId", .bytes (resourceOf x.2.what))]
def shownTake (t : Go) : CborVal := fields [("by", .bytes t.by_), ("to", t.to_.goes.encode), ("row", .uint t.row),
  ("laid", nullable Laying.encode t.laid), ("amount", amountBytes t.amount.val)]

/-- Shared `Question` broadcast from `book` to all contracts (`admitted.all`). -/
def Told.question (q : Told) : CborVal := fields [
  ("tx", .bytes q.tx), ("log", .bytes q.deal.logId), ("domain", .text q.deal.domainId), ("atMs", .uint q.atMs), ("plan", .bytes q.plan),
  ("asks", .array (q.things.map fun x => fields [("input", .bytes x.ask.input), ("thing", .bytes x.id), ("program", .bytes x.ask.program)])),
  ("rows", .array ((q.deal.sources.zip q.rows).map shownRow)),
  ("takes", .array (q.takes.map shownTake)), ("wants", .array (q.deal.wants.map (·.encode))),
  ("defined", .array (q.deal.definitions.map fun d => fields [("id", .bytes d.resourceId), ("definition", d.encode)])),
  ("statements", .array (q.statements.map fun (id, s) => fields [("id", .bytes id), ("core", encodeStatementCore s)]))]

/-- Per-contract `Mine` message handed from `book` to one contract (`admitted.each`). -/
def Told.mine (q : Told) (t : Thing) : CborVal := fields [
  ("me", .bytes t.id),
  ("begins", .bool t.ask.thing.isNone),
  ("reads", .array (t.reads.map fun (k, v) => fields [("at", .bytes k.at_), ("key", .bytes k.key), ("value", nullable .bytes v)])),
  ("brings", nullable .bytes t.brings),
  ("signers", byteStrings (askSigners q.deal t.ask))]

/-! ## What a contract answers (`Said`, Spec 04 §3) -/

/-- So much of a row goes to somebody, by the thing's word. -/
structure Gives where
  row : Nat
  amount : U256
  to_ : Goes
  laid : Option Laying
/-- What the thing must get from others in all. -/
structure Gets where
  of_ : ResourceId
  amount : U256
  form : Option Rows.Cond

/-- What a contract that says yes tells the book. What it keeps in its own topic it writes there itself. -/
structure Said where
  /-- The mark of what the entry carries out may lie with it. -/
  once : Bool
  takes : List Gives
  wants : List Gets

namespace Read
def gives (v : CborVal) : Result Gives := do
  let [r, n, t, l] ← record ["row", "amount", "to", "laid"] v | throw invalid
  return ⟨← u32 r, ← amount n, ← goes t, ← opt laying l⟩
def gets (v : CborVal) : Result Gets := do
  let [o, n, f] ← record ["of", "amount", "form"] v | throw invalid
  return ⟨← digest o, ← amount n, ← opt terms f⟩
def said (v : CborVal) : Result Said := do
  let [m, t, w] ← record ["once", "takes", "wants"] v | throw invalid
  return ⟨← flag m, ← list gives t, ← list gets w⟩
end Read

/-- Puts its question to a contract. Whatever is no answer refuses the transition. -/
def putQuestion (answers : Answers) (q : Told) (t : Thing) : Result Said := do
  let question ← recode "ask:no_answer" (encodeLedgerCbor q.question)
  let mine ← recode "ask:no_answer" (encodeLedgerCbor (q.mine t))
  let raw ← answers t.ask.program t.ask.fuel question mine
  require (raw.size ≤ maxAnswerBytes) "ask:no_answer"
  recode "ask:no_answer" (decodeAs Read.said raw)

def givesShape (t : Gives) : Prop := 0 < t.amount.val ∧ t.amount.val < 2^128 ∧
  (match t.to_ with | .one _ => True | .ask _ => False | .supply _ => t.laid = none) ∧
  ∀ l ∈ t.laid, isFixed l.terms ∧ (∀ f ∈ l.form, isFixed f) ∧ l.lanes = none ∧ ∀ st ∈ l.standing, standingShape st
instance (t : Gives) : Decidable (givesShape t) := by
  unfold givesShape
  have : Decidable (match t.to_ with | .one _ => True | .ask _ => False | .supply _ => t.laid = none) := by split <;> infer_instance
  infer_instance

/-- Whether a `Said` answer is well-formed, whatever the entry named. -/
def Said.formed (y : Said) : Prop :=
  y.takes.length ≤ maxTakes ∧ (∀ t ∈ y.takes, givesShape t) ∧ y.wants.length ≤ maxWants ∧
  ∀ w ∈ y.wants, 0 < w.amount.val ∧ w.amount.val < 2^128 ∧ ∀ f ∈ w.form, isFixed f
instance (y : Said) : Decidable y.formed := by unfold Said.formed; infer_instance

/-- What the answers are held against. -/
structure Allowed where
  ledger : Ledgered
  uses : Uses
  sources : List RowSource
  rows : Rows.State

/-- In whose name a thing takes: its own, or that of an asset it issues, for what it makes of that. -/
def heardBy (a : Allowed) (t : Thing) : Option SupplyOf → Result PrincipalId
  | none => .ok t.id
  | some y => mayMint a.ledger (· == t.id) y (assetPrincipal y.resourceId) >>= fun _ => .ok (assetPrincipal y.resourceId)
/-- Where it goes: to whom the ask named, unless it lays a row. -/
def heardTo (a : Allowed) (t : Thing) (what : Rows.Asset) (mints : Option SupplyOf) (x : Gives) : Result Dest := match x.to_ with
  | .one id => require (x.laid.isSome ∨ ∃ p ∈ t.ask.pays, assetOf p.of_ = what ∧ p.to_.getD t.id = id) "ask:beyond" >>= fun _ => .ok (.one id)
  | .supply y => do
    require (a.uses.how (.supply y.resourceId) = some .write ∧ mints = none) "ask:beyond"
    require (what = assetOf y.what) "supply:wrong_asset"
    .ok (.supply y)
  | .ask _ => .error "ask:no_answer"
/-- One take of ask `i`'s thing, which lays no more rows than the ask allowed. `x.2`: how many it laid before. -/
def hearTake (a : Allowed) (t : Thing) (i : Nat) (x : Gives × Nat) : Result Go := match a.rows[x.1.row]? with
  | none => .error "ask:beyond"
  | some row => do
    let mints := mintsOf a.sources x.1.row
    let by_ ← heardBy a t mints
    let to_ ← heardTo a t row.what mints x.1
    require (x.1.laid.isSome → x.2 < t.ask.lays) "ask:beyond"
    .ok { row := x.1.row, amount := x.1.amount, by_, to_, laid := x.1.laid, mints, place := laidPlace i x.2 }
/-- How many rows were laid before each. -/
def withLaid : Nat → List Gives → List (Gives × Nat)
  | _, [] => []
  | n, t :: ts => (t, n) :: withLaid (if t.laid.isSome then n + 1 else n) ts

/-- What a thing has answered, once it keeps to what the entry named. -/
structure Heard where
  thing : Thing
  said : Said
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

def hearThing (a : Allowed) (x : (Thing × Said) × Nat) : Result Heard := do
  let (t, y) := x.1
  require y.formed "ask:no_answer"
  let takes ← collect (hearTake a t x.2) (withLaid 0 y.takes)
  checkMaxGives a.rows t.ask.maxGives takes
  .ok ⟨t, y, takes⟩
def Heard.wants (h : Heard) : List RowWant := h.said.wants.map fun w => ⟨h.thing.id, w.of_, w.amount, w.form⟩

end ChronologLedger
