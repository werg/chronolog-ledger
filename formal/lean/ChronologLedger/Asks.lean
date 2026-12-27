import ChronologLedger.Shown
import ChronologLedger.Work

/-!
# Things and their programs (Spec 04; `ask.rs`)

A thing is an account whose word is its program's. An entry asks it, the program answers with what it lets go, what it must get and how its
state changes, and the kernel carries out all answers at once or none.

What a program says to a question is given here as a function of its name, the work it may take and the question's bytes (`Answers`). A program is
called by the hash of its bytes, and an engine runs it alone, without a clock and without anything beside the question; that it gives the same
answer everywhere is Chronolog's to see to. So everything proved about the kernel holds whatever programs there are.
-/

namespace ChronologLedger

/-- What the program with this name says to a question, if it says anything. -/
abbrev Answers := (program : Digest32) → (fuel : Nat) → (question : ByteArray) → Option ByteArray

def maxAsks : Nat := 16
def maxAskedRows : Nat := 64
def maxInputBytes : Nat := 16 * 1024
def maxKeyBytes : Nat := 64
def maxValueBytes : Nat := 4096
def maxProgramBytes : Nat := 256 * 1024
def maxAnswerBytes : Nat := 128 * 1024

/-- What a ledger takes in as a program: a WebAssembly module, which shows what it can do once it is asked. -/
def isProgram (raw : ByteArray) : Bool := raw.extract 0 4 == ⟨#[0, 0x61, 0x73, 0x6d]⟩ && raw.size ≤ maxProgramBytes

/-! ## Stage 1: shapes -/

/-- The signers visible to one ask: its explicit `forSigners` scope if present, otherwise all transaction signers. -/
def askSigners (b : IntentBody) (a : Ask) : List PrincipalId := a.forSigners.getD b.signers

/-- **Signature scope isolation (Spec 18 §6):** when an ask declares `forSigners = some ss` and `who ∉ ss`,
    `who` is never presented as a signer in the `Question` handed to that ask's contract. -/
theorem signature_scope_isolated {b : IntentBody} {a : Ask} {ss : List PrincipalId} {who : PrincipalId}
    (hscope : a.forSigners = some ss) (hnot : who ∉ ss) : who ∉ askSigners b a := by
  simpa [askSigners, hscope] using hnot

def askShape (signers : List PrincipalId) (a : Ask) : Prop :=
  a.input.size ≤ maxInputBytes ∧ a.lays ≤ maxOfAsk ∧ a.pays.length ≤ maxOfAsk ∧ a.reads.length ≤ maxOfAsk ∧ a.reads.Nodup ∧
  (∀ k ∈ a.reads, 0 < k.key.size ∧ k.key.size ≤ maxKeyBytes ∧ (k.at_.isSome → k.at_ ≠ a.thing)) ∧
  (∀ next ∈ a.nextLaws, a.thing.isSome ∧ a.laws ≠ some next) ∧
  (∀ own ∈ a.instead, a.thing.isSome ∧ a.laws = some (lawsId a.program own.rest)) ∧
  (∀ caps ∈ a.maxGives, caps.length ≤ maxOfAsk ∧ sortedIds (caps.map (·.of_)) ∧ ∀ c ∈ caps, c.max.val < 2^128) ∧
  ∀ fs ∈ a.forSigners, sortedIds fs ∧ ∀ s ∈ fs, s ∈ signers
instance (signers : List PrincipalId) (a : Ask) : Decidable (askShape signers a) := by unfold askShape; infer_instance
/-- Each thing is asked once. -/
def checkAskShapes (b : IntentBody) : Result Unit :=
  require ((∀ a ∈ b.asks, askShape b.signers a) ∧ (b.asks.filterMap (·.thing)).Nodup ∧ (b.asks.map (·.rows)).sum ≤ maxAskedRows)
    "ask:malformed"

/-! ## Stage 3: the things as they are -/

/-- What things have written, and under an empty key which program (32 bytes) and optional laws (64 bytes) each has. -/
abbrev Said := List ((PrincipalId × ByteArray) × ByteArray)
/-- Permanent admission records by `admitted/<hash(laws, module)>`. -/
abbrev AdmittedMap := List (Digest32 × AdmittedRecord)

def thingHeader (program : Digest32) (laws : Option Digest32) : ByteArray :=
  match laws with
  | none => program
  | some l => program ++ l

def requireAdmitted (admitted : AdmittedMap) (laws program : Digest32) : Result Unit :=
  match look admitted (admittedId laws program) with
  | none => .error "program:not_admitted"
  | some rec => require rec.convicted.isNone "program:convicted"

def requireConvicted (admitted : AdmittedMap) (laws program : Digest32) : Result Unit :=
  match look admitted (admittedId laws program) with
  | none => .error "program:not_admitted"
  | some rec => require rec.convicted.isSome "program:not_convicted"

structure Thing where
  id : PrincipalId
  ask : Ask
  /-- What stands under the rows it asked for, in that order. -/
  state : List (StateKey × Option ByteArray)
def checkThingMeta (said : Said) (a : Ask) : Result Unit := match a.thing with
  | none => .ok ()
  | some id => match look said (id, .empty) with
    | none => .error "ask:absent"
    | some raw => do
      require (raw.extract 0 32 = a.own) "ask:other_program"
      require ((if raw.size == 64 then some (raw.extract 32 64) else none) = a.laws) "ask:other_laws"

def checkThingLaws (admitted : AdmittedMap) (a : Ask) : Result Unit := match a.laws with
  | none => .ok ()
  | some l => match a.instead with
    | none => requireAdmitted admitted l a.program
    | some own => requireConvicted admitted l own.program

/-- What the rules see to with what was let in under which laws. None: the book goes by itself (`strike`), and nobody looks. -/
def byRules (admitted : Option AdmittedMap) (check : AdmittedMap → Result Unit) : Result Unit := match admitted with
  | none => .ok ()
  | some m => check m

/-- That a thing is there and has the program (and laws) its asker agreed to, or that its own was convicted and the way out answers that its laws name. One that begins here has whatever they say. -/
def checkThing (said : Said) (admitted : Option AdmittedMap) (a : Ask) : Result Unit := do
  checkThingMeta said a
  byRules admitted (checkThingLaws · a)
def readThing (said : Said) (admitted : Option AdmittedMap) (tx : Digest32) (x : Ask × Nat) : Result Thing := do
  checkThing said admitted x.1
  let id := x.1.id tx x.2
  .ok ⟨id, x.1, x.1.reads.map fun k => (k, look said (k.at_.getD id, k.key))⟩

/-! ## Stage 4: what a program is told -/

/-- What all things that are asked are told alike. -/
structure Told where
  tx : Digest32
  plan : Digest32
  atMs : Nat
  body : IntentBody
  things : List Thing
  rows : Rows.State
  /-- What the signers let go. -/
  takes : List Go
  shown : List ShownPart
  statements : List (Digest32 × StatementCore)
def Dest.goes : Dest → Goes
  | .one p => .one p
  | .supply x => .supply x
/-- A row as programs see it: with its terms, if it was laid. -/
def shownRow (x : RowSource × Rows.Row) : CborVal := fields [
  ("laid", match x.1 with | .row _ => (Laying.mk x.2.toCond x.2.form none x.2.standing).encode | _ => .null),
  ("owner", .bytes (principalOf x.2.owner)), ("amount", amountBytes x.2.n), ("resourceId", .bytes (resourceOf x.2.what))]
def shownTake (t : Go) : CborVal := fields [("by", .bytes t.by_), ("to", t.to_.goes.encode), ("row", .uint t.row),
  ("laid", nullable Laying.encode t.laid), ("amount", amountBytes t.amount.val)]
/-- The question to one thing. It is the same for every thing that is asked, but for `me` and `state`. -/
def Told.question (q : Told) (t : Thing) : CborVal := fields [
  ("me", .bytes t.id), ("tx", .bytes q.tx), ("log", .bytes q.body.logId), ("domain", .text q.body.domainId), ("atMs", .uint q.atMs), ("plan", .bytes q.plan),
  ("asks", .array (q.things.map fun x => fields [("input", .bytes x.ask.input), ("thing", .bytes x.id), ("program", .bytes x.ask.program)])),
  ("rows", .array ((q.body.sources.zip q.rows).map shownRow)),
  ("state", .array (t.state.map fun (k, v) => fields [("at", nullable .bytes k.at_), ("key", .bytes k.key), ("value", nullable .bytes v)])),
  ("takes", .array (q.takes.map shownTake)), ("wants", .array (q.body.wants.map (·.encode))),
  ("defined", .array (q.body.definitions.map fun d => fields [("id", .bytes d.resourceId), ("definition", d.encode)])),
  ("shown", .array (q.shown.map (·.encode))), ("signers", byteStrings (askSigners q.body t.ask)),
  ("statements", .array (q.statements.map fun (id, s) => fields [("id", .bytes id), ("core", encodeStatementCore s)]))]

/-! ## What it answers -/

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
/-- A row of its state by the place among those it asked for, and what stands there from now on. -/
structure Puts where
  at_ : Nat
  value : Option ByteArray
structure Yes where
  /-- The mark of what the entry carries out may lie with it. -/
  once : Bool
  /-- It is no thing any more. -/
  over : Bool
  state : List Puts
  takes : List Gives
  wants : List Gets
  /-- The program it has from now on, which the entry brings. -/
  becomes : Option Digest32
  /-- The laws it is under from now on, which the ask names. -/
  laws : Option Digest32
inductive Answer where
  /-- The number is the program's own. -/
  | no (number : Nat)
  | yes (y : Yes)

namespace Read
def gives (v : CborVal) : Result Gives := do
  let [r, n, t, l] ← record ["row", "amount", "to", "laid"] v | throw invalid
  return ⟨← u32 r, ← amount n, ← goes t, ← opt laying l⟩
def gets (v : CborVal) : Result Gets := do
  let [o, n, f] ← record ["of", "amount", "form"] v | throw invalid
  return ⟨← digest o, ← amount n, ← opt terms f⟩
def puts (v : CborVal) : Result Puts := do
  let [a, x] ← record ["at", "value"] v | throw invalid
  return ⟨← u32 a, ← opt bytes x⟩
def answer (v : CborVal) : Result Answer := do
  match ← kind v with
  | "no" =>
    let [_, n] ← record ["kind", "number"] v | throw invalid
    return .no (← u32 n)
  | "yes" =>
    let [_, m, o, s, t, w, b, l] ← record ["kind", "once", "over", "state", "takes", "wants", "becomes", "laws"] v | throw invalid
    return .yes ⟨← flag m, ← flag o, ← list puts s, ← list gives t, ← list gets w, ← opt digest b, ← opt digest l⟩
  | _ => throw invalid
end Read

/-- Puts its question to a thing. Whatever is no answer refuses the transition. -/
def putQuestion (answers : Answers) (q : Told) (t : Thing) : Result Answer := do
  let question ← recode "ask:no_answer" (encodeLedgerCbor (q.question t))
  match answers t.ask.program t.ask.fuel question with
  | none => throw "ask:no_answer"
  | some raw => do
    require (raw.size ≤ maxAnswerBytes) "ask:no_answer"
    recode "ask:no_answer" (decodeAs Read.answer raw)

def givesShape (t : Gives) : Prop := 0 < t.amount.val ∧ t.amount.val < 2^128 ∧
  (match t.to_ with | .one _ => True | .ask _ => False | .supply _ => t.laid = none) ∧
  ∀ l ∈ t.laid, isFixed l.terms ∧ (∀ f ∈ l.form, isFixed f) ∧ l.lanes = none ∧ ∀ st ∈ l.standing, standingShape st
instance (t : Gives) : Decidable (givesShape t) := by
  unfold givesShape
  have : Decidable (match t.to_ with | .one _ => True | .ask _ => False | .supply _ => t.laid = none) := by split <;> infer_instance
  infer_instance
def rising : List Nat → Prop
  | a :: b :: rest => a < b ∧ rising (b :: rest)
  | _ => True
instance : (xs : List Nat) → Decidable (rising xs)
  | [] | [_] => isTrue trivial
  | a :: b :: rest => have := instDecidableRising (b :: rest); inferInstanceAs (Decidable (a < b ∧ rising (b :: rest)))
/-- Whether it is an answer at all, whatever the entry named. -/
def Yes.formed (y : Yes) : Prop :=
  (y.over = true → y.becomes = none ∧ y.laws = none) ∧ rising (y.state.map (·.at_)) ∧ (∀ p ∈ y.state, ∀ v ∈ p.value, 0 < v.size ∧ v.size ≤ maxValueBytes) ∧
  y.takes.length ≤ maxTakes ∧ (∀ t ∈ y.takes, givesShape t) ∧ y.wants.length ≤ maxWants ∧
  ∀ w ∈ y.wants, 0 < w.amount.val ∧ w.amount.val < 2^128 ∧ ∀ f ∈ w.form, isFixed f
instance (y : Yes) : Decidable y.formed := by unfold Yes.formed; infer_instance

/-- What the answers are held against. -/
structure Allowed where
  ledger : Ledgered
  uses : Uses
  sources : List RowSource
  rows : Rows.State
  /-- The programs the transition brings, by their names. -/
  brought : List Digest32
  /-- What was let in under which laws (`byRules`). -/
  admitted : Option AdmittedMap := some []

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
  said : Yes
  takes : List Go
/-- Which program and laws a thing has after its answer, if that says so or it begins here. -/
def afterAnswer (a : Ask) (y : Yes) : Option (Digest32 × Option Digest32) :=
  if a.thing.isNone ∨ y.becomes.isSome ∨ y.laws.isSome then some (y.becomes.getD a.own, y.laws.or a.laws) else none
/-- What a thing goes over to was let in under the laws that it is under then. -/
def checkBecomes (admitted : AdmittedMap) (a : Ask) (y : Yes) : Result Unit :=
  match y.laws.or a.laws with
  | some l => if y.becomes.isSome ∨ y.laws.isSome then requireAdmitted admitted l (y.becomes.getD a.own) else .ok ()
  | none => .ok ()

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

def hearThing (a : Allowed) (x : (Thing × Answer) × Nat) : Result Heard :=
  match x.1.2 with
  | .no n => .error ("ask:no(" ++ toString n ++ ")")
  | .yes y => do
    let t := x.1.1
    require y.formed "ask:no_answer"
    require ((∀ p ∈ y.state, (t.ask.reads[p.at_]?).any (·.at_.isNone) = true) ∧ (∀ id ∈ y.becomes, id ∈ a.brought) ∧ ∀ l ∈ y.laws, t.ask.nextLaws = some l) "ask:beyond"
    byRules a.admitted (checkBecomes · t.ask y)
    let takes ← collect (hearTake a t x.2) (withLaid 0 y.takes)
    checkMaxGives a.rows t.ask.maxGives takes
    .ok ⟨t, y, takes⟩
def Heard.wants (h : Heard) : List RowWant := h.said.wants.map fun w => ⟨h.thing.id, w.of_, w.amount, w.form⟩

/-! ## What it writes -/

def setSaid (said : Said) (k : PrincipalId × ByteArray) : Option ByteArray → Said
  | some v => put said k v
  | none => said.filter (·.1 ≠ k)
/-- Its program, if that is new or gone, then the rows it puts. -/
def Heard.write (h : Heard) (said : Said) : Said :=
  let id := h.thing.id
  let said := if h.said.over then setSaid said (id, .empty) none
    else match afterAnswer h.thing.ask h.said with
      | some (program, laws) => setSaid said (id, .empty) (some (thingHeader program laws))
      | none => said
  h.said.state.foldl (fun s p => match h.thing.ask.reads[p.at_]? with | some k => setSaid s (id, k.key) p.value | none => s) said

end ChronologLedger
