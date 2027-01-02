import Checks.Trees

/-!
# The ledger's laws, applied (`rules` + `book` + `contracts`, Spec 11 §2)

A small ledger and four transactions, one after the other: Alice pays Bob and the gate and begins the gate, an
account with a program; more of the coin is made; the gate pays Bob and makes him a ticket; Bob defines an asset of his own with a signed statement
and destroys 3 coins. Every main theorem is applied to an example meeting all its hypotheses.
-/

open Lean
open ChronologLedger
namespace Checks

/-! ## People, and what they sign -/

def named (what : String) : Digest32 := sha256 what.toUTF8
def padded (size : Nat) (end_ : ByteArray) : ByteArray := ⟨Array.replicate (size - end_.size) 0⟩ ++ end_
def signed (who message : ByteArray) : ByteArray := padded 3309 (sha256 (who ++ message))
def verify : VerifySignature := fun who message signature => signature == signed who message
def whoIs (name : String) : PrincipalId := named name
def done {α : Type} [Inhabited α] : Result α → α
  | .ok a => a
  | .error _ => default

/-! ## What working out needs -/

def Works {α : Type} (x : Result α) : Prop := x.toBool = true
instance {α : Type} (x : Result α) : Decidable (Works x) := inferInstanceAs (Decidable (_ = true))
theorem works {α : Type} [Inhabited α] {x : Result α} (h : Works x) : x = .ok (done x) := by
  cases x with
  | ok a => rfl
  | error => cases h

deriving instance DecidableEq for Keep, Word, Contract
deriving instance DecidableEq for Heard
deriving instance Inhabited for LedgerState, Prepared, Loaded, Settled, Accepted
def accepted (o : Outcome) : Option Accepted := match o with
  | .accepted a => some a
  | .rejected .. => none
def ran (c : BatchContext) (s : LedgerState) (e : Entry) : Accepted := (accepted (transition c s e)).getD default
def Goes (c : BatchContext) (s : LedgerState) (e : Entry) : Prop := (accepted (transition c s e)).isSome = true
instance (c : BatchContext) (s : LedgerState) (e : Entry) : Decidable (Goes c s e) := inferInstanceAs (Decidable (_ = true))
theorem ran_ok {c : BatchContext} {s : LedgerState} {e : Entry} (h : Goes c s e) : transition c s e = .accepted (ran c s e) := by
  unfold Goes at h
  unfold ran
  cases eq : transition c s e with
  | accepted a => rfl
  | rejected => rw [eq] at h; cases h

theorem look_mem {κ α : Type} [DecidableEq κ] {l : List (κ × α)} {k : κ} {x : α} (h : look l k = some x) : (k, x) ∈ l := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  have : y.1 = k := by simpa using List.find?_some hy
  exact this ▸ List.mem_of_find?_eq_some hy

def things (s : LedgerState) : List SupplyOf := s.definitions.flatMap fun d =>
  if d.fungible then [⟨d.resourceId, none⟩] else s.marks.filterMap fun
    | ((.supply r, .unit u), _) => if r = d.resourceId then some ⟨r, some u⟩ else none
    | _ => none
theorem known_listed {s : LedgerState} {y : SupplyOf} (h : s.known y) : y ∈ things s := by
  obtain ⟨⟨d, hd, id, kind⟩, marks⟩ := h
  obtain ⟨r, u⟩ := y
  refine List.mem_flatMap.mpr ⟨d, hd, ?_⟩
  cases u with
  | none => simp only [Option.isNone_none] at kind; simp only [kind, ↓reduceIte, List.mem_singleton]; exact congrArg (fun r => SupplyOf.mk r none) id.symm
  | some u =>
    simp only [Option.isNone_some] at kind
    simp only [kind, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (marks u rfl)
    exact List.mem_filterMap.mpr ⟨((.supply r, .unit u), m), look_mem hm, by simp only [show r = d.resourceId from id.symm, ↓reduceIte]⟩

abbrev OneName (xs : List SupplyOf) : Prop := ∀ x ∈ xs, ∀ y ∈ xs, assetOf x.what = assetOf y.what → x = y
theorem OneName.apart {s : LedgerState} (h : OneName (things s)) : Apart s := fun x y hx hy => h x (known_listed hx) y (known_listed hy)

def destroyed (a : Accepted) : List SupplyOf := a.settled.gives.filterMap fun g => match g.to_ with
  | .supply x => some x
  | .account _ => none

abbrev Clear (a : Accepted) : Prop := OneName (things a.next ++ destroyed a)

theorem Clear.apart {s : LedgerState} {tx : BookTx} {a : Accepted} (h : Clear a) : NoCollision s tx a := by
  refine ⟨fun x y hx hy => ?_⟩
  have mem : ∀ z, (a.next.known z ∨ ∃ g ∈ a.settled.gives, g.to_ = .supply z) → z ∈ things a.next ++ destroyed a := fun z hz =>
    List.mem_append.mpr (hz.imp known_listed fun ⟨g, hg, e⟩ => List.mem_filterMap.mpr ⟨g, hg, by rw [e]⟩)
  exact h x (mem x hx) y (mem y hy)

abbrev Script := List (BatchContext × Entry)
def steps : LedgerState → Script → List Step
  | _, [] => []
  | s, (c, e) :: rest =>
    let a := ran c s e
    ⟨c, e.toBookTx a.prepared.ownDigest, a⟩ :: steps a.next rest
def after_ : LedgerState → Script → LedgerState
  | s, [] => s
  | s, (c, e) :: rest => after_ (ran c s e).next rest

def Plays : LedgerState → Script → Prop
  | _, [] => True
  | s, (c, e) :: rest => Goes c s e ∧ Clear (ran c s e) ∧ Plays (ran c s e).next rest
instance decidePlays : (s : LedgerState) → (xs : Script) → Decidable (Plays s xs)
  | _, [] => isTrue trivial
  | s, (c, e) :: rest => have := decidePlays (ran c s e).next rest; inferInstanceAs (Decidable (_ ∧ _ ∧ _))
theorem Plays.run : ∀ {xs : Script} {s : LedgerState}, Plays s xs → Run s (steps s xs) (after_ s xs)
  | [], s, _ => .nil s
  | (_, _) :: _, _, ⟨goes, clear, rest⟩ => .step (ran_ok goes) clear.apart rest.run

/-! ## The ledger -/

def place : Digest32 := named "log"
def number_ (n : Nat) : ByteArray := done (encodeLedgerCbor (.uint n))
def many (n : Nat) (small : n < 2 ^ 256 := by decide) : U256 := ⟨n, small⟩

def obeys : ByteArray := ⟨#[0, 0x61, 0x73, 0x6d]⟩ ++ "obeys".toUTF8
def field (name : String) : CborVal → Option CborVal
  | .map kvs => (kvs.find? fun | (.text k, _) => k == name | _ => false).map (·.2)
  | _ => none
def bytesAt (name : String) (v : CborVal) : Option ByteArray := match field name v with
  | some (.bytes b) => some b
  | _ => none
def answers : Answers := fun program _ question mine =>
  let told : Option ByteArray := do
    guard (program = programName obeys)
    let q ← (decodeLedgerCbor question).toOption
    let m ← (decodeLedgerCbor mine).toOption
    let .array asks ← field "asks" q | none
    bytesAt "input" (← asks.find? fun x => bytesAt "at" x == bytesAt "me" m)
  told.elim (.error "program:other") .ok

def yes (gives : List Give) (keeps : List Keep := []) : ByteArray := done <| encodeLedgerCbor <|
  fields [("gives", .array (gives.map Give.encode)), ("keeps", .array (keeps.map fun k => fields [("of", .bytes k.of_), ("amount", amountBytes k.amount.val)])),
    ("wants", .array []), ("agrees", fields [("kind", .text "no")]), ("relies", .array [])]

def asset (name : String) (fungible : Bool) (issuer : PrincipalId) (by_ : MintedBy) (most : Option U256) : ResourceDescriptor := {
  fungible, originLogId := place, originDomainId := "ledger", issuerPrincipalId := issuer, salt := named name, displayDecimals := 0, mintedBy := by_,
  maxSupply := most, metadataDigest := named "about" }
/-- The gate issues the tickets before it has begun: its id says which program it will be. -/
def gateBegins : Begins := ⟨named "gate", .empty⟩
def gate : PrincipalId := accountId (programName obeys) gateBegins.salt gateBegins.input
def coin := asset "coin" true (whoIs "alice") .issuer (some (many 200))
def token := asset "token" true (whoIs "alice") .nobody none
def ticket := asset "ticket" false gate .issuer none

def start : Genesis := {
  logId := place, domainId := "ledger", resources := [coin, token, ticket]
  accounts := [⟨whoIs "alice", ⟨coin.resourceId, none⟩, many 100⟩, ⟨whoIs "bob", ⟨token.resourceId, none⟩, many 7⟩, ⟨whoIs "bob", ⟨ticket.resourceId, some (named "seat 1")⟩, many 1⟩] }
def first : LedgerState := done (genesisState start)
applies genesis_sound by fun (h : Works (genesisState start)) (n : OneName (things first)) => genesis_sound (works h) n.apart

/-! ## Four transactions -/

def forGood (what : String) : Digest32 := ⟨Array.replicate 4 255⟩ ++ (named what).extract 0 28
def until_ (n : Nat) (what : String) : Digest32 := uint32be n ++ (named what).extract 0 28
def dealOf (who what : String) : Deal := { logId := place, domainId := "ledger", once := ⟨whoIs who, forGood what⟩, signers := [whoIs who] }
def signedEntry (who : String) (d : Deal) (own : Own := {}) : Entry :=
  let oh := done (ownHash own)
  ⟨d, own, [some (signed (whoIs who) (sigPayload d.logId d.domainId (done (txId d oh))))], [], 50000⟩
def context (atMs : Nat) : BatchContext := {
  effectiveTimeMs := atMs, maxFuel := 200000, verify, answers, commits := StateTree.commitment limits, bookBytes := 3000, entryBytes := 6500 }
/-- The same where one contract is asked. -/
def asking (atMs : Nat) : BatchContext := { context atMs with needs := [[]] }

/-- Alice pays Bob and the gate, and begins the gate. -/
def pays : Entry := signedEntry "alice" { dealOf "alice" "pays" with
  sources := [.account (whoIs "alice", coin.resourceId)]
  gives := [⟨.account (whoIs "bob"), 0, false, many 30⟩, ⟨.account gate, 0, false, many 10⟩]
  asks := [{ at_ := gate, first := some gateBegins, program := programName obeys, input := some (yes []), fuel := 50 }] }
def paysIn := asking 1000

/-- More coin, for the gate. It can be tried until minute 10. -/
def makes : Entry := signedEntry "alice" { dealOf "alice" "makes" with
  once := ⟨whoIs "alice", until_ 10 "makes"⟩, validUntilMs := some 600000
  sources := [.supply ⟨coin.resourceId, none⟩]
  gives := [⟨.account gate, 0, false, many 12⟩] }
def makesIn := context 2000

/-- Bob asks the gate, which gives him some of what it has, keeps a coin and makes him a ticket. -/
def seat : SupplyOf := ⟨ticket.resourceId, some (named "seat 2")⟩
def draws : Entry := signedEntry "bob" { dealOf "bob" "draws" with
  sources := [.account (gate, coin.resourceId), .supply seat]
  asks := [{ at_ := gate, program := programName obeys, fuel := 50
             input := some <| yes [⟨.account (whoIs "bob"), 0, false, many 5⟩, ⟨.account (whoIs "bob"), 1, false, many 1⟩] [⟨coin.resourceId, many 1⟩]
             pays := [⟨coin.resourceId, whoIs "bob"⟩, ⟨seat.what, whoIs "bob"⟩] }] }
def drawsIn := asking 3000

/-- Bob relies on what Carol said, defines an asset of his own with 6 of it, and destroys 3 coins. -/
def pebble := asset "pebble" true (whoIs "bob") .nobody none
def told_ : StatementCore := { logId := place, domainId := "ledger", typeId := named "price", signers := [whoIs "carol"], payload := number_ 7 }
def toldAs : Digest32 := done (statementDigest told_)
def brings : Entry := signedEntry "bob" { dealOf "bob" "brings" with
  sources := [.account (whoIs "bob", coin.resourceId), .supply ⟨pebble.resourceId, none⟩]
  gives := [⟨.supply ⟨coin.resourceId, none⟩, 0, false, many 3⟩, ⟨.account (whoIs "bob"), 1, false, many 6⟩]
  definitions := [pebble], statements := [toldAs]
  asks := [{ at_ := gate, program := programName obeys, fuel := 50, input := some (yes []) }] }
def bringsIn : BatchContext := { asking 4000 with statements := [⟨told_, [signed (whoIs "carol") toldAs]⟩] }

def script : Script := [(paysIn, pays), (makesIn, makes), (drawsIn, draws), (bringsIn, brings)]
#guard script.foldl (fun (s, ok) (c, e) => ((ran c s e).next, ok && (transition c s e).code == "accepted")) (first, true) |>.2
def last := after_ first script

/-! ## The laws over the whole history -/

def at_ (i : Nat) : LedgerState := after_ first (script.take i)
def did (i : Nat) : Accepted := match script[i]? with
  | some (c, e) => ran c (at_ i) e
  | none => default

theorem sound_ (h : Works (genesisState start)) (n : OneName (things first)) : Good first := genesis_sound (works h) n.apart
abbrev Whole_ : Prop := Works (genesisState start) ∧ OneName (things first) ∧ Plays first script

applies good_run by fun h : Whole_ => good_run h.2.2.run.book (sound_ h.1 h.2.1)
applies run_conservation by fun h : Whole_ => run_conservation h.2.2.run.book (sound_ h.1 h.2.1) (only (assetOf coin.resourceId))
applies carried_out_once by fun h : Whole_ => carried_out_once h.2.2.run.book
applies marks_stay by fun (h : Plays (at_ 1) (script.drop 1)) (good : (Mark.once (forGood "pays")).half = none) => marks_stay h.run.book (.account (whoIs "alice")) good

def twice : Once := makes.deal.once
theorem timely_ {s : LedgerState} {ms : Nat} (h : ∀ x ∈ s.timed, x.2.period ≤ ms / 60000 / oncePeriod + 1) : Timely s ms := fun _ _ hx => h _ (look_mem hx)
instance decideForward : (ms : Nat) → (xs : List Step) → Decidable (Forward ms xs)
  | _, [] => isTrue trivial
  | _, x :: xs => have := decideForward x.context.effectiveTimeMs xs; inferInstanceAs (Decidable (_ ∧ _))
instance (s : LedgerState) (o : Once) : Decidable (s.done o) := inferInstance
applies once_until by fun (time : twice.until_ = some 10) (h : Plays (at_ 2) (script.drop 2)) (t : ∀ x ∈ (at_ 2).timed, x.2.period ≤ 2000 / 60000 / oncePeriod + 1)
  (f : Forward 2000 (steps (at_ 2) (script.drop 2))) (past : (at_ 2).done twice ∨ 10 * 60000 < 2000) => And.intro trivial (once_until time h.run.book (timely_ t) f past)

def codeOf : Outcome → Option (String × Nat × Nat)
  | .rejected e n fuel => some (e, n, fuel)
  | .accepted _ => none
theorem codeOf_ok {o : Outcome} {e : String} {n fuel : Nat} (h : codeOf o = some (e, n, fuel)) : o = .rejected e n fuel := by
  cases o <;> simp_all [codeOf]
def fuelled := (transition paysIn (at_ 1) pays).fuel
def rest := script.drop 1
abbrev Goes_on : Prop := Plays (at_ 1) rest ∧ (∀ x ∈ (at_ 1).timed, x.2.period ≤ paysIn.effectiveTimeMs / 60000 / oncePeriod + 1) ∧
  Forward paysIn.effectiveTimeMs (steps (at_ 1) rest) ∧ (∀ x ∈ steps (at_ 1) rest, x.context.effectiveTimeMs ≤ 9000) ∧ paysIn.effectiveTimeMs ≤ 9000
theorem Goes_on.later (h : Goes_on) : Later paysIn (at_ 1) (steps (at_ 1) rest) (after_ (at_ 1) rest) 9000 := ⟨h.1.run, timely_ h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
applies refused_for_good by fun (h : Goes_on) (r : codeOf (transition paysIn (at_ 1) pays) = some ("once:done", 1, fuelled)) (l : lasts "once:done" 1 = true) =>
  refused_for_good h.later (codeOf_ok r) l (did 0)
applies received_for_good by fun (h : Goes_on) (r : codeOf (receive paysIn (at_ 1) (named "nothing") (named "nothing") [] [] 0 true) = some (Read.invalid, 1, bytesCost paysIn.entryBytes))
  (l : lasts Read.invalid 1 = true) => received_for_good h.later (codeOf_ok r) l (did 0)

theorem governed_ (h : Works (genesisState start)) : Governed first := genesis_governed (works h)
applies governed_run by fun h : Whole_ => governed_run h.2.2.run.book (governed_ h.1)
applies fixed_in_run by fun (h : Whole_) (d : first.definition? token.resourceId = some token) (m : token.mintedBy = .nobody) => fixed_in_run h.2.2.run.book d m

/-! ## The laws on one step -/

theorem goodAt {i : Nat} (h : Whole_) (p : Plays first (script.take i)) : Good (at_ i) := good_run p.run.book (sound_ h.1 h.2.1)

def these : Digest32 := named "these rules"
def forThese : Entry := signedEntry "alice" pays.deal { rules := some these }
def underThese : BatchContext := { paysIn with rules := these }
applies only_these_rules by fun h : Goes underThese (at_ 0) forThese => only_these_rules (ran_ok h) rfl
#guard (transition paysIn (at_ 0) forThese).code == "intent:other_rules"
applies transition_stays_home by fun h : Goes paysIn (at_ 0) pays => transition_stays_home (carried (ran_ok h))

def forged : Entry := { pays with signatures := [some (signed (whoIs "bob") (named "x"))] }
#guard (transition paysIn first forged).stage == 2
applies refused_unchanged by fun h : ¬ Goes paysIn first forged => refused_unchanged _ _ _ fun a e => h (by unfold Goes; rw [e]; rfl)

-- Whoever wrote the entry leaves their place empty, and only they can; where others check the ledger, everybody signs
def byWriter : Entry := { pays with signatures := [none] }
def writtenBy (who : String) : BatchContext := { paysIn with author := some (whoIs who) }
#guard (transition (writtenBy "alice") first byWriter).code == "accepted"
#guard (transition (writtenBy "bob") first byWriter).code == "auth:not_signed"
#guard (transition (writtenBy "alice") first pays).code == "auth:signed_twice"
#guard (transition { writtenBy "alice" with home := some ⟨named "home", "ledger", none⟩ } first byWriter).code == "auth:not_signed"
applies signers_signed by fun (h : Goes (writtenBy "alice") first byWriter) (m : whoIs "alice" ∈ byWriter.deal.signers) => signers_signed (carried (ran_ok h)) _ m
-- Another money book is announced only where the rules name one
def announces : Entry := signedEntry "alice" pays.deal { book := true }
#guard (transition paysIn first announces).code == "book:stays"
#guard (transition { paysIn with bookFrom := some 9000 } first announces).code == "accepted"

/-- Checkable ledger: step evidence bound `9,300 * topics + 80 * fuel <= 512 KiB` (Spec 07 §7.2, Spec 03 §6). -/
def elsewhere : Home := ⟨named "home", "ledger", none⟩
def checkedThere : BatchContext := { makesIn with home := some elsewhere }
applies step_evidence_covers by step_evidence_covers (topics := 4) (levels := 256) (nameLen := 120) (rowBytes := 4000) (fuel := 100) (by decide) (by decide) (by decide)
applies accepted_step_evidence_within_cap by fun (h : Goes checkedThere (at_ 1) makes) => accepted_step_evidence_within_cap (ran_ok h) rfl

applies signers_signed by fun (h : Goes paysIn (at_ 0) pays) (m : whoIs "alice" ∈ pays.deal.signers) => signers_signed (carried (ran_ok h)) _ m
applies signers_signed by fun (h : Goes makesIn (at_ 1) makes) (m : whoIs "alice" ∈ makes.deal.signers) => signers_signed (carried (ran_ok h)) _ m

def fromAlice : AccountKey := (whoIs "alice", coin.resourceId)
def fromGate : AccountKey := (gate, coin.resourceId)
applies balance_falls_by_leave by fun (h : Goes paysIn (at_ 0) pays) (w : Whole_) (p : Plays first (script.take 0))
  (less : balanceOf (did 0).next.accounts fromAlice < balanceOf (at_ 0).accounts fromAlice) => balance_falls_by_leave (carried (ran_ok h)) (goodAt w p) less
applies balance_falls_by_leave by fun (h : Goes drawsIn (at_ 2) draws) (w : Whole_) (p : Plays first (script.take 2))
  (less : balanceOf (did 2).next.accounts fromGate < balanceOf (at_ 2).accounts fromGate) => balance_falls_by_leave (carried (ran_ok h)) (goodAt w p) less
applies accounts_exact by fun (h : Goes drawsIn (at_ 2) draws) (w : Whole_) (p : Plays first (script.take 2)) => accounts_exact (carried (ran_ok h)) (goodAt w p) fromGate

def signed_ (e : Entry) : List Review.Line := (Review.lines e.deal.sources e.deal.gives).getD []
def answered (i : Nat) (e : Entry) : List Review.Line := (Review.lines e.deal.sources ((did i).heard.flatMap (·.said.gives))).getD []
#guard 0 < Review.leaves fromAlice (signed_ pays)
#guard 0 < Review.leaves fromGate (answered 2 draws)
applies Review.no_more_leaves by fun (h : Goes paysIn (at_ 0) pays) (w : Whole_) (p : Plays first (script.take 0))
  (l : Review.lines pays.deal.sources pays.deal.gives = some (signed_ pays)) (k : whoIs "alice" ∉ (did 0).loaded.contracts.map (·.id)) =>
  Review.no_more_leaves (carried (ran_ok h)) (goodAt w p) l k coin.resourceId
applies Review.just_what_was_shown by fun (h : Goes drawsIn (at_ 2) draws) (w : Whole_) (p : Plays first (script.take 2))
  (l : Review.lines draws.deal.sources draws.deal.gives = some (signed_ draws))
  (m : Review.lines draws.deal.sources ((did 2).heard.flatMap (·.said.gives)) = some (answered 2 draws)) =>
  Review.just_what_was_shown (carried (ran_ok h)) (goodAt w p) l m fromGate

def approved (i : Nat) (e : Entry) : Window.Yes := ⟨(did i).prepared.id, e.deal, (did i).prepared.ownDigest, signed_ e⟩
def alices : List Window.Yes := [approved 0 pays, approved 1 makes]
def played : List Step := steps first script
abbrev Kept (who : PrincipalId) (yes : List Window.Yes) (txs : List Step) : Prop :=
  (∀ v ∈ yes, Works (txId v.deal v.own) ∧ done (txId v.deal v.own) = v.id ∧ Review.lines v.deal.sources v.deal.gives = some v.lines) ∧
  (∀ x ∈ txs, agreedBy x.context x.tx.signatures (sigPayload x.tx.deal.logId x.tx.deal.domainId x.did.prepared.id) who →
    ∃ v ∈ yes, v.id = x.did.prepared.id) ∧
  (∀ x ∈ txs, ∀ v ∈ yes, v.id = x.did.prepared.id → v.deal = x.tx.deal) ∧ ∀ x ∈ txs, who ∉ x.did.loaded.contracts.map (·.id)
theorem Kept.only {who : PrincipalId} {yes : List Window.Yes} {txs : List Step} (h : Kept who yes txs) : Window.OnlyWindow who yes txs :=
  ⟨fun v m => ⟨(h.1 v m).2.1 ▸ works (h.1 v m).1, (h.1 v m).2.2⟩, h.2.1, h.2.2.1, h.2.2.2⟩
#guard 0 < (alices.map fun v => Review.leaves fromAlice v.lines).sum
#guard ¬ Kept (whoIs "alice") [approved 0 pays] played
applies Window.never_more_than_shown by fun (h : Whole_) (t : ∀ x ∈ first.timed, x.2.period ≤ 0 / 60000 / oncePeriod + 1) (f : Forward 0 played) (k : Kept (whoIs "alice") alices played) =>
  Window.never_more_than_shown coin.resourceId h.2.2.run.book (sound_ h.1 h.2.1) (timely_ t) f k.only

/-- `never_more_than_said` for what a program's account gives: Bob says yes to drawing from the gate, which gives by its program's answer. -/
abbrev Said_ (who : PrincipalId) (k : AccountKey) (yes : List Window.Yes) (txs : List Step) : Prop :=
  ∀ x ∈ txs, who ∈ x.tx.deal.signers → 0 < Window.took x k → ∃ v ∈ yes, v.id = x.did.prepared.id ∧ v.deal = x.tx.deal ∧ Window.took x k ≤ Review.leaves k v.lines
def bobs : List Window.Yes := [{ approved 2 draws with lines := answered 2 draws }]
#guard ¬ Said_ (whoIs "bob") fromGate [] played
applies Window.never_more_than_said by fun (h : Whole_) (t : ∀ x ∈ first.timed, x.2.period ≤ 0 / 60000 / oncePeriod + 1) (f : Forward 0 played) (k : Said_ (whoIs "bob") fromGate bobs played) =>
  Window.never_more_than_said (theirs := fun x => whoIs "bob" ∈ x.tx.deal.signers) (k := fromGate) (id := Window.Yes.id) (deal := Window.Yes.deal)
    (most := fun v => Review.leaves fromGate v.lines) (yes := bobs) h.2.2.run.book (sound_ h.1 h.2.1) (timely_ t) f ⟨k⟩

def lots : Strike.State := (did 2).loaded.lots
def nothingGiven : Give := ⟨.account .empty, 9, false, many 0⟩
def giveOf (i n : Nat) : Give := (did i).settled.gives.getD n nothingGiven
applies deal_is_ok by fun h : Works (deal lots [] (did 2).settled.gives) => deal_is_ok (works h)
applies state_conservation by fun (h : Goes drawsIn (at_ 2) draws) (w : Whole_) (p : Plays first (script.take 2)) => state_conservation (goodAt w p) (carried_deals (carried (ran_ok h))) (only (assetOf coin.resourceId))
applies gives_by_leave by fun (h : Goes paysIn (at_ 0) pays) (g : giveOf 0 1 ∈ (did 0).settled.gives) (f : pays.deal.sources[(giveOf 0 1).from_]? = some (.account fromAlice)) =>
  gives_by_leave (carried (ran_ok h)) g f
applies gives_by_leave by fun (h : Goes drawsIn (at_ 2) draws) (g : giveOf 2 0 ∈ (did 2).settled.gives) (f : draws.deal.sources[(giveOf 2 0).from_]? = some (.account fromGate)) =>
  gives_by_leave (carried (ran_ok h)) g f
applies Review.nothing_hidden by fun (l : Review.lines draws.deal.sources (did 2).settled.gives = some (signed_ draws ++ answered 2 draws)) (g : giveOf 2 0 ∈ (did 2).settled.gives)
  (f : draws.deal.sources[(giveOf 2 0).from_]? = some (.account fromGate)) (n : (giveOf 2 0).to_ ≠ .account fromGate.1) =>
  Review.nothing_hidden (tx := draws.toBookTx (did 2).prepared.ownDigest) l g f n
applies made_by_leave by fun (h : Goes makesIn (at_ 1) makes) (g : giveOf 1 0 ∈ (did 1).settled.gives) (f : makes.deal.sources[(giveOf 1 0).from_]? = some (.supply ⟨coin.resourceId, none⟩)) => made_by_leave (carried (ran_ok h)) g f
applies made_by_leave by fun (h : Goes drawsIn (at_ 2) draws) (g : giveOf 2 1 ∈ (did 2).settled.gives) (f : draws.deal.sources[(giveOf 2 1).from_]? = some (.supply seat)) => made_by_leave (carried (ran_ok h)) g f
applies issuer_decides_supply by fun (h : Goes makesIn (at_ 1) makes) (m : ((at_ 1).supplyRecord coin.resourceId).totalMinted < ((did 1).next.supplyRecord coin.resourceId).totalMinted) =>
  issuer_decides_supply (carried (ran_ok h)) m
applies supply_moved by fun (h : Goes bringsIn (at_ 3) brings) (w : Whole_) (p : Plays first (script.take 3)) (m : (did 3).next.supplyRecord coin.resourceId ≠ (at_ 3).supplyRecord coin.resourceId) =>
  supply_moved (carried (ran_ok h)) (goodAt w p) m
applies definition_stays by fun (h : Goes makesIn (at_ 1) makes) (d : (at_ 1).definition? coin.resourceId = some coin) => definition_stays (carried (ran_ok h)) d
applies once_by_leave by fun h : Goes drawsIn (at_ 2) draws => And.intro trivial (once_by_leave (carried (ran_ok h)))
applies no_circle by fun h : Goes drawsIn (at_ 2) draws => And.intro trivial (no_circle (ran_ok h))
applies kept_is_there by fun h : Goes drawsIn (at_ 2) draws => And.intro trivial (kept_is_there (ran_ok h))
applies issuer_decides_its_definition by fun (h : Goes bringsIn (at_ 3) brings) (d : pebble ∈ brings.deal.definitions) => issuer_decides_its_definition (ran_ok h) pebble d
applies defined_by_leave by fun (h : Goes bringsIn (at_ 3) brings) (d : pebble ∈ brings.deal.definitions) => defined_by_leave (carried (ran_ok h)) d

def nobodyHeard : Heard := ⟨⟨.empty, { at_ := .empty, program := .empty, input := none, fuel := 0 }, [], none⟩, ⟨[], [], [], .no, []⟩⟩
def heard_ (i : Nat) : Heard := (did i).heard.getD 0 nobodyHeard
applies answered_by_its_program by fun (h : Goes drawsIn (at_ 2) draws) (x : heard_ 2 ∈ (did 2).heard) => answered_by_its_program (carried (ran_ok h)) x
#guard (did 0).heard.length == 1 && (keptBy (did 2).heard).length == 1

/-! ## The book by itself, and `rules_only_refuse` -/

applies by_the_book by fun h : Goes drawsIn (at_ 2) draws => by_the_book (ran_ok h)
def hostileRules : ArbitraryRules Unit := ⟨fun _ _ => .error "hostile", fun _ _ _ => .error "hostile"⟩
def openRules : ArbitraryRules Unit := ⟨fun _ _ => .ok (), fun _ _ _ => .ok ()⟩
applies rules_only_refuse by rules_only_refuse hostileRules paysIn () (at_ 0) pays
applies rules_only_refuse by rules_only_refuse openRules paysIn () (at_ 0) pays

#guard strike paysIn (at_ 1) (pays.toBookTx (did 0).prepared.ownDigest) matches .error "once:done"
#guard strike paysIn first (forged.toBookTx (done (ownHash forged.own))) matches .error "auth:invalid_signature"

abbrev Aside (who : PrincipalId) : Prop := ∀ x ∈ steps first (script.take 2), ¬x.agreed who ∧ ¬x.asked who
applies untouched_balance by fun (w : Whole_) (p : Plays first (script.take 2)) (no : Aside (whoIs "bob")) => untouched_balance (k := (whoIs "bob", token.resourceId)) p.run.book (sound_ w.1 w.2.1) no
#guard !(decide (Aside (whoIs "alice")))

#guard ((at_ 1).root (StateTree.commitment limits)).toBool && ((at_ 2).root (StateTree.commitment limits)).toBool && ((at_ 1).root (StateTree.commitment limits)).toOption != ((at_ 2).root (StateTree.commitment limits)).toOption

-- What it counts
applies fuel_bounded by fun h : (transition drawsIn (at_ 2) draws).stage ≠ 1 => fuel_bounded h
applies fuel_bounded by fun h : (transition paysIn first forged).stage ≠ 1 => fuel_bounded h
applies fuel_counted by fuel_counted (c := drawsIn) (s := at_ 2) (e := draws)
def row_ : ShownPart := ⟨.source "home", coin.resourceId, [⟨[.text "tree", .bytes (whoIs "bob")], none, some (number_ 2)⟩], some 1, none⟩
def shows_ (n : Nat) : Entry := signedEntry "bob" { draws.deal with shows := n }
def showsIn : BatchContext := { drawsIn with shown := [row_, row_] }
applies shown_counted by fun h : (transition showsIn (at_ 2) (shows_ 1000)).stage ≠ 1 => shown_counted h
#guard (transition showsIn (at_ 2) (shows_ showsIn.shownSize)).stage == 6 && 200 < showsIn.shownSize
-- Where others check it, nothing but what its home can look up
#guard (transition { showsIn with home := some elsewhere } (at_ 2) (shows_ showsIn.shownSize)).code == "import:not_checkable"
#guard codeOf (transition showsIn (at_ 2) (shows_ (showsIn.shownSize - 1))) == some ("bounds:shown", 1, showsIn.count (shows_ (showsIn.shownSize - 1)))

applies statements_signed by fun h : Goes bringsIn (at_ 3) brings => And.intro trivial (statements_signed (carried (ran_ok h)))
#guard (did 3).statements.length == 1

/-! ## Freezing -/

def note : ResourceDescriptor := { asset "note" true (whoIs "alice") .nobody none with freezer := some (whoIs "alice") }
def ofBob : AccountKey := (whoIs "bob", note.resourceId)
def noted : Genesis := { start with resources := start.resources ++ [note], accounts := start.accounts ++ [⟨whoIs "bob", ⟨note.resourceId, none⟩, many 9⟩] }
def warm : LedgerState := done (genesisState noted)
def freezes : Entry := signedEntry "alice" (dealOf "alice" "freezes") { freezes := [⟨whoIs "bob", ⟨note.resourceId, none⟩, true, named "why"⟩] }
def cold : LedgerState := (ran (context 1000) warm freezes).next
def takesOwn (to_ : PrincipalId) : Entry := signedEntry "bob" { dealOf "bob" "moves" with
  sources := [.account ofBob], gives := [⟨.account to_, 0, false, many 4⟩] }
#guard (transition (context 2000) warm (takesOwn (whoIs "carol"))).code == "accepted"
#guard (transition (context 2000) cold (takesOwn (whoIs "carol"))).code == "asset:frozen"
#guard (transition (context 2000) warm (signedEntry "bob" { freezes.deal with signers := [whoIs "bob"], once := (dealOf "bob" "tries").once } freezes.own)).code == "freeze:not_allowed"
#guard canFreeze note.resourceId && !canFreeze coin.resourceId
theorem ran_cold (h : Works (genesisState noted)) (n : OneName (things warm)) (p : Plays warm [(context 1000, freezes)]) : Good cold := good_run p.run.book (genesis_sound (works h) n.apart)
def movedBy : Accepted := ran (context 2000) cold (takesOwn (whoIs "bob"))
applies frozen_keeps by fun (h : Goes (context 2000) cold (takesOwn (whoIs "bob"))) (w : Works (genesisState noted)) (n : OneName (things warm)) (p : Plays warm [(context 1000, freezes)])
  (can : canFreeze ofBob.2 = true) (is : (look cold.frozen ofBob).isSome = true) => frozen_keeps (ran_ok h) (ran_cold w n p) can is
def itsGive : Give := movedBy.settled.gives.headD nothingGiven
applies frozen_stays by fun (h : Goes (context 2000) cold (takesOwn (whoIs "bob"))) (g : itsGive ∈ movedBy.settled.gives)
  (f : (takesOwn (whoIs "bob")).deal.sources[itsGive.from_]? = some (.account ofBob))
  (can : canFreeze ofBob.2 = true) (is : (look cold.frozen ofBob).isSome = true) => frozen_stays (ran_ok h) g f can is
applies frozen_by_freezer by fun (h : Goes (context 1000) warm freezes) (new : look (ran (context 1000) warm freezes).next.frozen ofBob ≠ look warm.frozen ofBob) => frozen_by_freezer (ran_ok h) new
applies frozen_is_marked by fun (h : Goes (context 1000) warm freezes) (new : look (ran (context 1000) warm freezes).next.frozen ofBob ≠ look warm.frozen ofBob) => frozen_is_marked (ran_ok h) new
applies canFreeze_marked by fun h : (named "x").size = 32 => canFreeze_marked (named "x") true h

/-! ## From the bytes of a genesis -/

def at_home : Place := { logId := place, creator := whoIs "alice", domainId := "ledger" }
def rawStart : ByteArray := done <| encodeLedgerCbor <| fields [
  ("accounts", .array [fields [("owner", .bytes (whoIs "alice")), ("resourceId", .bytes coin.resourceId), ("unit", .null), ("amount", amountBytes 100)]]),
  ("resources", .array [fields [("kind", .text "fungible"), ("salt", .bytes coin.salt), ("issuer", .bytes coin.issuerPrincipalId), ("freezer", .null), ("maxSupply", amountBytes 200), ("mintedBy", .text "issuer"),
    ("metadataDigest", .bytes coin.metadataDigest), ("displayDecimals", .uint 0)]])]
def started : LedgerState := done (startLedger at_home rawStart)
applies start_sound by fun (h : Works (startLedger at_home rawStart)) (n : OneName (things started)) => start_sound (works h) n.apart
def paysOnce : Script := [(paysIn, pays)]
applies never_too_much by fun (h : Works (startLedger at_home rawStart)) (r : Plays started paysOnce) (d : (after_ started paysOnce).definition? coin.resourceId = some coin) (m : coin.maxSupply = some (many 200)) =>
  never_too_much (works h) r.run.book d m

/-! ## Votes -/

def seats : List Nat := [0, 1, 2, 3, 4, 5, 6]
applies weighted_quorum_intersection by weighted_quorum_intersection seats (fun _ => 1) (fun x => x < 5) (fun x => 1 < x) 5 2
applies demanded_is_held by demanded_is_held seats (fun _ => 1) (fun x => x < 3) (fun x => x < 2)
applies held_is_demanded by fun a b (h : ∀ x ∈ seats, decide (x < 5) = true → decide (x < 2) = false → decide (2 ≤ x) = true) =>
  held_is_demanded seats (fun _ => 1) (fun x => x < 5) (fun x => 2 ≤ x) (fun x => x < 2) a b h
applies demanded_fit by demanded_fit seats (fun _ => 1) [10, 20] id (fun x e => x < 4 || e == 10) 30

def told : Places.Votes Nat Nat := fun _ => some 1
def told' : Places.Votes Nat Nat := fun x => if x = 0 then none else some (if x = 6 then 2 else 1)
def lying : Nat → Bool := (· == 6)
theorem agree : ∀ u ∈ [told, told'], ∀ v ∈ [told, told'], Places.OneWord seats lying u v := by
  have same (u v : Places.Votes Nat Nat) (h : ∀ x ∈ seats, lying x = false → (u x = none ∨ v x = none ∨ u x = v x)) : Places.OneWord seats lying u v := by
    intro x m honest a b ha hb
    rcases h x m honest with h | h | h <;> simp_all
  intro u hu v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> exact same _ _ (by decide)
theorem allowed_one : Places.Allowed seats (fun _ => 1) 1 told' 1 := ⟨by decide, fun c h => by
  by_cases e : c = 1
  · exact e
  have : Places.behind seats (fun _ => 1) told' c ≤ 1 := by
    have m := weightOf_mono seats (fun _ => 1) (fun x => told' x == some c) lying fun x m h => by
      simp only [seats, List.mem_cons, List.not_mem_nil, or_false] at m
      have h : told' x = some c := by simpa using h
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd h (by simp [told', Ne.symm e])
    exact Nat.le_trans m (by decide)
  have : Places.heard seats (fun _ => 1) told' = 6 := by decide
  omega⟩
theorem fair_ : ∀ b, some 1 = some b → ∃ v ∈ [told, told'], Places.Allowed seats (fun _ => 1) 1 v b := fun _ e => Option.some.inj e ▸ ⟨told', by simp, allowed_one⟩
theorem decided_ : Places.Decided seats (fun _ => 1) 1 [told, told'] (some 1) 1 := .inl ⟨told, by simp, by decide⟩
abbrev one : Nat → Nat := fun _ => 1
applies Places.one_final by fun a b => Places.one_final seats one lying 1 a (agree told (by simp) told (by simp)) (a := 1) (b := 1) b
applies Places.final_is_most by fun a b c => Places.final_is_most seats one lying 1 a (agree told (by simp) told' (by simp)) b (a := 1) c
applies Places.one_most by Places.one_most seats one told' (a := 1) (b := 1)
applies Places.voted_by_honest by Places.voted_by_honest seats one lying (fun x => told' x == some 1) 1
applies Places.one_answer by fun a => Places.one_answer seats one lying 1 a _ agree _ fair_ decided_ (.inr rfl)
applies Places.either_ruled_out by fun a => Places.either_ruled_out seats one lying 1 6 5 a (by decide) (fun x => if x = 0 then none else some (x != 6))
applies Places.one_exchange by fun a c => Places.one_exchange seats one lying 1 a c told 1 (fun _ _ _ => rfl)
def table : List (List Places.Dated × Places.Dated) := [([], ⟨5, 0⟩), ([⟨5, 0⟩], ⟨7, 0⟩)]
def comes (h : List Places.Dated) (e : Places.Dated) : Prop := (h, e) ∈ table
theorem comes_one : ∀ h a b, comes h a → comes h b → a = b := by
  intro h a b x y
  simp only [comes, table, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at x y
  rcases x with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases y with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> first | rfl | cases e
theorem comes_later : ∀ h e, comes h e → ∀ l ∈ h.getLast?, Places.Before l e := by
  intro h e x l m
  simp only [comes, table, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at x
  rcases x with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at m
  subst m; decide
theorem grown1 : Places.Grown comes [⟨5, 0⟩] := .next (h := []) .start (by simp [comes, table])
theorem grown2 : Places.Grown comes [⟨5, 0⟩, ⟨7, 0⟩] := .next grown1 (by simp [comes, table])
applies Places.one_history by Places.one_history comes_one grown1 grown2
applies Places.one_closing by Places.one_closing comes_one comes_later grown1 grown2 (t := ⟨5, 0⟩) ⟨⟨5, 0⟩, by simp, by decide⟩ ⟨⟨7, 0⟩, by simp, by decide⟩
applies Places.one_state by fun a => Places.one_state seats one lying 1 a (answer := fun _ => comes) (fun _ => comes_one) (fun _ => comes_later) (topics := [1, 2])
  (t := ⟨5, 0⟩) (state := List.length) (fun _ r => r == 2)
  (fun _ _ _ _ e => ⟨fun _ => [⟨5, 0⟩], fun _ _ => ⟨grown1, ⟨5, 0⟩, by simp, by decide⟩, beq_iff_eq.mp e⟩) (r := 2) (s := 2)
applies Places.never_both by Places.never_both (answer := fun _ => comes) (fun _ => comes_one) (fun _ => comes_later) (topics := [1, 2]) (g := fun _ => [⟨5, 0⟩])
  (h := fun _ => [⟨5, 0⟩, ⟨7, 0⟩]) (fun _ _ => grown1) (fun _ _ => grown2) (e := ⟨5, 0⟩) (by simp [Places.In])
applies Places.out_for_good by fun a b c => Places.out_for_good (h := [⟨5, 0⟩]) (more := [⟨7, 0⟩]) a (e := ⟨4, 9⟩) (last := ⟨5, 0⟩) b c
applies Places.one_order by Places.one_order (histories := [[⟨5, 0⟩, ⟨7, 0⟩], [⟨5, 0⟩, ⟨6, 1⟩]])
applies Places.lucky_draws by Places.lucky_draws seats one (fun _ => 0) (· < 2) 6 2 3
applies Places.one_period_list by Places.one_period_list comes_one comes_later List.length grown1 grown2 (cut := ⟨5, 0⟩) ⟨⟨5, 0⟩, by simp, by decide⟩ ⟨⟨7, 0⟩, by simp, by decide⟩
applies Places.bad_group_draws by fun h => Places.bad_group_draws (· < 1) 10 1 h 4 2

/-! ## First-words injectivity and Spec 18 §6 scoping/caps -/

def firstPre1 : ByteArray := done (accountIdPreimage (named "prog1") (named "salt1") ByteArray.empty)
def firstPre2 : ByteArray := done (accountIdPreimage (named "prog2") (named "salt2") ByteArray.empty)
applies id_says_its_first by fun (h₁ : accountIdPreimage (named "prog1") (named "salt1") ByteArray.empty = .ok firstPre1)
  (h₂ : accountIdPreimage (named "prog2") (named "salt2") ByteArray.empty = .ok firstPre2) =>
  id_says_its_first (pk := named "pk") h₁ h₂
def scopedAsk : Ask := { at_ := whoIs "bob", program := named "prog1", input := none, fuel := 100, forSigners := some [whoIs "alice"] }
applies signature_scope_isolated by fun (h : scopedAsk.forSigners = some [whoIs "alice"]) (no : whoIs "bob" ∉ [whoIs "alice"]) =>
  signature_scope_isolated (d := pays.deal) h no
def cappedCaps : List GivesCap :=
  if bytesLT coin.resourceId seat.what then [⟨coin.resourceId, many 5⟩, ⟨seat.what, many 1⟩] else [⟨seat.what, many 1⟩, ⟨coin.resourceId, many 5⟩]
def cappedDraws : Entry := signedEntry "bob" { draws.deal with
  asks := draws.deal.asks.map fun a => { a with maxGives := some cappedCaps } }
def cappedDid : Accepted := ran drawsIn (at_ 2) cappedDraws
def cappedHeard : Heard := cappedDid.heard.getD 0 nobodyHeard
#guard (transition drawsIn (at_ 2) cappedDraws).code == "accepted"
applies Review.ask_gives_bounded_step by fun (h : Goes drawsIn (at_ 2) cappedDraws) (x : cappedHeard ∈ cappedDid.heard) (c : cappedHeard.contract.ask.maxGives = some cappedCaps) =>
  Review.ask_gives_bounded_step (carried (ran_ok h)) x c (assetOf coin.resourceId)
def cappedGive : Give := cappedHeard.said.gives.getD 0 nothingGiven
applies Review.lets_go_only_shown by fun (h : Goes drawsIn (at_ 2) cappedDraws) (x : cappedHeard ∈ cappedDid.heard) (g : cappedGive ∈ cappedHeard.said.gives) =>
  Review.lets_go_only_shown (carried (ran_ok h)) x g
def silentDraws : Entry := signedEntry "bob" { draws.deal with sources := [], asks := draws.deal.asks.map fun a => { a with input := some (yes []), pays := [] } }
def silentDid : Accepted := ran drawsIn (at_ 2) silentDraws
def silentHeard : Heard := silentDid.heard.getD 0 nobodyHeard
applies Review.nothing_named_nothing_goes by fun (h : Goes drawsIn (at_ 2) silentDraws) (x : silentHeard ∈ silentDid.heard) =>
  Review.nothing_named_nothing_goes (carried (ran_ok h)) x (fun _ m => nomatch m)
applies Window.ask_gives_bounded_run by fun (p : Plays (at_ 2) [(drawsIn, cappedDraws)])
  (x : cappedHeard ∈ cappedDid.heard) (c : cappedHeard.contract.ask.maxGives = some cappedCaps) =>
  Window.ask_gives_bounded_run p.run.book ⟨drawsIn, cappedDraws.toBookTx cappedDid.prepared.ownDigest, cappedDid⟩ (List.mem_cons_self ..) cappedHeard x cappedCaps c (assetOf coin.resourceId)
def hearsAlice : Contract := ⟨whoIs "bob", scopedAsk, [], none⟩
def silent : Word := ⟨[], [], [], .no, []⟩
applies named_signers_alone by fun (ok : hearContract (Accepted.allowed cappedDid (at_ 2) pays.deal) ((hearsAlice, silent), 0) = .ok ⟨hearsAlice, silent⟩) =>
  named_signers_alone ok (show hearsAlice.ask.forSigners ≠ none from Option.some_ne_none _)

end Checks
