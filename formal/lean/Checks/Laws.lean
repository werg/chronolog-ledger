import Checks.Trees

/-!
# The ledger's laws, applied

A small ledger and four transactions, one after the other: Alice pays Bob and a thing, lays a row and begins another thing; more of the coin is made;
the thing pays Bob and makes him a ticket, of which it is the issuer; Bob brings it word of another ledger, and it gets another program. The laws over a history are applied to all four, those on one step to
the step they speak of. What they ask of names, that different things are called differently, is looked at here for the real hashes.
-/

open Lean
open ChronologLedger
namespace Checks

/-! ## People, and what they sign -/

def named (what : String) : Digest32 := sha256 what.toUTF8
/-- As long as a key of ML-DSA-65, and a signature. The check itself is a parameter of the theorems. -/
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

deriving instance DecidableEq for Gives, Gets, Puts, Yes, Thing
deriving instance DecidableEq for Dest, Go, Heard
deriving instance Inhabited for LedgerState, Prepared, Loaded, Settled, Accepted
def accepted (o : Outcome) : Option Accepted := match o with
  | .accepted a => some a
  | .rejected .. => none
def ran (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) : Accepted := (accepted (transition c s tx)).getD default
def Goes (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) : Prop := (accepted (transition c s tx)).isSome = true
instance (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) : Decidable (Goes c s tx) := inferInstanceAs (Decidable (_ = true))
theorem ran_ok {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} (h : Goes c s tx) : transition c s tx = .accepted (ran c s tx) := by
  unfold Goes at h
  unfold ran
  cases e : transition c s tx with
  | accepted a => rfl
  | rejected => rw [e] at h; cases h

theorem look_mem {κ α : Type} [DecidableEq κ] {l : List (κ × α)} {k : κ} {x : α} (h : look l k = some x) : (k, x) ∈ l := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  have : y.1 = k := by simpa using List.find?_some hy
  exact this ▸ List.mem_of_find?_eq_some hy

/-- Everything a state can have some of: they can be counted, so what a theorem asks of them all can be looked at. -/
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

/-- What a transition sends back to a supply. -/
def destroyed (a : Accepted) : List SupplyOf := a.settled.takes.filterMap fun t => match t.to_ with
  | .supply x => some x
  | .one _ => none
/-- What `NoCollision` asks, over what there is. -/
abbrev Clear (s : LedgerState) (a : Accepted) : Prop :=
  (((List.range maxAllLaid).map (candidateRowId a.prepared.id)).Nodup ∧ ∀ i < maxAllLaid, candidateRowId a.prepared.id i ∉ s.laid.map Prod.fst) ∧ OneName (things a.next ++ destroyed a)

theorem nodup_range {α : Type} {f : Nat → α} {n : Nat} (h : ((List.range n).map f).Nodup) {i j : Nat} (hi : i < n) (hj : j < n) (e : f i = f j) : i = j := by
  have at_ : ∀ {k}, k < n → ((List.range n).map f)[k]? = some (f k) := fun hk => by simp [hk]
  exact (h.getElem?_inj (by simpa using hi)).mp ((at_ hi).trans (e ▸ (at_ hj).symm))

theorem Clear.apart {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : Clear s a) : NoCollision s tx a := by
  obtain ⟨⟨new, rows⟩, assets⟩ := h
  refine ⟨⟨fun i j hi hj e => nodup_range new hi hj e, rows⟩, fun x y hx hy => ?_⟩
  have mem : ∀ z, (a.next.known z ∨ ∃ t ∈ a.settled.takes, t.to_ = .supply z) → z ∈ things a.next ++ destroyed a := fun z hz =>
    List.mem_append.mpr (hz.imp known_listed fun ⟨t, ht, e⟩ => List.mem_filterMap.mpr ⟨t, ht, by rw [e]⟩)
  exact assets x (mem x hx) y (mem y hy)

/-- A history of transitions, each in its own context. -/
abbrev Script := List (BatchContext × TransitionIntent)
def steps : LedgerState → Script → List Step
  | _, [] => []
  | s, (c, tx) :: rest => ⟨c, tx, ran c s tx⟩ :: steps (ran c s tx).next rest
def after_ : LedgerState → Script → LedgerState
  | s, [] => s
  | s, (c, tx) :: rest => after_ (ran c s tx).next rest
/-- Each goes through, and nothing new has the name of something else. -/
def Plays : LedgerState → Script → Prop
  | _, [] => True
  | s, (c, tx) :: rest => Goes c s tx ∧ Clear s (ran c s tx) ∧ Plays (ran c s tx).next rest
instance decidePlays : (s : LedgerState) → (xs : Script) → Decidable (Plays s xs)
  | _, [] => isTrue trivial
  | s, (c, tx) :: rest => have := decidePlays (ran c s tx).next rest; inferInstanceAs (Decidable (_ ∧ _ ∧ _))
theorem Plays.run : ∀ {xs : Script} {s : LedgerState}, Plays s xs → Run s (steps s xs) [] (after_ s xs)
  | [], s, _ => .nil s
  | (_, _) :: _, _, ⟨goes, clear, rest⟩ => .step (ran_ok goes) clear.apart rest.run

/-! ## The ledger -/

def place : Digest32 := named "log"
def number_ (n : Nat) : ByteArray := done (encodeLedgerCbor (.uint n))
def many (n : Nat) (small : n < 2 ^ 256 := by decide) : U256 := ⟨n, small⟩

/-- What a program is asked with is all that these say, so that each answer can be read here. -/
def obeys : ByteArray := ⟨#[0, 0x61, 0x73, 0x6d]⟩ ++ "obeys".toUTF8
def obeysMore : ByteArray := ⟨#[0, 0x61, 0x73, 0x6d]⟩ ++ "obeys more".toUTF8
def field (name : String) : CborVal → Option CborVal
  | .map kvs => (kvs.find? fun | (.text k, _) => k == name | _ => false).map (·.2)
  | _ => none
def bytesAt (name : String) (v : CborVal) : Option ByteArray := match field name v with
  | some (.bytes b) => some b
  | _ => none
def answers : Answers := fun program _ question => do
  guard (program = programName obeys ∨ program = programName obeysMore)
  let q ← (decodeLedgerCbor question).toOption
  let .array asks ← field "asks" q | none
  bytesAt "input" (← asks.find? fun x => bytesAt "thing" x == bytesAt "me" q)
def givesOf (x : Gives) : CborVal := fields [("row", .uint x.row), ("amount", amountBytes x.amount.val), ("to", x.to_.encode), ("laid", nullable Laying.encode x.laid)]
def yes (state : List Puts) (takes : List Gives) (becomes : Option Digest32) (laws : Option Digest32 := none) : ByteArray := done <| encodeLedgerCbor <| fields [("kind", .text "yes"), ("once", .bool false), ("over", .bool false),
  ("state", .array (state.map fun p => fields [("at", .uint p.at_), ("value", nullable .bytes p.value)])), ("takes", .array (takes.map givesOf)), ("wants", .array []), ("becomes", nullable .bytes becomes), ("laws", nullable .bytes laws)]

def asset (name : String) (fungible : Bool) (issuer : PrincipalId) (by_ : MintedBy) (most : Option U256) : ResourceDescriptor := {
  fungible, originLogId := place, originDomainId := "ledger", issuerPrincipalId := issuer, salt := named name, displayDecimals := 0, mintedBy := by_,
  maxSupply := most, metadataDigest := named "about" }
def gate : PrincipalId := named "gate"
/-- Alice lets some be made, and there are never more than 200. -/
def coin := asset "coin" true (whoIs "alice") .issuer (some (many 200))
/-- Nobody makes any more of these. -/
def token := asset "token" true (whoIs "alice") .nobody none
/-- These are made by a thing. -/
def ticket := asset "ticket" false gate .issuer none

def start : Genesis := {
  logId := place, domainId := "ledger", programs := [obeys], resources := [coin, token, ticket], things := [⟨gate, programName obeys, [("count".toUTF8, number_ 1)]⟩]
  accounts := [⟨whoIs "alice", ⟨coin.resourceId, none⟩, many 100⟩, ⟨whoIs "bob", ⟨token.resourceId, none⟩, many 7⟩, ⟨whoIs "bob", ⟨ticket.resourceId, some (named "seat 1")⟩, many 1⟩] }
def first : LedgerState := done (genesisState start)
-- A thing whose program the ledger does not have
#guard (genesisState { start with programs := [] } matches .error "ask:unknown_program")
applies genesis_sound by fun (h : Works (genesisState start)) (n : OneName (things first)) => genesis_sound (works h) n.apart

/-! ## Four transactions -/

/-- For good: its number has no minute in it. -/
def forGood (what : String) : Digest32 := ⟨Array.replicate 4 255⟩ ++ (named what).extract 0 28
/-- Until the minute `n`. -/
def until_ (n : Nat) (what : String) : Digest32 := uint32be n ++ (named what).extract 0 28
def body (who what : String) : IntentBody := { logId := place, domainId := "ledger", once := ⟨whoIs who, forGood what⟩, signers := [whoIs who] }
/-- Signed by one, beside the entry. -/
def signedBy (who : String) (b : IntentBody) : TransitionIntent := ⟨b, [some (signed (whoIs who) (sigPayload b.logId b.domainId (done (txId b))))]⟩
def context (atMs : Nat) : BatchContext := {
  effectiveTimeMs := atMs, maxFuel := maxCheckable, verify, answers, commits := StateTree.commitment limits, bytes := 3000 }

/-- Alice pays Bob and the gate, lays a row that Bob may let go until day 1000, and begins a thing with one coin in it. It is her entry, so she signs nothing else. -/
def pays : TransitionIntent := ⟨{ body "alice" "pays" with
  sources := [.balance (whoIs "alice", coin.resourceId)]
  takes := [
    { row := 0, amount := many 30, by_ := whoIs "alice", to_ := .one (whoIs "bob"), laid := none },
    { row := 0, amount := many 10, by_ := whoIs "alice", to_ := .one gate, laid := none },
    { row := 0, amount := many 5, by_ := whoIs "alice", to_ := .one (whoIs "alice"),
      laid := some ⟨{ by_ := some (placeOf (whoIs "bob")), pay := assetOf coin.resourceId, least := 0, per := 0, until_ := 1000 }, none, none, none⟩ },
    { row := 0, amount := many 1, by_ := whoIs "alice", to_ := .ask 0, laid := none }]
  asks := [{ thing := none, program := programName obeys, input := yes [⟨0, some (number_ 3)⟩] [] none, units := 1000, reads := [⟨none, "note".toUTF8⟩] }] }, [none]⟩
def paysIn : BatchContext := { context 1000 with author := some (whoIs "alice") }

/-- More coin, for the gate. It can be tried until minute 10. -/
def makes : TransitionIntent := signedBy "alice" { body "alice" "makes" with
  once := ⟨whoIs "alice", until_ 10 "makes"⟩, validUntilMs := some 600000
  sources := [.supply ⟨coin.resourceId, none⟩]
  takes := [{ row := 0, amount := many 12, by_ := assetPrincipal coin.resourceId, to_ := .one gate, laid := none }] }
def makesIn := context 2000

/-- Bob asks the gate, which gives him some of what it has, makes him a ticket and counts on. -/
def seat : SupplyOf := ⟨ticket.resourceId, some (named "seat 2")⟩
def draws : TransitionIntent := signedBy "bob" { body "bob" "draws" with
  sources := [.balance (gate, coin.resourceId), .supply seat]
  asks := [{ thing := some gate, program := programName obeys, units := 1000, reads := [⟨none, "count".toUTF8⟩]
             input := yes [⟨0, some (number_ 2)⟩] [⟨0, many 5, .one (whoIs "bob"), none⟩, ⟨1, many 1, .one (whoIs "bob"), none⟩] none
             pays := [⟨coin.resourceId, some (whoIs "bob")⟩, ⟨seat.what, some (whoIs "bob")⟩] }] }
def drawsIn := context 3000

/-- Bob asks the gate, which takes another program on it. He relies on what Carol said, defines an asset of his own with 6 of it, and destroys 3 coins. -/
def pebble := asset "pebble" true (whoIs "bob") .nobody none
def told_ : StatementCore := { logId := place, domainId := "ledger", typeId := named "price", signers := [whoIs "carol"], payload := number_ 7 }
def toldAs : Digest32 := done (statementDigest told_)
def brings : TransitionIntent := signedBy "bob" { body "bob" "brings" with
  sources := [.balance (whoIs "bob", coin.resourceId), .supply ⟨pebble.resourceId, none⟩]
  takes := [{ row := 0, amount := many 3, by_ := whoIs "bob", to_ := .supply ⟨coin.resourceId, none⟩, laid := none },
    { row := 1, amount := many 6, by_ := assetPrincipal pebble.resourceId, to_ := .one (whoIs "bob"), laid := none }]
  definitions := [pebble], statements := [toldAs], programs := [obeysMore]
  asks := [{ thing := some gate, program := programName obeys, units := 1000, input := yes [] [] (some (programName obeysMore)) }] }
def bringsIn : BatchContext := { context 4000 with
  openPrograms := true, statements := [⟨told_, [signed (whoIs "carol") toldAs]⟩] }

def script : Script := [(paysIn, pays), (makesIn, makes), (drawsIn, draws), (bringsIn, brings)]
#guard script.foldl (fun (s, ok) (c, tx) => ((ran c s tx).next, ok && (transition c s tx).code == "accepted")) (first, true) |>.2
def last := after_ first script


/-! ## The laws over the whole history -/

def at_ (i : Nat) : LedgerState := after_ first (script.take i)
def did (i : Nat) : Accepted := match script[i]? with
  | some (c, tx) => ran c (at_ i) tx
  | none => default

theorem sound_ (h : Works (genesisState start)) (n : OneName (things first)) : Good first := genesis_sound (works h) n.apart
abbrev Whole_ : Prop := Works (genesisState start) ∧ OneName (things first) ∧ Plays first script

applies good_run by fun h : Whole_ => good_run h.2.2.run (sound_ h.1 h.2.1)
applies run_conservation by fun h : Whole_ => run_conservation h.2.2.run (sound_ h.1 h.2.1) (only (assetOf coin.resourceId))
applies carried_out_once by fun h : Whole_ => carried_out_once h.2.2.run
applies marks_stay by fun (h : Plays (at_ 1) (script.drop 1)) (good : (Mark.once (forGood "pays")).half = none) => marks_stay h.run (.account (whoIs "alice")) good
/-- What can be tried until minute 10 is done by then, whatever is in the entry: here after the second step. -/
def twice : Once := makes.body.once
theorem timely_ {s : LedgerState} {ms : Nat} (h : ∀ x ∈ s.timed, x.2.period ≤ ms / 60000 / oncePeriod + 1) : Timely s ms := fun _ _ hx => h _ (look_mem hx)
instance decideForward : (ms : Nat) → (xs : List Step) → Decidable (Forward ms xs)
  | _, [] => isTrue trivial
  | _, x :: xs => have := decideForward x.context.effectiveTimeMs xs; inferInstanceAs (Decidable (_ ∧ _))
instance (s : LedgerState) (o : Once) : Decidable (s.done o) := inferInstance
applies once_until by fun (time : twice.until_ = some 10) (h : Plays (at_ 2) (script.drop 2)) (t : ∀ x ∈ (at_ 2).timed, x.2.period ≤ 2000 / 60000 / oncePeriod + 1)
  (f : Forward 2000 (steps (at_ 2) (script.drop 2))) (past : (at_ 2).done twice ∨ 10 * 60000 < 2000) => And.intro trivial (once_until time h.run (timely_ t) f past)
/-- The first payment once more is refused for good right after it, and so it is after everything that follows. -/
def codeOf : Outcome → Option (String × Nat × Nat)
  | .rejected e n fuel => some (e, n, fuel)
  | .accepted _ => none
theorem codeOf_ok {o : Outcome} {e : String} {n fuel : Nat} (h : codeOf o = some (e, n, fuel)) : o = .rejected e n fuel := by
  cases o <;> simp_all [codeOf]
def fuelled := (transition paysIn (at_ 1) pays).fuel
def rest := script.drop 1
abbrev Goes_on : Prop := Plays (at_ 1) rest ∧ (∀ x ∈ (at_ 1).timed, x.2.period ≤ paysIn.effectiveTimeMs / 60000 / oncePeriod + 1) ∧
  Forward paysIn.effectiveTimeMs (steps (at_ 1) rest) ∧ (∀ x ∈ steps (at_ 1) rest, x.context.effectiveTimeMs ≤ 9000) ∧ paysIn.effectiveTimeMs ≤ 9000
theorem Goes_on.later (h : Goes_on) : Later paysIn (at_ 1) (steps (at_ 1) rest) [] (after_ (at_ 1) rest) 9000 := ⟨h.1.run, timely_ h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
applies refused_for_good by fun (h : Goes_on) (r : codeOf (transition paysIn (at_ 1) pays) = some ("once:done", 1, fuelled)) (l : lasts "once:done" 1 = true) =>
  refused_for_good h.later (codeOf_ok r) l (did 0)
applies received_for_good by fun (h : Goes_on) (r : codeOf (receive paysIn (at_ 1) (named "nothing") true) = some (Read.invalid, 0, bytesCost paysIn.bytes paysIn.evidence))
  (l : lasts Read.invalid 0 = true) => received_for_good h.later (codeOf_ok r) l (did 0)

theorem governed_ (h : Works (genesisState start)) : Governed first := genesis_governed (works h)
applies governed_run by fun h : Whole_ => governed_run h.2.2.run (governed_ h.1)
applies fixed_in_run by fun (h : Whole_) (d : first.definition? token.resourceId = some token) (m : token.mintedBy = .nobody) => fixed_in_run h.2.2.run d m
/-! ## The laws on one step -/

/-- What holds of the start holds before each step. -/
theorem goodAt {i : Nat} (h : Whole_) (p : Plays first (script.take i)) : Good (at_ i) := good_run p.run (sound_ h.1 h.2.1)

/-- The first payment, signed for these rules alone. -/
def these : Digest32 := named "these rules"
def forThese : TransitionIntent := { pays with body := { pays.body with rules := some these } }
def underThese : BatchContext := { paysIn with rules := these }
applies only_these_rules by fun h : Goes underThese (at_ 0) forThese => only_these_rules (ran_ok h) rfl
#guard (transition paysIn (at_ 0) forThese).code == "intent:other_rules"
applies transition_stays_home by fun h : Goes paysIn (at_ 0) pays => transition_stays_home (ran_ok h)
/-- Somebody else's signature is none: the state stays as it was. -/
def forged : TransitionIntent := { pays with signatures := [some (signed (whoIs "bob") (named "x"))] }
#guard (transition { paysIn with author := none } first forged).stage == 2
applies refused_unchanged by fun h : ¬ Goes { paysIn with author := none } first forged => refused_unchanged _ _ _ fun a e => h (by unfold Goes; rw [e]; rfl)

/-- The same payment where others check the steps: it counts some 80 KB. With what it says that it shows of other logs it is over what they can be shown, and by its bytes
    alone it would not be. -/
def elsewhere : Home := ⟨named "home", "ledger", none⟩
def checkedThere : BatchContext := { paysIn with home := some elsewhere }
def sizeOf_ (i : Nat) (c : BatchContext) (tx : TransitionIntent) : Nat :=
  stepSize (at_ i).sizes tx.body (did i).prepared.id (tx.body.brings c.bytes) (did i).prepared.uses.length
def showing (bytes : Nat) : TransitionIntent := { pays with body := { pays.body with shows := bytes } }
def spare : Nat := maxStepBytes - sizeOf_ 0 checkedThere pays
#guard 50000 < sizeOf_ 0 checkedThere pays && sizeOf_ 0 checkedThere pays < 200000
#guard (transition checkedThere first (showing spare)).code == "accepted" && (transition checkedThere first (showing (spare + 1))).code == "bounds:not_checkable"
#guard (transition checkedThere first (showing maxStepBytes)).code == "bounds:exceeded"
applies accepted_can_be_shown by fun (h : Goes checkedThere (at_ 0) pays) => accepted_can_be_shown (ran_ok h) rfl
applies size_rests_on by fun (h : sizeOf_ 0 checkedThere pays ≠ 0) => And.intro h (size_rests_on (y := (at_ 0).sizes) (z := (at_ 0).sizes) (b := pays.body) (tx := named "x") (bytes := 0) (topics := 0) (fun _ _ _ => rfl) fun _ _ => rfl)

-- The same ledger in which Mallory has five more. The payment reaches no row of theirs, so it comes to the same there
def mallorys : AccountKey := (whoIs "mallory", coin.resourceId)
def besides (s : LedgerState) : LedgerState := { s with accounts := (mallorys, 5) :: s.accounts }
theorem besides_same {s : LedgerState} {b : IntentBody} {tx : Digest32} (far : ∀ k ∈ reached s.sizes b tx, k ≠ (.account mallorys.1, .balances, mallorys.2)) : SameWhere s (besides s) b tx := by
  refine ⟨rfl, rfl, fun k hk => ?_⟩
  obtain ⟨topic, slot, key⟩ := k
  cases slot
  case balances =>
    intro p e
    have : mallorys ≠ (p, key) := fun is => far _ hk (by rw [e, is])
    simp only [besides, balance_cons, this, ↓reduceIte]
  case admitted => exact fun _ _ => ⟨fun _ => rfl, fun _ _ => rfl⟩
  all_goals exact fun _ _ => rfl
#guard (besides (at_ 0)).accounts.length == (at_ 0).accounts.length + 1
applies outcome_rests_on by fun (h : Goes checkedThere (at_ 0) pays) (far : ∀ k ∈ reached (at_ 0).sizes pays.body pays.body.idOf, k ≠ (.account mallorys.1, .balances, mallorys.2)) =>
  And.intro h (outcome_rests_on (c := checkedThere) (tx := pays) (besides_same far) rfl)
applies commit_same by fun (h : Goes checkedThere (at_ 0) pays) (far : (.account (whoIs "alice"), .balances, coin.resourceId) ∈ reached (at_ 0).sizes pays.body (did 0).prepared.id)
  (is : ∀ k ∈ reached (at_ 0).sizes pays.body (did 0).prepared.id, k ≠ (.account mallorys.1, .balances, mallorys.2)) =>
  And.intro h (commit_same (b := pays.body) (p := (did 0).prepared) (a := (did 0).loaded) (heard := (did 0).heard) (x := (did 0).settled) ((besides_same is).rows _ far))

-- What Bob brings asks a program that the ledger has, and waits while the thing pays him
applies size_stays by fun (h : Goes drawsIn (at_ 2) draws) (w : Whole_) (p : Plays first (script.take 2)) (k : Clear (at_ 2) (did 2)) (n : draws.body.programs = [])
  (asked : ∀ x ∈ brings.body.asks, x.program ∉ brings.body.programs.map programName → ((at_ 2).programs.lookup x.program).isSome) (none_ : brings.body.sources.all (match · with | .row _ => false | _ => true)) =>
  size_stays (b := brings.body) (id := named "x") (bytes := 0) (topics := 0) (goodAt w p) (ran_ok h) k.apart (by rw [n]; nofun) asked fun r hr => Bool.noConfusion (List.all_eq_true.mp none_ _ hr)

-- Alice pays: by the entry's signature, and only from her own
applies signers_signed by fun (h : Goes paysIn (at_ 0) pays) (m : whoIs "alice" ∈ pays.body.signers) => signers_signed (ran_ok h) _ m
applies signers_signed by fun (h : Goes makesIn (at_ 1) makes) (m : whoIs "alice" ∈ makes.body.signers) => signers_signed (ran_ok h) _ m
applies author_unsigned by fun (h : Goes paysIn (at_ 0) pays) (p : pays.body.signers[0]? = some (whoIs "alice")) => author_unsigned (ran_ok h) p
def fromAlice : AccountKey := (whoIs "alice", coin.resourceId)
def fromGate : AccountKey := (gate, coin.resourceId)
applies balance_falls_by_leave by fun (h : Goes paysIn (at_ 0) pays) (w : Whole_) (p : Plays first (script.take 0))
  (less : balanceOf (did 0).next.accounts fromAlice < balanceOf (at_ 0).accounts fromAlice) => balance_falls_by_leave (ran_ok h) (goodAt w p) less
applies balance_falls_by_leave by fun (h : Goes drawsIn (at_ 2) draws) (w : Whole_) (p : Plays first (script.take 2))
  (less : balanceOf (did 2).next.accounts fromGate < balanceOf (at_ 2).accounts fromGate) => balance_falls_by_leave (ran_ok h) (goodAt w p) less
applies accounts_exact by fun (h : Goes drawsIn (at_ 2) draws) (w : Whole_) (p : Plays first (script.take 2)) => accounts_exact (ran_ok h) (goodAt w p) fromGate

/-- What Alice's window knows of rows that were laid, and what it shows of each step: the signers' lines, and those of the things. -/
def knows (i : Nat) : Review.Look := fun id => ((at_ i).laid.lookup id).map fun r => (principalOf r.owner, resourceOf r.what)
theorem knows_well (i : Nat) : Review.Honest (knows i) (at_ i).laid := by
  intro id k h r hr
  simp only [knows, show (at_ i).laid.lookup id = some r from hr, Option.map_some, Option.some.injEq] at h
  exact h.symm
def signed_ (i : Nat) (tx : TransitionIntent) : List Review.Line := (Review.lines (knows i) tx.body.sources (tx.body.gos (did i).prepared.id)).getD []
def answered (i : Nat) (tx : TransitionIntent) : List Review.Line := (Review.lines (knows i) tx.body.sources ((did i).heard.flatMap (·.takes))).getD []
-- Something does leave her, and it is shown; and a thing pays without her word
#guard 0 < Review.leaves fromAlice (signed_ 0 pays)
#guard 0 < Review.leaves fromGate (answered 2 draws)
applies Review.no_more_leaves by fun (h : Goes paysIn (at_ 0) pays) (w : Whole_) (p : Plays first (script.take 0))
  (l : Review.lines (knows 0) pays.body.sources (pays.body.gos (did 0).prepared.id) = some (signed_ 0 pays)) (k : whoIs "alice" ∉ (did 0).loaded.things.map (·.id)) =>
  Review.no_more_leaves (ran_ok h) (goodAt w p) (knows_well 0) l k coin.resourceId
applies Review.just_what_was_shown by fun (h : Goes drawsIn (at_ 2) draws) (w : Whole_) (p : Plays first (script.take 2))
  (l : Review.lines (knows 2) draws.body.sources (draws.body.gos (did 2).prepared.id) = some (signed_ 2 draws))
  (m : Review.lines (knows 2) draws.body.sources ((did 2).heard.flatMap (·.takes)) = some (answered 2 draws)) =>
  Review.just_what_was_shown (ran_ok h) (goodAt w p) (knows_well 2) l m fromGate

/-- What Alice said yes to in this history, as her window had it. -/
def approved (i : Nat) (tx : TransitionIntent) : Window.Yes := ⟨(did i).prepared.id, tx.body, knows i, signed_ i tx⟩
def alices : List Window.Yes := [approved 0 pays, approved 1 makes]
def played : List Step := steps first script
/-- `Window.OnlyWindow`, over what there is. -/
abbrev Kept (who : PrincipalId) (yes : List Window.Yes) (txs : List Step) : Prop :=
  (∀ v ∈ yes, Works (txId v.body) ∧ done (txId v.body) = v.id ∧ Review.lines v.look v.body.sources (v.body.gos v.id) = some v.lines) ∧
  (∀ x ∈ txs, ((∃ y ∈ x.tx.signatures, ∃ sig ∈ y, x.context.verify who (sigPayload x.tx.body.logId x.tx.body.domainId x.did.prepared.id) sig = true) ∨ x.context.author = some who) →
    ∃ v ∈ yes, v.id = x.did.prepared.id) ∧
  (∀ x ∈ txs, ∀ v ∈ yes, v.id = x.did.prepared.id → v.body = x.tx.body) ∧ ∀ x ∈ txs, who ∉ x.did.loaded.things.map (·.id)
theorem Kept.only {who : PrincipalId} {yes : List Window.Yes} {txs : List Step} (h : Kept who yes txs) : Window.OnlyWindow who yes txs :=
  ⟨fun v m => ⟨(h.1 v m).2.1 ▸ works (h.1 v m).1, (h.1 v m).2.2⟩, fun x m u => h.2.1 x m (u.imp_left fun ⟨sig, s, v⟩ => ⟨_, s, sig, rfl, v⟩), h.2.2.1, h.2.2.2⟩
#guard 0 < (alices.map fun v => Review.leaves fromAlice v.lines).sum
-- A key that signed something else, too, is none that only the window uses
#guard ¬ Kept (whoIs "alice") [approved 0 pays] played
applies Window.never_more_than_shown by fun (h : Whole_) (t : ∀ x ∈ first.timed, x.2.period ≤ 0 / 60000 / oncePeriod + 1) (f : Forward 0 played) (k : Kept (whoIs "alice") alices played) =>
  Window.never_more_than_shown coin.resourceId h.2.2.run (sound_ h.1 h.2.1) (timely_ t) f k.only

/-- The rows that Bob's step takes from, as they lie before it. -/
def dealt : List Rows.Row := (did 2).loaded.rows
def nothingTaken : Go := ⟨9, many 0, .empty, .one .empty, none, none, 0⟩
def takeOf (i n : Nat) : Go := (did i).settled.takes.getD n nothingTaken
applies deal_is_ok by fun h : Works (deal 3000 dealt [] (did 2).settled.takes) => deal_is_ok (works h)
applies state_conservation by fun (h : Goes drawsIn (at_ 2) draws) (w : Whole_) (p : Plays first (script.take 2)) => state_conservation (goodAt w p) (accepted_deals (ran_ok h)) (only (assetOf coin.resourceId))
applies account_by_owner by fun (h : Goes drawsIn (at_ 2) draws) (t : takeOf 2 0 ∈ (did 2).settled.takes) (f : draws.body.sources[(takeOf 2 0).row]? = some (.balance fromGate)) =>
  account_by_owner (ran_ok h) t f
applies Review.nothing_hidden by fun (l : Review.lines (knows 2) draws.body.sources (did 2).settled.takes = some (signed_ 2 draws ++ answered 2 draws)) (t : takeOf 2 0 ∈ (did 2).settled.takes)
  (f : draws.body.sources[(takeOf 2 0).row]? = some (.balance fromGate)) (n : (takeOf 2 0).to_ ≠ .one fromGate.1) => Review.nothing_hidden l t f n
-- By a signer, and by a thing
applies takes_by_leave by fun (h : Goes paysIn (at_ 0) pays) (t : takeOf 0 2 ∈ (did 0).settled.takes) (n : (takeOf 0 2).mints = none) => takes_by_leave (ran_ok h) t n
applies takes_by_leave by fun (h : Goes drawsIn (at_ 2) draws) (t : takeOf 2 0 ∈ (did 2).settled.takes) (n : (takeOf 2 0).mints = none) => takes_by_leave (ran_ok h) t n
-- By an issuer who signs, and by one that is a thing
applies made_by_leave by fun (h : Goes makesIn (at_ 1) makes) (t : takeOf 1 0 ∈ (did 1).settled.takes) (n : (takeOf 1 0).mints = some ⟨coin.resourceId, none⟩) => made_by_leave (ran_ok h) t n
applies made_by_leave by fun (h : Goes drawsIn (at_ 2) draws) (t : takeOf 2 1 ∈ (did 2).settled.takes) (n : (takeOf 2 1).mints = some seat) => made_by_leave (ran_ok h) t n
applies issuer_decides_supply by fun (h : Goes makesIn (at_ 1) makes) (m : ((at_ 1).supplyRecord coin.resourceId).totalMinted < ((did 1).next.supplyRecord coin.resourceId).totalMinted) =>
  issuer_decides_supply (ran_ok h) m
applies supply_moved by fun (h : Goes bringsIn (at_ 3) brings) (w : Whole_) (p : Plays first (script.take 3)) (m : (did 3).next.supplyRecord coin.resourceId ≠ (at_ 3).supplyRecord coin.resourceId) =>
  supply_moved (ran_ok h) (goodAt w p) m
applies definition_stays by fun (h : Goes makesIn (at_ 1) makes) (d : (at_ 1).definition? coin.resourceId = some coin) => definition_stays (ran_ok h) d
applies once_by_leave by fun h : Goes drawsIn (at_ 2) draws => And.intro trivial (once_by_leave (ran_ok h))
applies defined_by_leave by fun (h : Goes bringsIn (at_ 3) brings) (d : pebble ∈ brings.body.definitions) => defined_by_leave (ran_ok h) d

-- What a thing has written, and which program it has
def nobodyHeard : Heard := ⟨⟨.empty, { thing := none, program := .empty, input := .empty, units := 0 }, []⟩, ⟨false, false, [], [], [], none, none⟩, []⟩
def heard_ (i : Nat) : Heard := (did i).heard.getD 0 nobodyHeard
instance (x : Gives) (g : Go) : Decidable (x.gives g) := inferInstanceAs (Decidable (_ ∧ _))
applies answered_by_its_program by fun (h : Goes drawsIn (at_ 2) draws) (x : heard_ 2 ∈ (did 2).heard) => answered_by_its_program (ran_ok h) x
applies state_by_its_word by fun (h : Goes drawsIn (at_ 2) draws) (n : look (did 2).next.said (gate, "count".toUTF8) ≠ look (at_ 2).said (gate, "count".toUTF8)) => state_by_its_word (ran_ok h) n
applies state_by_its_word by fun (h : Goes bringsIn (at_ 3) brings) (n : look (did 3).next.said (gate, .empty) ≠ look (at_ 3).said (gate, .empty)) => state_by_its_word (ran_ok h) n
#guard look last.said (gate, .empty) == some (programName obeysMore) && look last.said (gate, "count".toUTF8) == some (number_ 2)
#guard (did 0).heard.length == 1 && last.laid.length == 1

/-! ## Going over to other laws -/

def oldLaws := named "laws"
def newLaws := named "other laws"
def letIn (laws : Digest32) (convicted : Option Conviction) : Digest32 × AdmittedRecord :=
  (admittedId laws (programName obeys), { laws, module := programName obeys, proof := named "proof", claims := [], marks := [], admittedAtMs := 1, convicted })
/-- The gate is under laws here, and its program was let in under these and maybe under others too. -/
def ruled (admitted : AdmittedMap) : LedgerState := { first with admitted, said := put first.said (gate, .empty) (thingHeader (programName obeys) (some oldLaws)) }
def under := ruled [letIn oldLaws none, letIn newLaws none]
/-- Bob asks the gate, which says that it goes over to `laws`. -/
def moves (laws : Digest32) : TransitionIntent := signedBy "bob" { body "bob" "moves" with
  asks := [{ thing := some gate, program := programName obeys, laws := some oldLaws, nextLaws := some newLaws, units := 1000, input := yes [] [] none (some laws) }] }
def movesIn := context 5000
def moved := ran movesIn under (moves newLaws)
#guard look moved.next.said (gate, .empty) == some (programName obeys ++ newLaws)
#guard (transition movesIn (ruled [letIn oldLaws none]) (moves newLaws)).code == "program:not_admitted"
#guard (transition movesIn (ruled [letIn oldLaws none, letIn newLaws (some ⟨1, [], [], "false"⟩)]) (moves newLaws)).code == "program:convicted"
-- Only to those that the entry names
#guard (transition movesIn (ruled [letIn oldLaws none, letIn newLaws none, letIn (named "third") none]) (moves (named "third"))).code == "ask:beyond"
applies goes_over_to_what_was_let_in by fun (h : Goes movesIn under (moves newLaws)) (x : moved.heard.getD 0 nobodyHeard ∈ moved.heard)
  (c : (moved.heard.getD 0 nobodyHeard).said.becomes.isSome ∨ (moved.heard.getD 0 nobodyHeard).said.laws.isSome)
  (i : afterAnswer (moved.heard.getD 0 nobodyHeard).thing.ask (moved.heard.getD 0 nobodyHeard).said = some (programName obeys, some newLaws)) => goes_over_to_what_was_let_in (ran_ok h) x c i
applies laws_stay by fun (l : (moved.heard.getD 0 nobodyHeard).thing.ask.laws.isSome)
  (i : afterAnswer (moved.heard.getD 0 nobodyHeard).thing.ask (moved.heard.getD 0 nobodyHeard).said = some (programName obeys, some newLaws)) => laws_stay l i

-- What it counts
applies fuel_bounded by fun h : (transition drawsIn (at_ 2) draws).stage ≠ 1 => fuel_bounded h
applies fuel_bounded by fun h : (transition { paysIn with author := none } first forged).stage ≠ 1 => fuel_bounded h
applies fuel_counted by fuel_counted (c := drawsIn) (s := at_ 2) (tx := draws)
-- What an entry shows of another log is paid for by what its body names, once and once more for the thing that is asked
def row_ : ShownPart := ⟨.source "home", coin.resourceId, [⟨[.text "tree", .bytes (whoIs "bob")], none, some (number_ 2)⟩], some 1⟩
def shows_ (n : Nat) : TransitionIntent := signedBy "bob" { draws.body with shows := n }
def showsIn : BatchContext := { drawsIn with shown := [row_, row_] }
applies shown_counted by fun h : (transition showsIn (at_ 2) (shows_ 1000)).stage ≠ 1 => shown_counted h
#guard (transition showsIn (at_ 2) (shows_ showsIn.shownSize)).stage == 6 && 200 < showsIn.shownSize
#guard codeOf (transition showsIn (at_ 2) (shows_ (showsIn.shownSize - 1))) == some ("bounds:shown", 1, (transition drawsIn (at_ 2) draws).fuel + 2 * (showsIn.shownSize - 1))
#guard (transition drawsIn (at_ 2) (shows_ 1000)).fuel == (transition drawsIn (at_ 2) draws).fuel + 2000
def raw : ByteArray := done (encodeLedgerCbor (fields [("body", encodeIntentBody makes.body), ("signatures", .array (makes.signatures.map (nullable .bytes)))]))
def tooMany : BatchContext := { makesIn with bytes := maxCheckable + 1 }
applies bound_holds by bound_holds (c := makesIn) (s := at_ 1) (intent := raw) (whole := true)
applies bound_holds by bound_holds (c := makesIn) (s := at_ 1) (intent := named "nothing") (whole := true)
applies bound_holds by bound_holds (c := tooMany) (s := at_ 1) (intent := raw) (whole := true)
#guard (receive makesIn (at_ 1) raw true).stage == 6 && (receive makesIn (at_ 1) (named "nothing") true).stage == 0 && (receive tooMany (at_ 1) raw true).stage == 0


applies statements_signed by fun h : Goes bringsIn (at_ 3) brings => And.intro trivial (statements_signed (ran_ok h))
#guard (did 3).statements.length == 1

/-! ## Freezing -/

/-- Alice can freeze what others have of these, and has frozen Bob, who has nine. -/
def note : ResourceDescriptor := { asset "note" true (whoIs "alice") .nobody none with freezer := some (whoIs "alice") }
def ofBob : AccountKey := (whoIs "bob", note.resourceId)
def noted : Genesis := { start with resources := start.resources ++ [note], accounts := start.accounts ++ [⟨whoIs "bob", ⟨note.resourceId, none⟩, many 9⟩] }
def warm : LedgerState := done (genesisState noted)
def freezes : TransitionIntent := ⟨{ body "alice" "freezes" with freezes := [⟨whoIs "bob", ⟨note.resourceId, none⟩, true, named "why"⟩] }, [none]⟩
def cold : LedgerState := (ran paysIn warm freezes).next
/-- Bob may only move them to himself. -/
def takesOwn (to_ : PrincipalId) : TransitionIntent := signedBy "bob" { body "bob" "moves" with
  sources := [.balance ofBob], takes := [{ row := 0, amount := many 4, by_ := whoIs "bob", to_ := .one to_, laid := none }] }
#guard (transition (context 2000) warm (takesOwn (whoIs "carol"))).code == "accepted"
#guard (transition (context 2000) cold (takesOwn (whoIs "carol"))).code == "asset:frozen"
#guard (transition (context 2000) warm (signedBy "bob" { freezes.body with signers := [whoIs "bob"], once := (body "bob" "tries").once })).code == "freeze:not_allowed"
#guard canFreeze note.resourceId && !canFreeze coin.resourceId
theorem ran_cold (h : Works (genesisState noted)) (n : OneName (things warm)) (p : Plays warm [(paysIn, freezes)]) : Good cold := good_run p.run (genesis_sound (works h) n.apart)
def movedBy : Accepted := ran (context 2000) cold (takesOwn (whoIs "bob"))
applies frozen_keeps by fun (h : Goes (context 2000) cold (takesOwn (whoIs "bob"))) (w : Works (genesisState noted)) (n : OneName (things warm)) (p : Plays warm [(paysIn, freezes)])
  (can : canFreeze ofBob.2 = true) (is : (look cold.frozen ofBob).isSome = true) => frozen_keeps (ran_ok h) (ran_cold w n p) can is
def itsTake : Go := movedBy.settled.takes.headD nothingTaken
def itsRow : Rows.Row := movedBy.loaded.rows.headD (Rows.plain 0 0 0)
applies frozen_stays by fun (h : Goes (context 2000) cold (takesOwn (whoIs "bob"))) (t : itsTake ∈ movedBy.settled.takes)
  (f : (takesOwn (whoIs "bob")).body.sources[itsTake.row]? = some (.balance ofBob)) (r : movedBy.loaded.rows[itsTake.row]? = some itsRow)
  (can : canFreeze (holderOf itsRow).2 = true) (is : (look cold.frozen (holderOf itsRow)).isSome = true) (loose : ¬isBound (2000 / 86400000) itsRow) =>
  frozen_stays (ran_ok h) t f rfl r can is loose
applies frozen_by_freezer by fun (h : Goes paysIn warm freezes) (new : look (ran paysIn warm freezes).next.frozen ofBob ≠ look warm.frozen ofBob) => frozen_by_freezer (ran_ok h) new
applies frozen_is_marked by fun (h : Goes paysIn warm freezes) (new : look (ran paysIn warm freezes).next.frozen ofBob ≠ look warm.frozen ofBob) => frozen_is_marked (ran_ok h) new
applies canFreeze_marked by fun h : (named "x").size = 32 => canFreeze_marked (named "x") true h

/-! ## From the bytes of a genesis -/

def at_home : Place := { logId := place, creator := whoIs "alice", domainId := "ledger" }
def rawStart : ByteArray := done <| encodeLedgerCbor <| fields [("things", .array [fields [("state", .array []), ("program", .bytes (programName obeys))]]),
  ("accounts", .array [fields [("owner", .bytes (whoIs "alice")), ("resourceId", .bytes coin.resourceId), ("unit", .null), ("amount", amountBytes 100)]]),
  ("programs", .array [.bytes obeys]),
  ("resources", .array [fields [("kind", .text "fungible"), ("salt", .bytes coin.salt), ("issuer", .bytes coin.issuerPrincipalId), ("freezer", .null), ("maxSupply", amountBytes 200), ("mintedBy", .text "issuer"),
    ("metadataDigest", .bytes coin.metadataDigest), ("displayDecimals", .uint 0)]])]
def started : LedgerState := done (startLedger at_home rawStart)
applies start_sound by fun (h : Works (startLedger at_home rawStart)) (n : OneName (things started)) => start_sound (works h) n.apart
def paysOnce : Script := [(paysIn, pays)]
applies never_too_much by fun (h : Works (startLedger at_home rawStart)) (r : Plays started paysOnce) (d : (after_ started paysOnce).definition? coin.resourceId = some coin) (m : coin.maxSupply = some (many 200)) =>
  never_too_much (works h) r.run d m

/-! ## Votes -/

def seats : List Nat := [0, 1, 2, 3, 4, 5, 6]
applies weighted_quorum_intersection by weighted_quorum_intersection seats (fun _ => 1) (fun x => x < 5) (fun x => 1 < x) 5 2
applies demanded_is_held by demanded_is_held seats (fun _ => 1) (fun x => x < 3) (fun x => x < 2)
applies held_is_demanded by fun a b (h : ∀ x ∈ seats, decide (x < 5) = true → decide (x < 2) = false → decide (2 ≤ x) = true) =>
  held_is_demanded seats (fun _ => 1) (fun x => x < 5) (fun x => 2 ≤ x) (fun x => x < 2) a b h
applies demanded_fit by demanded_fit seats (fun _ => 1) [10, 20] id (fun x e => x < 4 || e == 10) 30

/-- Seven vote for one place, and the last of them lies: entry 1 to the first device, 2 to the second, which hasn't heard seat 0 yet. -/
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
/-- One topic: after nothing comes the entry of 5, after that the one of 7. -/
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

/-! ## Free units per window (`Allowance.spend`) -/
def allowWin : Nat := 2592000000
def allowAt : Nat := 1798074813436
def allowS1 : Allowance.Spent := { row := some ⟨allowAt / allowWin, 3⟩, free := 3, left := 97, again := (allowAt / allowWin + 1) * allowWin }
def allowS2 : Allowance.Spent := { row := some ⟨allowAt / allowWin, 7⟩, free := 4, left := 93, again := (allowAt / allowWin + 1) * allowWin }
def allowS0 : Allowance.Spent := { row := some ⟨allowAt / allowWin, 3⟩, free := 0, left := 97, again := (allowAt / allowWin + 1) * allowWin }
def allowNext : Allowance.Spent := { row := some ⟨allowS1.again / allowWin, 5⟩, free := 5, left := 95, again := (allowS1.again / allowWin + 1) * allowWin }
theorem allowRun : Allowance.Run allowWin 100 none 0 [(allowAt / allowWin, 3), (allowAt / allowWin, 4)] allowS2.row :=
  .step (by decide) (by decide : Allowance.spend none allowAt 3 allowWin 100 = some allowS1)
    (.step (by decide) (by decide : Allowance.spend allowS1.row allowAt 4 allowWin 100 = some allowS2) .nil)
applies Allowance.row_roundtrip by Allowance.row_roundtrip (r := ⟨693, 7⟩)
applies Allowance.spend_bounds by Allowance.spend_bounds (row := none) (at_ := allowAt) (units := 3) (window := allowWin) (most := 100) (s := allowS1)
applies Allowance.spend_zero_unchanged by Allowance.spend_zero_unchanged (row := allowS1.row) (at_ := allowAt) (window := allowWin) (most := 100) (s := allowS0)
applies Allowance.spend_same_window_additive by Allowance.spend_same_window_additive (row := none) (at₁ := allowAt) (at₂ := allowAt) (u₁ := 3) (u₂ := 4) (window := allowWin) (most := 100) (s₁ := allowS1) (s₂ := allowS2)
applies Allowance.spend_next_window_resets by Allowance.spend_next_window_resets (row := none) (at₁ := allowAt) (at₂ := allowS1.again) (u₁ := 3) (u₂ := 5) (window := allowWin) (most := 100) (s₁ := allowS1) (s₂ := allowNext)
applies Allowance.spend_window_cap by Allowance.spend_window_cap allowRun (allowAt / allowWin)

/-! ## Who pays for work (`Enter.lean`)

Bob writes the entry of what others signed, and pays: a coin for each thousand units or part of his share. -/
def costs (price units : Nat) (small : price < 2 ^ 256 := by decide) : Fees := ⟨gate, coin.resourceId, ⟨price, small⟩, some ⟨units, 1000000, "writer", 86400000⟩⟩
def bobPays (most : Nat) (seat : Option Seat := none) (small : most < 2 ^ 256 := by decide) : PaysFee := ⟨whoIs "bob", ⟨most, small⟩, seat, none⟩
/-- What Alice signed, when Bob brings it. -/
def forAlice : TransitionIntent := signedBy "alice" pays.body
def broughtIn (f : Fees) (p : PaysFee) : BatchContext := { context 1000 with author := some (whoIs "bob"), fees := some f, pays := some p }
/-- As the start is, but Bob has money for the fee and the ledger knows his seat. -/
def rich : LedgerState := { first with accounts := setBalance first.accounts (whoIs "bob", coin.resourceId) (10 ^ 12), seats := [(whoIs "bob", 7, 5000)] }
def dear := broughtIn (costs 3 1000) (bobPays (10 ^ 10))
def shared := broughtIn (costs 3 10000) (bobPays (10 ^ 10) (some ⟨none, 7⟩))
def unsignedOne : TransitionIntent := { forAlice with signatures := [some (signed (whoIs "bob") (named "x"))] }
def owedOf (e : Entered) : Nat := (e.owed.map (·.due)).getD 0
def codeAt (e : Entered) : String × Nat := (e.outcome.code, e.outcome.stage)
-- It costs its price, for a refused one too, and less by what is free
#guard codeAt (enter dear rich forAlice) == ("accepted", 6) && owedOf (enter dear rich forAlice) == 3 * dear.count forAlice.body
#guard codeAt (enter dear rich unsignedOne) == ("auth:invalid_signature", 2) && owedOf (enter dear rich unsignedOne) == 3 * dear.count forAlice.body
#guard codeAt (enter shared rich forAlice) == ("accepted", 6) && owedOf (enter shared rich forAlice) == 3 * (dear.count forAlice.body - 10000)
#guard codeAt (enter dear first forAlice) == ("fee:not_covered", 1)
#guard codeAt (enter (broughtIn (costs 3 1000) (bobPays 5)) rich forAlice) == ("fee:above_most", 1)
#guard codeAt (enter { dear with pays := none } rich forAlice) == ("fee:not_offered", 1)
#guard codeAt (enter { dear with fees := none } rich forAlice) == ("fee:not_taken", 1)
#guard codeAt (enter { dear with author := some (whoIs "carol") } rich forAlice) == ("fee:not_by_author", 1)

-- Whoever names a seat that isn't theirs is refused, however much they would pay
#guard codeAt (enter (broughtIn (costs 3 10000) (bobPays (10 ^ 10) (some ⟨none, 8⟩))) rich forAlice) == ("fee:not_a_member", 1)
#guard codeAt (enter shared { rich with seats := [(whoIs "bob", 7, 999)] } forAlice) == ("fee:not_a_member", 1)
/-- Carol writes the entry, and Bob signed that he pays for it. -/
def bobAgrees (number : Nat) (most : Nat := 10 ^ 10) : PaysFee :=
  let on := feePayload forAlice.body.logId forAlice.body.domainId (done (txId forAlice.body)) (10 ^ 10) number
  { by_ := whoIs "carol", most := ⟨most % 2 ^ 256, Nat.mod_lt _ (by decide)⟩, seat := none, agreed := some ⟨whoIs "bob", number, signed (whoIs "bob") on⟩ }
def forBob (p : PaysFee) : BatchContext := { broughtIn (costs 3 1000) p with author := some (whoIs "carol") }
def agreedDue : Nat := 3 * (forBob (bobAgrees 0)).count forAlice.body
#guard codeAt (enter (forBob (bobAgrees 0)) rich forAlice) == ("accepted", 6) && owedOf (enter (forBob (bobAgrees 0)) rich forAlice) == agreedDue
#guard agreedDue == 3 * (dear.count forAlice.body + 5000)
-- Not for more than he signed, and under no number that was there or is far off
#guard codeAt (enter (forBob (bobAgrees 0 (10 ^ 11))) rich forAlice) == ("fee:not_agreed", 1)
#guard codeAt (enter (forBob (bobAgrees 0)) { rich with agreed := [(whoIs "bob", ⟨1, [0]⟩)] } forAlice) == ("fee:other_number", 1)
#guard codeAt (enter (forBob (bobAgrees 64)) rich forAlice) == ("fee:other_number", 1)
#guard codeAt (enter (forBob (bobAgrees 63)) rich forAlice) == ("accepted", 6)

def owes (e : Entered) : Owed := e.owed.getD ⟨.empty, .empty, .empty, 0, none, none, none⟩
theorem owes_ {e : Entered} (h : e.owed.isSome) : e.owed = some (owes e) := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp h; simp [owes, ho]
theorem not_accepted {o : Outcome} (h : (accepted o).isNone) : ∀ a, o ≠ .accepted a := fun a e => by rw [e] at h; cases h
applies never_dearer by fun h : (enter dear rich unsignedOne).owed.isSome => never_dearer (owes_ h)
applies never_dearer by fun h : (enter shared rich forAlice).owed.isSome => never_dearer (owes_ h)
applies refused_leaves_payment by fun h : (accepted (enter dear rich unsignedOne).outcome).isNone => refused_leaves_payment (not_accepted h)
applies refused_leaves_payment by fun h : (accepted (enter dear first forAlice).outcome).isNone => refused_leaves_payment (not_accepted h)
applies no_work_unpaid by fun (f : dear.fees.isSome) (h : (enter dear rich unsignedOne).outcome.stage ≠ 1) => no_work_unpaid f h
applies never_dearer by fun h : (enter (forBob (bobAgrees 0)) rich forAlice).owed.isSome => never_dearer (owes_ h)
instance : Inhabited Owed := ⟨⟨.empty, .empty, .empty, 0, none, none, none⟩⟩
def signedOwed : Result Owed := owe (forBob (bobAgrees 0)) (costs 3 1000) (bobAgrees 0) rich 30000
def nothingOwed : Result Owed := owe (forBob (bobAgrees 0)) (costs 3 0) (bobAgrees 0) (rich.paid (done signedOwed)) 0
applies agreed_once by fun (h : Works signedOwed) (taken : (done signedOwed).due ≠ 0) (again : Works nothingOwed) =>
  agreed_once (works h) taken (a := ⟨whoIs "bob", 0, ((bobAgrees 0).agreed.map (·.signature)).getD .empty⟩) rfl (.nil _) (works again) rfl
/-- What Bob's share comes to. -/
def shareOwed : Result Owed := owe shared (costs 3 10000) (bobPays (10 ^ 10) (some ⟨none, 7⟩)) rich 30000
applies free_is_shared by fun (h : Works shareOwed) (less : (done shareOwed).due < 30000 * (costs 3 10000).price.val) => free_is_shared (works h) less
applies paid_balance by fun h : (done shareOwed).due ≤ balanceOf rich.accounts ((done shareOwed).by_, (done shareOwed).asset) => paid_balance (s := rich) (done shareOwed) h (whoIs "bob", coin.resourceId)
-- A refused entry that paid, and then nothing: a history of one payment
applies entered_run by fun h : (accepted (enter dear rich unsignedOne).outcome).isNone =>
  entered_run (txs := []) (os := []) (.nil (enter dear rich unsignedOne).state) fun a e => absurd e (not_accepted h a)
/-- Alice's payment once more, now that the ledger takes fees: it is refused for good, and costs Bob nothing. -/
def feesNow : BatchContext := { dear with effectiveTimeMs := paysIn.effectiveTimeMs }
applies entered_for_good by fun (h : Plays (at_ 1) rest) (t : ∀ x ∈ (at_ 1).timed, x.2.period ≤ feesNow.effectiveTimeMs / 60000 / oncePeriod + 1)
  (f : Forward feesNow.effectiveTimeMs (steps (at_ 1) rest)) (b : ∀ x ∈ steps (at_ 1) rest, x.context.effectiveTimeMs ≤ 9000) (l : feesNow.effectiveTimeMs ≤ 9000)
  (no : (accepted (enter feesNow (at_ 1) forAlice).outcome).isNone) (good : (enter feesNow (at_ 1) forAlice).lasts = true) =>
  entered_for_good ⟨h.run, timely_ t, f, b, l⟩ (not_accepted no) good (did 0)

end Checks
