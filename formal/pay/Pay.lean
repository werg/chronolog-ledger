import Ui
import ChronologLedger.Types
open Ui

/-! # An app over a ledger: somebody's money, and paying others with it -/

namespace Pay
open ChronologLedger

/-- An amount in words, with two places after the point. -/
def amount (n : Nat) : String := (n / 100).repr ++ "." ++ (n / 10 % 10).repr ++ (n % 10).repr

def digit? (c : UInt8) : Option Nat := if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48) else none
/-- Reads an amount that somebody typed: `12`, `12.5` or `12.50`. Nothing else is one. 46 is the point. -/
def whole : List UInt8 → Nat → Option Nat
  | [], n => some (n * 100)
  | [46, a], n => (digit? a).map fun a => n * 100 + a * 10
  | [46, a, b], n => (digit? a).bind fun a => (digit? b).map fun b => n * 100 + a * 10 + b
  | c :: cs, n => (digit? c).bind fun d => whole cs (n * 10 + d)
def typed (s : String) : Option Nat := match s.toByteArray.data.toList with
  | [] | 46 :: _ => none
  | cs => whole cs 0

-- ---- What the owner of a log fixes: what there is to know, what can be sent, as which bytes, and what that means

structure Person where
  /-- Who that is on the ledger. -/
  key : ByteArray
  /-- The same, as a text. -/
  id : String
  name : String
  has : Nat
  /-- What of it is final. -/
  final : Nat
/-- What is paid with: what it is called, and which asset of which ledger that is. -/
structure Currency where
  name : String
  logId : ByteArray
  domainId : String
  asset : ByteArray
structure State where
  me : Person
  others : List Person
  currency : Currency
structure Payment where
  to : ByteArray
  much : Nat

/-- Where the money is: on which ledger, which asset, and whose. -/
structure Where where
  logId : Digest32
  domainId : String
  asset : ResourceId
  me : PrincipalId
/-- What the app shows and what it pays with are the same money. -/
def State.at_ (s : State) : Where := ⟨s.currency.logId, s.currency.domainId, s.currency.asset, s.me.key⟩

/-- The transition that a payment is. There is nothing in it but the payment. -/
def Payment.body (at_ : Where) (to : PrincipalId) (much : U256) (once : Digest32) : IntentBody :=
  { logId := at_.logId, domainId := at_.domainId, validUntilMs := (untilMinute once).map (· * 60000), once := ⟨at_.me, once⟩, signers := [at_.me],
    sources := [.balance (at_.me, at_.asset)], takes := [⟨0, much, at_.me, .one to, none⟩] }
def Payment.bytes (at_ : Where) (p : Payment) (once : Digest32) : Option ByteArray :=
  if h : p.much < 2^256 then (encodeLedgerCbor (encodeIntentBody (body at_ p.to ⟨p.much, h⟩ once))).toOption else none

def rules : Signed where
  State := State
  Command := Payment
  bytes s p once := p.bytes s.at_ once

def sentence (s : State) (to : Person) (much : Nat) : String := "Pay " ++ amount much ++ " " ++ s.currency.name ++ " to " ++ to.name
/-- Nobody else is called that. -/
def State.only (s : State) (p : Person) : Bool := s.others.all fun q => decide (q.name = p.name → q.key = p.key)

/-- **What it means that somebody pays**, in whichever app: just that stood on what they pressed, they have that much as far as is known, and the name says who gets it. -/
def promise : Promise rules := fun k _ words p =>
  ∃ who ∈ k.state.others, who.key = p.to ∧ words = [sentence k.state who p.much] ∧ 0 < p.much ∧ p.much ≤ k.state.me.has ∧ ∀ q ∈ k.state.others, q.name = who.name → q.key = who.key

-- ---- What somebody has before them

inductive Stage | home | whom | much (to : String)
inductive Became | waiting | done | refused (why : String)
structure Last where
  what : String
  became : Became
structure Model where
  step : Stage := .home
  typed : String := ""
  /-- What was sent last, until they go on from there. -/
  last : Option Last := none
inductive Happens
  | go (s : Stage)
  | type (s : String)
  | pay (to : Person) (much : Nat)
  | nothing

/-- What a payment comes to: nothing, unless there is enough for it and it is plain who gets it. -/
def offer (s : State) (to typed_ : String) : Option (Person × Nat) := match s.others.find? (·.id = to), typed typed_ with
  | some who, some n => if 0 < n ∧ n ≤ s.me.has ∧ s.only who then some (who, n) else none
  | _, _ => none

abbrev V := View Happens
def say (tone : Tone) (s : String) : V := .use text ⟨tone, s⟩ (nomatch ·) .nothing
def put (l : Layout) (xs : List V) : V := .use box ⟨l⟩ (nomatch ·) (.all xs)
def press (label : String) (look : Look) (enabled : Bool) (e : Happens) : V := .use button ⟨label, look, enabled⟩ (fun _ => some e) .nothing

def State.money (s : State) (n : Nat) : String := amount n ++ " " ++ s.currency.name
def settled (s : State) : String := if s.me.has = s.me.final then "All of it is final" else s.money s.me.final ++ " of it is final so far"

def homeView (s : State) : V := .all [
  put .card [say .quiet "Your balance", say .title (s.money s.me.has), say .quiet (settled s), press "Pay someone" .main true (.go .whom)],
  .use table ⟨"Everyone", [⟨"name", "Name", false⟩, ⟨"has", "Balance", true⟩], s.others.map fun p => ⟨p.id, [p.name, s.money p.has]⟩, none⟩
    (fun | .opened id => some (.go (.much id)) | .sorted _ => none) .nothing]
def whomView (s : State) : V := put .card [
  say .title "Whom do you want to pay?",
  .use items ⟨"People", s.others.map fun p => ⟨p.id, p.name, some (s.money p.has)⟩⟩ (fun | .opened id => some (.go (.much id))) .nothing,
  press "Back" .quiet true (.go .home)]
def muchView (s : State) (to typed_ : String) : V := put .card [
  say .title "How much?", say .quiet ("You have " ++ s.money s.me.has),
  .use field ⟨"Amount", .line, typed_, none, none, true⟩ (fun | .typed t => some (.type t) | .entered => none) .nothing,
  (match offer s to typed_ with
    | some (who, n) => press (sentence s who n) .main true (.pay who n)
    | none => press "Enter an amount that you have" .main false .nothing),
  press "Back" .quiet true (.go .home)]
def lastView (l : Last) : V := put .card [
  .use note (match l.became with | .waiting => ⟨.plain, "Sending", l.what⟩ | .done => ⟨.good, "Done", l.what⟩ | .refused why => ⟨.bad, "Not done: " ++ l.what, why⟩) (nomatch ·) .nothing,
  press "OK" .main true (.go .home)]

def view (k : Known rules) (m : Model) : V := .use frame ⟨"Money", some k.state.me.name⟩ (nomatch ·) (match m.last, m.step with
  | some l, _ => lastView l
  | none, .home => homeView k.state
  | none, .whom => whomView k.state
  | none, .much to => muchView k.state to m.typed)

def next (k : Known rules) (m : Model) : Happens → Model × Option Payment
  | .go s => ({ step := s }, none)
  | .type s => ({ m with typed := s }, none)
  | .pay to much => ({ last := some ⟨sentence k.state to much, .waiting⟩ }, some ⟨to.key, much⟩)
  | .nothing => (m, none)

def app : App rules where
  Model := Model
  Happens := Happens
  start := {}
  next := next
  answered m _ why := { m with last := m.last.map fun l => { l with became := match why with | none => .done | some why => .refused why } }
  view := view

/-- Only what there is enough for can be offered, to somebody there is. -/
theorem offer_is {s : State} {to t : String} {who : Person} {n : Nat} (h : offer s to t = some (who, n)) :
    who ∈ s.others ∧ typed t = some n ∧ 0 < n ∧ n ≤ s.me.has ∧ ∀ q ∈ s.others, q.name = who.name → q.key = who.key := by
  unfold offer at h
  split at h
  · rename_i found is
    split at h
    · rename_i ok; cases h
      exact ⟨List.mem_of_find?_eq_some found, is, ok.1, ok.2.1, fun q hq e => by simpa [e] using List.all_eq_true.mp ok.2.2 q hq⟩
    · cases h
  · cases h

/-- The one thing on the screen from which something is sent. -/
theorem sends {k : Known rules} {m : Model} {words : List String} {e : Happens} {p : Payment} (did : (view k m).Did words e) (sent : (next k m e).2 = some p) :
    m.last = none ∧ ∃ to who, m.step = .much to ∧ offer k.state to m.typed = some (who, p.much) ∧ who.key = p.to ∧ words = [sentence k.state who p.much] := by
  parts [view] at did
  rcases did with ⟨ev, _⟩ | did
  · exact nomatch ev
  split at did
  · parts [lastView, put, press] at did
    rcases did with ⟨ev, _⟩ | ⟨ev, _⟩ | ⟨ev, a, o⟩
    · exact nomatch ev
    · exact nomatch ev
    · cases o; cases sent
  · parts [homeView, put, press, say] at did
    rcases did with (⟨ev, _⟩ | ⟨ev, _⟩ | ⟨ev, _⟩ | ⟨ev, _⟩ | ⟨ev, a, o⟩) | ⟨ev, a, o⟩
    all_goals (cases ev <;> cases o <;> cases sent)
  · parts [whomView, put, press, say] at did
    rcases did with ⟨ev, _⟩ | ⟨ev, _⟩ | ⟨ev, a, o⟩ | ⟨ev, a, o⟩
    all_goals (cases ev <;> cases o <;> cases sent)
  · rename_i to none_ step
    parts [muchView, put, press, say] at did
    rcases did with ⟨ev, _⟩ | ⟨ev, _⟩ | ⟨ev, _⟩ | ⟨ev, a, o⟩ | did | ⟨ev, a, o⟩
    · exact nomatch ev
    · exact nomatch ev
    · exact nomatch ev
    · cases ev <;> cases o; cases sent
    · split at did
      · rename_i who n is
        parts [] at did
        obtain ⟨ev, a, o⟩ := did
        cases o; cases sent
        exact ⟨none_, to, who, step, is, rfl, (Ui.on_some a).2⟩
      · parts [] at did
        obtain ⟨ev, a, o⟩ := did
        cases o; cases sent
    · cases o; cases sent

/-- **The app keeps the promise.** This is what a release has to come with. -/
theorem keeps : app.Keeps promise := fun k m words e p did sent => by
  obtain ⟨_, _, who, _, can, key, words⟩ := sends did sent
  obtain ⟨there, _, some_, enough, name⟩ := offer_is can
  exact ⟨who, there, key, words, some_, enough, name⟩

-- ---- What this app does besides

/-- **Pressing twice pays once.** After a payment was sent nothing on the screen sends another, until they went on and entered it anew. -/
theorem no_second {k : Known rules} {m : Model} {words : List String} {e : Happens} (was : m.last ≠ none) (did : (view k m).Did words e) : (next k m e).2 = none := by
  cases h : (next k m e).2 with
  | none => rfl
  | some p => exact absurd (sends did h).1 was
theorem sent_stays {k : Known rules} {m : Model} {e : Happens} (h : (next k m e).2 ≠ none) : (next k m e).1.last ≠ none := by
  cases e <;> simp [next] at h ⊢

/-- **What is paid is what stands in the field.** -/
theorem paid_as_typed {k : Known rules} {m : Model} {words : List String} {e : Happens} {p : Payment} (did : (view k m).Did words e) (sent : (next k m e).2 = some p) :
    typed m.typed = some p.much ∧ (view k m).Says m.typed := by
  obtain ⟨none_, to, who, step, can, _⟩ := sends did sent
  refine ⟨(offer_is can).2.1, ?_⟩
  shown [view]
  simp only [none_, step, muchView, put]
  shown []

end Pay
