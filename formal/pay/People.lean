import UiKit
open Ui

/-! # Who can be paid here: everybody says once which passkey is theirs (Spec 19 §3) -/

namespace People
open UiKit (Plain Explained UNREADABLE)

structure Person where
  who : String
  /-- The principal of their passkey's key in this log's ledger, in hex. -/
  key : String
  name : String
  deriving DecidableEq, BEq
structure State where
  people : List Person
  /-- The passkey in use on this device, which only the device knows. On the log it is empty. -/
  mine : String := ""
  deriving DecidableEq, BEq
/-- "I am paid at this key, and called so." Another one takes its place. -/
structure Command where
  key : String
  name : String
  deriving DecidableEq, BEq

def hexDigit (b : UInt8) : Bool := (48 ≤ b.toNat && b.toNat ≤ 57) || (97 ≤ b.toNat && b.toNat ≤ 102)
def isKey (k : String) : Bool := k.toByteArray.data.toList.length = 64 && k.toByteArray.data.toList.all hexDigit
def isName (n : String) : Bool := n ≠ "" && n.toByteArray.data.toList.length ≤ 60 && safeText n
/-- Nobody else has it already. -/
def isFree (people : List Person) (who key : String) : Bool := people.all fun p => p.who = who || p.key ≠ key

def Command.ok (people : List Person) (who : String) (c : Command) : Bool := isKey c.key && isName c.name && isFree people who c.key
def State.known (s : State) (who : String) (c : Command) : Bool := s.people.any fun p => p.who = who && p.key = c.key && p.name = c.name

/-- All of it stands on the Guard's sheet, and the key can only be that of the passkey in use here. -/
def means (s : State) (me : Reader) (c : Command) : Option Sentence :=
  if c.key = s.mine ∧ c.ok s.people me.who = true ∧ s.known me.who c = false then
    some ⟨.sheet, "Let people here pay you", [⟨"They see you as", c.name⟩, ⟨"Your passkey\u2019s number", c.key⟩], some "Let them"⟩
  else none

/-- Why it can't be said. -/
def why (s : State) (me : Reader) (c : Command) : String :=
  if c.key ≠ s.mine then "Only the passkey in use here can be given"
  else if !isKey c.key then "This device has no passkey for this page yet"
  else if c.name = "" then "Say what you are called"
  else if !safeText c.name then UNREADABLE
  else if !isName c.name then "That name is too long"
  else if !isFree s.people me.who c.key then "Somebody else here is paid at this passkey already"
  else "People here see you so already"
theorem why_plain (s : State) (me : Reader) (c : Command) : Plain (why s me c) := by
  unfold why; plain_reasons

def rules : Rules where
  State := State
  Command := Command
  means := means
  why s me c := some (why s me c)
  start := ⟨[], ""⟩
  apply s tx c := if c.ok s.people tx.who then .ok { s with people := s.people.filter (·.who ≠ tx.who) ++ [⟨tx.who, c.key, c.name⟩] } else .error "This can\u2019t stand here"

/-- **Nobody has to guess:** as long as it can't be said, why stands beside it. -/
theorem explained : Explained rules.toWorld := UiKit.explained rfl why_plain

/-- **On any log, whoever wrote what: each person stands there once, and no two have one key.** So whoever is paid by their name is the one who said so. -/
def InOrder (s : State) : Prop := s.people.Pairwise fun p q => p.who ≠ q.who ∧ p.key ≠ q.key
theorem in_order (log : List (Entry rules)) : InOrder (rules.after log) := by
  refine Rules.always InOrder List.Pairwise.nil (fun s tx c t good h => ?_) log
  simp only [rules] at h
  split at h
  · rename_i ok
    cases h
    simp only [Command.ok, Bool.and_eq_true] at ok
    refine List.pairwise_append.mpr ⟨good.filter _, List.pairwise_singleton _ _, fun p hp q hq => ?_⟩
    cases List.mem_singleton.mp hq
    obtain ⟨there, other⟩ := List.mem_filter.mp hp
    have other : p.who ≠ tx.who := by simpa using other
    have free := List.all_eq_true.mp ok.2 p there
    simp only [Bool.or_eq_true, decide_eq_true_eq] at free
    exact ⟨other, free.resolve_left other⟩
  · cases h

/-- **Nobody says for somebody else where they are paid:** an entry of one person leaves all others as they are. -/
theorem others_stay (s t : State) (tx : Tx) (c : Command) (h : rules.apply s tx c = .ok t) (p : Person) (other : p.who ≠ tx.who) : p ∈ t.people ↔ p ∈ s.people := by
  simp only [rules] at h
  split at h
  · cases h
    simp only [List.mem_append, List.mem_filter, List.mem_singleton, decide_eq_true_eq, ne_eq]
    constructor
    · rintro (⟨there, _⟩ | rfl)
      · exact there
      · exact absurd rfl other
    · exact fun there => .inl ⟨there, other⟩
  · cases h

/-- **Same words, same effect:** the sheet has all of the command on it. -/
theorem same_effect : rules.SameEffect := by
  intro s tx lang c₁ c₂ w h₁ h₂
  simp only [rules, means] at h₁ h₂
  split at h₁ <;> try cases h₁
  split at h₂ <;> try cases h₂
  simp only [Option.some.injEq, Sentence.mk.injEq, List.cons.injEq, Field.mk.injEq, true_and, and_true] at h₂
  obtain ⟨k₁, n₁⟩ := c₁; obtain ⟨k₂, n₂⟩ := c₂
  simp only at h₂
  obtain ⟨rfl, rfl⟩ := h₂
  rfl

/-- **What goes out is the key of the passkey in use here**, whatever the app sends. -/
theorem only_mine {s : State} {me : Reader} {c : Command} {w : Sentence} (h : means s me c = some w) : c.key = s.mine := by
  simp only [means] at h
  split at h
  · rename_i ok; exact ok.1
  · cases h

def promise : HistoryLaw rules := quiet rules

structure Model where
  name : String
  trouble : Option String
inductive Happens
  | typed (name : String)
  | cleared

def next (_ : Known rules) (m : Model) : Happens → Model
  | .typed n => ⟨n, none⟩
  | .cleared => { m with trouble := none }
def answered (m : Model) (_ : Command) (why : Option String) : Model := { m with trouble := why }

def view (k : Known rules) (m : Model) : View Happens Command :=
  <Container maxWidth="sm">
    <Card variant="outlined">
      <CardHeader title="Let people here pay you" subheader="They find you by your name"/>
      <CardContent>
        <TextField label="Your name" value={m.name} onChange={.typed} fullWidth={true}/>
        {.when m.trouble.isSome <Alert severity="error"><AlertTitle>Not done</AlertTitle>{m.trouble.getD ""}</Alert>}
      </CardContent>
      <CardActions><Button variant="contained" sendSheet={Command.mk k.state.mine m.name} after={.cleared}>Go on</Button></CardActions>
    </Card>
  </Container>

def app : App rules where
  Model := Model
  Happens := Happens
  start := ⟨"", none⟩
  next := next
  answered := answered
  view := view

theorem silent : app.Quiet := fun k m => by
  show (view k m).links = [] ∧ (view k m).fetches = []
  unfold view
  cases m.trouble <;> simp [ui, View.when]
/-- **The app keeps the whole-history law.** -/
theorem keeps : app.KeepsHistory promise := silent.keeps

/-! It says something: a fitting command goes through, and each kind that doesn't fit is refused. -/
section
private def a := "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
private def b := "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
private def ada : State := ⟨[⟨"ann", a, "Ada"⟩], b⟩
private def takes (who : String) (c : Command) : Bool := (rules.apply ada ⟨"d", who, "1", 0⟩ c).toOption.isSome
example : (means ada ⟨"bob", "en"⟩ ⟨b, "Bea"⟩).isSome = true := by decide +kernel
example : [means ada ⟨"bob", "en"⟩ ⟨a, "Bea"⟩, means ada ⟨"bob", "en"⟩ ⟨b, ""⟩, means ada ⟨"bob", "en"⟩ ⟨b, "Bea\u200d "⟩] = [none, none, none] := by decide +kernel
example : [takes "bob" ⟨b, "Bea"⟩, takes "bob" ⟨a, "Bea"⟩, takes "ann" ⟨a, "Ann"⟩, takes "bob" ⟨"bb", "Bea"⟩] = [true, false, true, false] := by decide +kernel
end

end People
/-- info: 'People.keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms People.keeps
/-- info: 'People.in_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms People.in_order
/-- info: 'People.same_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms People.same_effect
/-- info: 'People.explained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms People.explained
