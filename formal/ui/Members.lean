import Ui
open Ui

/-! # Who is on a page, and an owner's removing somebody from it (Spec 19 §4) -/

namespace Members

structure Person where
  /-- Their account, by which the log knows all of their devices. -/
  who : String
  /-- What they call themselves, so it may be anything. -/
  name : String
structure State where
  /-- Whoever looks at it may remove people. -/
  admin : Bool
  /-- Those that can be removed. -/
  people : List Person
/-- They are out, with all of their devices. -/
structure Command where
  who : String
  deriving DecidableEq

/-- Nobody hides behind a name that can't be shown. -/
def Person.called (p : Person) : String := if p.name ≠ "" ∧ safeText p.name = true then p.name else "Somebody without a name that can be shown"

/-- `also`: what else they lose on this page. -/
def sentence (also : List Field) (p : Person) (who : String) : Sentence :=
  ⟨.sheet, "Remove somebody from this page", ⟨"Who", p.called⟩ :: ⟨"Their number", who⟩ :: ⟨"What it does", "Their devices are out at once, and stay out until somebody lets them back in"⟩ :: also, some "Remove them", "en"⟩
def means (also : List Field) (s : State) (me : String) (c : Command) : Option Sentence :=
  if s.admin = true ∧ c.who ≠ me then (s.people.find? (·.who = c.who)).map (sentence also · c.who) else none

def acts (also : List Field) : Acts where
  State := State
  Command := Command
  means := means also

/-- **Same words, same act:** whose number stands there is who is removed. -/
theorem same_effect (also : List Field) : (acts also).SameEffect := by
  intro s me c₁ c₂ w h₁ h₂
  simp only [acts, means] at h₁ h₂
  split at h₁ <;> try cases h₁
  split at h₂ <;> try cases h₂
  obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨q, _, e⟩ := Option.map_eq_some_iff.mp h₂
  simp only [sentence, Sentence.mk.injEq, List.cons.injEq, Field.mk.injEq, true_and, and_true] at e
  cases c₁; cases c₂
  exact congrArg Command.mk e.2.symm

/-- **Only somebody who may, only somebody who is there, and never themselves.** -/
theorem only_admin {also : List Field} {s : State} {me : String} {c : Command} {w : Sentence} (h : means also s me c = some w) :
    s.admin = true ∧ c.who ≠ me ∧ ∃ p ∈ s.people, p.who = c.who := by
  simp only [means] at h
  split at h
  · rename_i ok
    obtain ⟨p, found, _⟩ := Option.map_eq_some_iff.mp h
    exact ⟨ok.1, ok.2, p, List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩
  · cases h

/-- **Whatever somebody calls themselves, they can be removed.** -/
theorem anybody {also : List Field} {s : State} {me : String} {p : Person} (may : s.admin = true) (there : p ∈ s.people) (other : p.who ≠ me) :
    (means also s me ⟨p.who⟩).isSome = true := by
  simp only [means, may, true_and, if_pos other, Option.isSome_map, List.find?_isSome]
  exact ⟨p, there, by simp⟩

structure Model where
  trouble : Option String := none
inductive Happens
  | sending

/-- Nobody removes themselves. -/
def State.others (s : State) (me : String) : List Person := s.people.filter (·.who ≠ me)
def view (also : List Field) (k : Known (acts also)) (m : Model) : View Happens Command :=
  .when (k.state.admin && !(k.state.others k.me).isEmpty) <Container maxWidth="sm" sx={{py: 3}}>
    <Card variant="outlined">
      <CardHeader title="Who is here" subheader="Whoever you remove is out at once"/>
      {.when m.trouble.isSome <CardContent><Alert severity="error"><AlertTitle>Not done</AlertTitle>{m.trouble.getD ""}</Alert></CardContent>}
      <List>{.each (k.state.others k.me) (·.who) fun p =>
        <ListItem><ListItemText primary={p.called}/>
          <Button size="small" sendSheet={Command.mk p.who} after={.sending}>Remove</Button></ListItem>}</List>
    </Card>
  </Container>

def app (also : List Field) : App (acts also) where
  Model := Model
  Happens := Happens
  start := {}
  next _ m | .sending => { m with trouble := none }
  answered m _ why := { m with trouble := why }
  view := view also

theorem silent (also : List Field) : (app also).Quiet := fun k m => by
  show (view also k m).links = [] ∧ (view also k m).fetches = []
  unfold view
  cases k.state.admin && !(k.state.others k.me).isEmpty <;> cases m.trouble <;> simp [ui, View.when, View.each]

/-! It says something: an owner can remove somebody, whatever they are called, and each kind that doesn't fit is refused. -/
section
private def s : State := ⟨true, [⟨"ann", "Ada"⟩, ⟨"bob", "Bea"⟩, ⟨"eve", "\u200d"⟩]⟩
example : (means [] s "ann" ⟨"bob"⟩).map (·.fields.map (·.value)) = some ["Bea", "bob", "Their devices are out at once, and stay out until somebody lets them back in"] := by decide +kernel
example : (means [] s "ann" ⟨"eve"⟩).map (·.fields.map (·.value) |>.head?) = some (some "Somebody without a name that can be shown") := by decide +kernel
example : [means [] s "ann" ⟨"ann"⟩, means [] s "ann" ⟨"carl"⟩, means [] { s with admin := false } "bob" ⟨"eve"⟩] = [none, none, none] := by decide +kernel
end

end Members
/-- info: 'Members.same_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Members.same_effect
/-- info: 'Members.anybody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Members.anybody
