import Ui
open Ui

/-! # An app with a part that others made: stars are chosen in a widget, and given by a button -/

namespace Stars

structure Given where
  who : String
  stars : Nat
structure State where
  given : List Given
/-- Gives this many. -/
structure Command where
  stars : Nat

def rules : Rules where
  State := State
  Command := Command
  start := ⟨[]⟩
  apply s tx c := if 1 ≤ c.stars ∧ c.stars ≤ 5 then .ok ⟨s.given.filter (·.who ≠ tx.who) ++ [⟨tx.who, c.stars⟩]⟩ else .error "Give one to five stars"

/-- **On any log, whoever wrote what, everything that was given is one to five stars.** -/
theorem in_order (log : List (Entry rules)) : ∀ g ∈ (rules.after log).given, 1 ≤ g.stars ∧ g.stars ≤ 5 := by
  refine Rules.always (fun s : State => ∀ g ∈ s.given, 1 ≤ g.stars ∧ g.stars ≤ 5) (fun _ h => by cases h) (fun s tx c t good h => ?_) log
  simp only [rules] at h
  split at h
  · rename_i ok
    cases h
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact good x (List.mem_filter.mp hx).1
    · cases List.mem_singleton.mp hx; exact ok
  · cases h

def words (n : Nat) : String := "Give " ++ toString n ++ (if n = 1 then " star" else " stars")
/-- **What it means that somebody gives stars**, in whichever app: just that stood on what they pressed. -/
def promise : Promise rules := fun _ _ said c => words c.stars ∈ said

structure Model where
  chosen : Nat
  trouble : Option String
inductive Happens
  | picked (text : String)
  | give

/-- What the widget says is any text at all. -/
def next (_ : Known rules) (m : Model) : Happens → Model × Option Command
  | .picked text => (⟨((List.range 6).find? (toString · = text)).getD 0, none⟩, none)
  | .give => if m.chosen = 0 then (m, none) else (⟨m.chosen, none⟩, some ⟨m.chosen⟩)
def answered (m : Model) (_ : Command) (why : Option String) : Model := { m with trouble := why }

def code : String := include_str "out/Stars.widget.js"
def total (s : State) : Nat := s.given.foldl (· + ·.stars) 0
def view (k : Known rules) (m : Model) : View Happens :=
  .use frame ⟨"How was it?", none⟩ nofun <| .all [
    .use widget ⟨"Choose with Material UI", code, toString m.chosen, 72⟩ (fun | .said t => some (.picked t)) .nothing,
    .use button ⟨words m.chosen, .main, m.chosen != 0⟩ (fun _ => some .give) .nothing,
    .use text ⟨.quiet, toString (total k.state) ++ " stars from " ++ toString k.state.given.length⟩ nofun .nothing,
    .when m.trouble.isSome (.use note ⟨.bad, "Not given", m.trouble.getD ""⟩ nofun .nothing)]

def app : App rules where
  Model := Model
  Happens := Happens
  start := ⟨0, none⟩
  next := next
  answered := answered
  view := view

theorem step (k : Known rules) (m : Model) (said : List String) (e : Happens) (c : Command) (did : (view k m).Did said e) (sent : (next k m e).2 = some c) : promise k (view k m).Says said c := by
  parts [view] at did
  rcases did with ⟨ev, _⟩ | ⟨ev, _, o⟩ | ⟨ev, a, o⟩ | ⟨ev, _⟩ | ⟨_, ev, _⟩
  · exact nomatch ev
  -- Whatever the widget says, nothing is sent
  · cases ev; cases o; cases sent
  · cases o
    simp only [next] at sent
    split at sent
    · cases sent
    · cases sent; rw [(Ui.on_some a).2]; exact List.mem_singleton.mpr rfl
  · exact nomatch ev
  · exact nomatch ev

/-- **The app keeps the promise**, whatever the widget is and says. -/
theorem keeps : app.Keeps promise := step

/-- An app that gives stars as soon as the widget says so can't be proved. -/
def hasty : App rules := { app with next := fun k m e => match e with | .picked _ => (m, some ⟨5⟩) | e => next k m e }
example : ¬hasty.Keeps promise := fun h => by
  have := h ⟨⟨[]⟩, "ann"⟩ ⟨0, none⟩ [] (Happens.picked "5") ⟨5⟩ ⟨WidgetEvent.said "5", .inside (.left .here), rfl, rfl⟩ rfl
  cases this

end Stars
/-- info: 'Stars.keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Stars.keeps
