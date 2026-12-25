/-!
# Any app's interface, out of trusted components

An app picks components, says what each is given, and what comes of what it reports. It can write no elements or scripts of its own. A component is trusted for its description
here: it shows what it is given, and reports only what `can` allows, when somebody did that. What an author proves is what their app does with it.
-/

namespace Ui

structure Component where
  name : String
  Props : Type
  Event : Type
  /-- What somebody can do with it while it shows that. **This is what its tests have to hold it to.** -/
  can : Props → Event → Prop

inductive Layout | stack | row | card

inductive View (E : Type) : Type 1
  | nothing
  | both (a b : View E)
  | box (l : Layout) (inside : View E)
  | use (c : Component) (props : c.Props) (on : c.Event → Option E)

variable {E : Type}
def View.all (xs : List (View E)) : View E := xs.foldr .both .nothing

inductive View.Has (c : Component) (props : c.Props) (on : c.Event → Option E) : View E → Prop
  | here : Has c props on (.use c props on)
  | left {a b} : Has c props on a → Has c props on (.both a b)
  | right {a b} : Has c props on b → Has c props on (.both a b)
  | inside {l a} : Has c props on a → Has c props on (.box l a)

/-- What somebody can do with what is on the screen: what one of the components there can report. -/
inductive View.Did (v : View E) : E → Prop
  | by_ {c props on ev e} : v.Has c props on → c.can props ev → on ev = some e → Did v e

structure App where
  State : Type
  Command : Type
  Model : Type
  Happens : Type
  start : Model
  next : State → Model → Happens → Model × Option Command
  view : State → Model → View Happens

inductive App.Run (p : App) : List (p.State × p.Model × p.Command) → p.State → p.Model → Prop
  | start (s) : Run p [] s p.start
  | told {sent s m} (t : p.State) : Run p sent s m → Run p sent t m
  | did {sent s m e} : Run p sent s m → (p.view s m).Did e → Run p (sent ++ ((p.next s m e).2.map fun c => (s, m, c)).toList) s (p.next s m e).1

/-- **Nothing is sent but by what somebody did with what was on the screen.** An author proves of one step what a command has to mean there, and it holds of any use. -/
theorem App.meant {p : App} (Meant : p.State → p.Model → p.Command → Prop) (step : ∀ s m e c, (p.view s m).Did e → (p.next s m e).2 = some c → Meant s m c)
    {sent s m} (run : p.Run sent s m) : ∀ x ∈ sent, Meant x.1 x.2.1 x.2.2 := by
  induction run with
  | start => intro x h; cases h
  | told _ _ ih => exact ih
  | @did sent s m e _ how ih =>
    intro x h
    rcases List.mem_append.mp h with h | h
    · exact ih x h
    · cases is : (p.next s m e).2 with
      | none => rw [is] at h; cases h
      | some c =>
        rw [is] at h
        simp only [Option.map_some, Option.toList_some, List.mem_singleton] at h
        subst h
        exact step s m e c how is

-- ---- Three of the catalogue

structure FieldProps where
  label : String
  value : String
  action : Option String := none
inductive FieldEvent | typed (s : String) | done
/-- A text field, with a button for what can be done with it. -/
def field : Component where
  name := "field"
  Props := FieldProps
  Event := FieldEvent
  can p | .typed _ => True | .done => p.action ≠ none

def button : Component where
  name := "button"
  Props := String
  Event := Unit
  can _ _ := True

structure Card where
  id : String
  title : String
  lane : String
structure BoardProps where
  lanes : List String
  cards : List Card
  /-- Only cards with this in their title are shown. -/
  search : String
inductive BoardEvent | dropped (card lane : String) | opened (card : String)
def BoardProps.shows (p : BoardProps) (c : Card) : Prop := c ∈ p.cards ∧ ∃ a b, c.title = a ++ p.search ++ b
/-- Lanes of cards, which are shown by their titles, dragged from lane to lane, and opened. -/
def board : Component where
  name := "board"
  Props := BoardProps
  Event := BoardEvent
  can p
    | .dropped id l => (∃ c, p.shows c ∧ c.id = id) ∧ l ∈ p.lanes
    | .opened id => ∃ c, p.shows c ∧ c.id = id

end Ui
