import Ui
open Ui

/-! # An app: cards in lanes, to be dragged, renamed and searched -/

namespace Board

structure State where
  lanes : List String
  cards : List Card
inductive Command | move (card lane : String) | rename (card title : String)
structure Model where
  search : String := ""
  editing : Option (String × String) := none
inductive Happens | search (s : String) | dropped (card lane : String) | open_ (card : String) | type (card title : String) | save (card title : String) | cancel

def app : App where
  State := State
  Command := Command
  Model := Model
  Happens := Happens
  start := {}
  next s m
    | .search q => ({ m with search := q }, none)
    | .dropped c l => (m, some (.move c l))
    | .open_ c => ({ m with editing := (s.cards.find? (·.id = c)).map fun x => (c, x.title) }, none)
    | .type c t => ({ m with editing := some (c, t) }, none)
    | .save c t => ({ m with editing := none }, some (.rename c t))
    | .cancel => ({ m with editing := none }, none)
  view s m := .all [
    .use field { label := "Search", value := m.search } fun | .typed q => some (.search q) | .done => none,
    match m.editing with
      | none => .nothing
      | some (c, t) => .box .card (.both (.use field { label := "Title", value := t, action := some "Save" } fun | .typed x => some (.type c x) | .done => some (.save c t))
          (.use button "Cancel" fun _ => some .cancel)),
    .use board { lanes := s.lanes, cards := s.cards, search := m.search } fun | .dropped c l => some (.dropped c l) | .opened c => some (.open_ c)]

/-- What was on the screen when a command was sent. -/
def Meant (s : State) (m : Model) : Command → Prop
  -- A card with that id was shown on the board, and so was the lane
  | .move id l => (∃ c ∈ s.cards, c.id = id ∧ ∃ a b, c.title = a ++ m.search ++ b) ∧ l ∈ s.lanes
  -- That card was being renamed, and its field held just this title
  | .rename id t => m.editing = some (id, t)

/-- **Every command is what somebody did there.** This is all that the author proves. -/
theorem meant {sent s m} (run : app.Run sent s m) : ∀ x ∈ sent, Meant x.1 x.2.1 x.2.2 := by
  refine App.meant Meant (fun s m e c did is => ?_) run
  obtain ⟨has, can, on⟩ := did
  cases has with
  | left h => cases h; rename_i ev; cases ev <;> cases on; cases is
  | right h => cases h with
    | left h =>
      split at h
      · cases h
      · rename_i id t editing
        cases h with | inside h => cases h with
        | left h => cases h; rename_i ev; cases ev <;> cases on <;> cases is; exact editing
        | right h => cases h; cases on; cases is
    | right h => cases h with
      | left h =>
        cases h; rename_i ev; cases ev <;> cases on <;> cases is
        obtain ⟨⟨c, ⟨hc, shown⟩, rfl⟩, hl⟩ := can
        exact ⟨⟨c, hc, rfl, shown⟩, hl⟩
      | right h => cases h

#print axioms meant

end Board
