import Ui
open Ui

/-! # An app: what a group has to do, on a board, in a table and in numbers -/

namespace Board

structure Task where
  key : String
  title : String
  notes : String
  lane : String
  /-- Who wrote it. -/
  by_ : String
structure State where
  tasks : List Task
inductive Command
  | add (title lane : String)
  | move (task lane : String)
  | write (task title notes : String)
  | remove (task : String)

def lanes : List Choice := [⟨"todo", "To do"⟩, ⟨"doing", "Doing"⟩, ⟨"review", "Review"⟩, ⟨"done", "Done"⟩]
def isLane (l : String) : Bool := (Choice.find lanes l).isSome
def State.find (s : State) (key : String) : Option Task := s.tasks.find? (·.key = key)
def change (s : State) (key : String) (f : Task → Task) : Except String State :=
  if (s.find key).isSome then .ok { s with tasks := s.tasks.map fun t => if t.key = key then f t else t } else .error "There is no such card"

def rules : Rules where
  State := State
  Command := Command
  start := ⟨[]⟩
  apply s tx
    | .add title l => if title = "" then .error "A card needs a title" else if !isLane l then .error "There is no such lane"
        else if (s.find tx.id).isSome then .error "That card is there" else .ok { s with tasks := s.tasks ++ [⟨tx.id, title, "", l, tx.who⟩] }
    | .move k l => if isLane l then change s k ({ · with lane := l }) else .error "There is no such lane"
    | .write k title notes => if title = "" then .error "A card needs a title" else change s k ({ · with title, notes })
    | .remove k => match s.find k with
        | none => .error "There is no such card"
        | some t => if t.by_ = tx.who then .ok { s with tasks := s.tasks.filter (·.key ≠ k) } else .error "Only whoever wrote a card can remove it"

/-- **On any log, whoever wrote what, every card is in a lane that there is and has a title.** -/
theorem in_order (log : List (Entry rules)) : ∀ t ∈ (rules.after log).tasks, isLane t.lane = true ∧ t.title ≠ "" := by
  have changed : ∀ {s : State} {k f t}, change s k f = .ok t → (∀ x ∈ s.tasks, isLane x.lane = true ∧ x.title ≠ "") →
      (∀ x : Task, isLane x.lane = true ∧ x.title ≠ "" → isLane (f x).lane = true ∧ (f x).title ≠ "") → ∀ x ∈ t.tasks, isLane x.lane = true ∧ x.title ≠ "" := by
    intro s k f t h good keep x hx
    unfold change at h
    split at h
    · cases h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      split
      · exact keep y (good y hy)
      · exact good y hy
    · cases h
  refine Rules.always (fun s : State => ∀ t ∈ s.tasks, isLane t.lane = true ∧ t.title ≠ "") (fun _ h => by cases h) (fun s tx c t good h => ?_) log
  cases c with
  | add title l =>
    simp only [rules] at h
    repeat' split at h
    all_goals cases h
    rename_i some_ lane _
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact good x hx
    · cases List.mem_singleton.mp hx; exact ⟨by simpa using lane, some_⟩
  | move k l =>
    simp only [rules] at h
    split at h
    · rename_i lane; exact changed h good fun x hx => ⟨lane, hx.2⟩
    · cases h
  | write k title notes =>
    simp only [rules] at h
    split at h
    · cases h
    · rename_i some_; exact changed h good fun x hx => ⟨hx.1, some_⟩
  | remove k =>
    simp only [rules] at h
    repeat' split at h
    all_goals cases h
    exact fun x hx => good x (List.mem_filter.mp hx).1

-- ---- What somebody has before them

inductive Tab | board | table | numbers
structure Draft where
  task : String
  title : String
  notes : String
structure Model where
  tab : Tab := .board
  search : String := ""
  sort : Sorting := ⟨"title", false⟩
  /-- The title of a card to be added, while somebody writes one. -/
  adding : Option String := none
  editing : Option Draft := none
  /-- What was refused last, and why. -/
  refused : Option String := none
inductive Happens
  | show_ (t : Tab)
  | search (s : String)
  | sort (column : String)
  | dropped (task lane : String)
  | open_ (task : String)
  | draft (d : Draft)
  | save (d : Draft)
  | remove (task : String)
  | adding (title : Option String)
  | add (title : String)
  | noted

def tabs_ : List Choice := [⟨"board", "Board"⟩, ⟨"table", "Table"⟩, ⟨"numbers", "Numbers"⟩]
def Tab.key : Tab → String | .board => "board" | .table => "table" | .numbers => "numbers"
def Tab.of (k : String) : Tab := if k = "table" then .table else if k = "numbers" then .numbers else .board

abbrev V := View Happens
def say (tone : Tone) (s : String) : V := .use text ⟨tone, s⟩ (nomatch ·) .nothing
def put (l : Layout) (xs : List V) : V := .use box ⟨l⟩ (nomatch ·) (.all xs)
def press (label : String) (look : Look) (enabled : Bool) (e : Happens) : V := .use button ⟨label, look, enabled⟩ (fun _ => some e) .nothing

def Model.found (m : Model) (s : State) : List Task := if m.search = "" then s.tasks else s.tasks.filter fun t => holds t.title m.search
def laneName (l : String) : String := (Choice.find lanes l).getD l
def cell (column : String) (t : Task) : String := if column = "lane" then laneName t.lane else t.title

def boardView (s : State) (m : Model) : V :=
  .use board ⟨"Tasks", lanes, (m.found s).map fun t => ⟨t.key, t.title, if t.notes = "" then none else some t.notes, t.lane⟩⟩
    (fun | .dropped t l => some (.dropped t l) | .opened t => some (.open_ t)) .nothing
def tableView (s : State) (m : Model) : V :=
  let rows := sorted (fun a b => if m.sort.down then upTo (cell m.sort.column b) (cell m.sort.column a) else upTo (cell m.sort.column a) (cell m.sort.column b)) (m.found s)
  .use table ⟨"Tasks", [⟨"title", "Title", false⟩, ⟨"lane", "Lane", false⟩], rows.map fun t => ⟨t.key, [t.title, laneName t.lane]⟩, some m.sort⟩
    (fun | .opened t => some (.open_ t) | .sorted c => some (.sort c)) .nothing
def numbersView (s : State) (m : Model) : V :=
  .use chart ⟨"Cards in each lane", .bars, lanes.map fun l => ⟨l.key, l.label, ((m.found s).filter (·.lane = l.key)).length⟩⟩ (fun _ => none) .nothing

def editView (k : Known rules) (d : Draft) : V :=
  .use dialog ⟨"Card", .side⟩ (fun _ => some .noted) (put .stack [
    .use field ⟨"Title", .line, d.title, none, if d.title = "" then some "A card needs a title" else none, true⟩ (fun | .typed t => some (.draft { d with title := t }) | .entered => none) .nothing,
    .use field ⟨"Notes", .area, d.notes, none, none, true⟩ (fun | .typed t => some (.draft { d with notes := t }) | .entered => none) .nothing,
    put .row [press "Save" .main (d.title != "") (.save d), press "Remove" .danger ((k.state.find d.task).any (·.by_ = k.me)) (.remove d.task)]])
def addView (title : String) : V :=
  .use dialog ⟨"New card", .window⟩ (fun _ => some (.adding none)) (put .stack [
    .use field ⟨"Title", .line, title, some "What is there to do?", none, true⟩ (fun | .typed t => some (.adding (some t)) | .entered => if title = "" then none else some (.add title)) .nothing,
    press "Add to To do" .main (title != "") (.add title)])

def view (k : Known rules) (m : Model) : V :=
  .all [
    .use frame ⟨"Tasks", none⟩ (nomatch ·) (.all [
      put .bar [
        .use field ⟨"Search", .search, m.search, none, none, true⟩ (fun | .typed s => some (.search s) | .entered => none) .nothing,
        press "New card" .main true (.adding (some ""))],
      (match m.refused with
        | some why => .use note ⟨.bad, "That was not done", why⟩ (nomatch ·) .nothing
        | none => .nothing),
      .use tabs ⟨"View", tabs_, m.tab.key⟩ (fun | .chose t => some (.show_ (.of t))) (match m.tab with
        | .board => boardView k.state m
        | .table => tableView k.state m
        | .numbers => numbersView k.state m)]),
    (match m.editing with | some d => editView k d | none => .nothing),
    (match m.adding with | some t => addView t | none => .nothing)]

def next (k : Known rules) (m : Model) : Happens → Model × Option Command
  | .show_ t => ({ m with tab := t }, none)
  | .search s => ({ m with search := s }, none)
  | .sort c => ({ m with sort := ⟨c, m.sort.column = c && !m.sort.down⟩ }, none)
  | .dropped t l => ({ m with refused := none }, if (k.state.find t).any (·.lane = l) then none else some (.move t l))
  | .open_ t => ({ m with editing := (k.state.find t).map fun x => ⟨x.key, x.title, x.notes⟩, refused := none }, none)
  | .draft d => ({ m with editing := some d }, none)
  | .save d => ({ m with editing := none }, some (.write d.task d.title d.notes))
  | .remove t => ({ m with editing := none }, some (.remove t))
  | .adding t => ({ m with adding := t, refused := none }, none)
  | .add t => ({ m with adding := none }, some (.add t "todo"))
  | .noted => ({ m with editing := none }, none)

def app : App where
  rules := rules
  Model := Model
  Happens := Happens
  start := {}
  next := next
  answered m _ why := { m with refused := why }
  view := view

/-- **What the commands of this app mean.** -/
def Meant (k : Known rules) (m : Model) (words : List String) : Command → Prop
  -- They dropped the card with this title, which was on the board, on the lane with this name
  | .move t l => ∃ x ∈ k.state.tasks, x.key = t ∧ ∃ name, Choice.find lanes l = some name ∧ words = [x.title, name]
  -- They pressed Save while the fields of this card held just this
  | .write t title notes => words = ["Save"] ∧ m.editing = some ⟨t, title, notes⟩ ∧ title ≠ ""
  -- They pressed Remove while this card was open, and it is their own
  | .remove t => words = ["Remove"] ∧ (∃ d, m.editing = some d ∧ d.task = t) ∧ (k.state.find t).any (·.by_ = k.me)
  -- They entered this title, or pressed the button under it
  | .add title l => (words = ["Title"] ∨ words = ["Add to To do"]) ∧ m.adding = some title ∧ l = "todo" ∧ title ≠ ""

/-- All that the author has to prove for it. -/
theorem keeps (k : Known rules) (m : Model) (words : List String) (e : Happens) (c : Command) (did : (view k m).Did words e) (sent : (next k m e).2 = some c) : Meant k m words c := by
  parts [view] at did
  rcases did with did | did | did
  · parts [put, press] at did
    rcases did with ⟨ev, _⟩ | (⟨ev, _⟩ | ⟨ev, a, o⟩ | ⟨ev, a, o⟩) | did | ⟨ev, a, o⟩ | did
    · exact nomatch ev
    · exact nomatch ev
    · cases ev <;> cases o; cases sent
    · cases o; cases sent
    · split at did
      · parts [] at did; obtain ⟨ev, _⟩ := did; exact nomatch ev
      · parts [] at did
    · cases o; cases sent
    · split at did
      · -- The board
        parts [boardView] at did
        obtain ⟨ev, a, o⟩ := did
        cases ev with
        | opened t => cases o; cases sent
        | dropped t l =>
          cases o
          simp only [next] at sent
          split at sent
          · cases sent
          · cases sent
            simp only at a
            split at a
            · rename_i card name there lane
              cases a
              have mem := List.mem_of_find?_eq_some there
              have key := List.find?_some there
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
              refine ⟨x, ?_, by simpa using key, name, lane, rfl⟩
              simp only [Model.found] at hx
              split at hx
              · exact hx
              · exact (List.mem_filter.mp hx).1
            · cases a
      · parts [tableView] at did
        obtain ⟨ev, a, o⟩ := did
        cases ev <;> cases o <;> cases sent
      · parts [numbersView] at did
        obtain ⟨ev, a, o⟩ := did
        cases o
  · split at did
    · rename_i d editing
      parts [editView, put, press] at did
      rcases did with ⟨ev, a, o⟩ | ⟨ev, _⟩ | ⟨ev, a, o⟩ | ⟨ev, a, o⟩ | ⟨ev, _⟩ | ⟨ev, a, o⟩ | ⟨ev, a, o⟩
      · cases o; cases sent
      · exact nomatch ev
      · cases ev <;> cases o; cases sent
      · cases ev <;> cases o; cases sent
      · exact nomatch ev
      · cases o; cases sent
        have := Ui.on_some a
        exact ⟨this.2, editing, by simpa using this.1⟩
      · cases o; cases sent
        have := Ui.on_some a
        exact ⟨this.2, ⟨d, editing, rfl⟩, this.1⟩
    · parts [] at did
  · split at did
    · rename_i t adding
      parts [addView, put, press] at did
      rcases did with ⟨ev, a, o⟩ | ⟨ev, _⟩ | ⟨ev, a, o⟩ | ⟨ev, a, o⟩
      · cases o; cases sent
      · exact nomatch ev
      · cases ev with
        | typed t => cases o; cases sent
        | entered =>
          simp only at o
          split at o
          · cases o
          · rename_i some_
            cases o; cases sent
            exact ⟨.inl (Ui.on_some a).2, adding, rfl, some_⟩
      · cases o; cases sent
        have := Ui.on_some a
        exact ⟨.inr this.2, adding, rfl, by simpa using this.1⟩
    · parts [] at did

/-- **From the gesture to every device.** Whatever of this device's is on the log, somebody did it here, and it means that. -/
theorem from_gesture_to_log {sent k m} (run : app.Run sent k m) {device : String} {log : List (Entry rules)} (only : OnlySent device sent log) :
    ∀ e ∈ log, e.tx.device = device → ∃ x ∈ sent, x.command = e.command ∧ Meant x.known x.model x.words x.command := App.on_the_log (p := app) (Meant := Meant) keeps run only

end Board
