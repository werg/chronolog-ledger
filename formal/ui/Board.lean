import Ui
open Ui

/-! # An app: what a group has to do, on a board, in a table and in numbers (Spec 19) -/

namespace Board

structure Task where
  key : String
  title : String
  notes : String
  lane : String
  /-- Who wrote it. -/
  by_ : String
  deriving DecidableEq, BEq
structure State where
  tasks : List Task
  deriving DecidableEq, BEq

/-- Every command that changes or removes an existing card carries the `expectedTitle` the user acted on,
    so a concurrent rewrite before the entry reaches the log causes `apply` to refuse it (Spec 19 §2). -/
inductive Command
  | add (title lane : String)
  | move (task expectedTitle lane : String)
  | write (task expectedTitle title notes : String)
  | remove (task expectedTitle : String)
  deriving DecidableEq, BEq

structure Lane where
  key : String
  label : String
  deriving DecidableEq, BEq
def lanes : List Lane := [⟨"todo", "To do"⟩, ⟨"doing", "Doing"⟩, ⟨"review", "Review"⟩, ⟨"done", "Done"⟩]
def isLane (l : String) : Bool := lanes.any (·.key = l)
def laneLabel (l : String) : Option String := (lanes.find? (·.key = l)).map (·.label)
def State.find (s : State) (key : String) : Option Task := s.tasks.find? (·.key = key)
def change (s : State) (key expectedTitle : String) (f : Task → Task) : Except String State :=
  match s.find key with
  | none => .error "There is no such card"
  | some t => if t.title ≠ expectedTitle then .error "This card was changed before your edit arrived"
      else .ok { s with tasks := s.tasks.map fun x => if x.key = key then f x else x }

/-- Owner's structured `means` for every board command, using the appropriate sending place (`form` or `action`). -/
def means (s : State) (me : String) : Command → Option Sentence
  | .add title l =>
      match laneLabel l with
      | some ln => if title ≠ "" && safeText title then some ⟨.form, "New card", [⟨"Title", title⟩, ⟨"Lane", ln⟩], some ("Add to " ++ ln), "en"⟩ else none
      | none => none
  | .move k expectedTitle l =>
      match s.find k, laneLabel l with
      | some t, some ln => if t.title == expectedTitle then some ⟨.action, "Move card", [⟨"Card", expectedTitle⟩, ⟨"ID", k⟩, ⟨"To lane", ln⟩], none, "en"⟩ else none
      | _, _ => none
  | .write k expectedTitle title notes =>
      match s.find k with
      | some t => if t.title == expectedTitle && title ≠ "" && safeText title && safeText notes then
          some ⟨.form, "Edit card: " ++ expectedTitle, [⟨"ID", k⟩, ⟨"Title", title⟩, ⟨"Notes", notes⟩], some "Save", "en"⟩
        else none
      | none => none
  | .remove k expectedTitle =>
      match s.find k with
      | some t => if t.title == expectedTitle && t.by_ == me then some ⟨.action, "Remove " ++ expectedTitle, [⟨"ID", k⟩], none, "en"⟩ else none
      | none => none

def rules : Rules where
  State := State
  Command := Command
  means := means
  start := ⟨[]⟩
  apply s tx
    | .add title l => if title = "" then .error "A card needs a title" else if !isLane l then .error "There is no such lane"
        else if (s.find tx.id).isSome then .error "That card is there" else .ok { s with tasks := s.tasks ++ [⟨tx.id, title, "", l, tx.who⟩] }
    | .move k expectedTitle l => if isLane l then change s k expectedTitle ({ · with lane := l }) else .error "There is no such lane"
    | .write k expectedTitle title notes => if title = "" then .error "A card needs a title" else change s k expectedTitle ({ · with title, notes })
    | .remove k expectedTitle => match s.find k with
        | none => .error "There is no such card"
        | some t => if t.title ≠ expectedTitle then .error "This card was changed before your edit arrived"
            else if t.by_ = tx.who then .ok { s with tasks := s.tasks.filter (·.key ≠ k) } else .error "Only whoever wrote a card can remove it"

/-- **On any log, whoever wrote what, every card is in a lane that there is and has a title.** -/
theorem in_order (log : List (Entry rules)) : ∀ t ∈ (rules.after log).tasks, isLane t.lane = true ∧ t.title ≠ "" := by
  have changed : ∀ {s : State} {k exp f t}, change s k exp f = .ok t → (∀ x ∈ s.tasks, isLane x.lane = true ∧ x.title ≠ "") →
      (∀ x : Task, isLane x.lane = true ∧ x.title ≠ "" → isLane (f x).lane = true ∧ (f x).title ≠ "") → ∀ x ∈ t.tasks, isLane x.lane = true ∧ x.title ≠ "" := by
    intro s k exp f t h good keep x hx
    unfold change at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        split
        · exact keep y (good y hy)
        · exact good y hy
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
  | move k exp l =>
    simp only [rules] at h
    split at h
    · rename_i lane; exact changed h good fun x hx => ⟨lane, hx.2⟩
    · cases h
  | write k exp title notes =>
    simp only [rules] at h
    split at h
    · cases h
    · rename_i some_; exact changed h good fun x hx => ⟨hx.1, some_⟩
  | remove k exp =>
    simp only [rules] at h
    repeat' split at h
    all_goals cases h
    exact fun x hx => good x (List.mem_filter.mp hx).1

private theorem laneLabel_is {l ln : String} (h : laneLabel l = some ln) :
    (l = "todo" ∧ ln = "To do") ∨ (l = "doing" ∧ ln = "Doing") ∨ (l = "review" ∧ ln = "Review") ∨ (l = "done" ∧ ln = "Done") := by
  unfold laneLabel lanes at h
  simp only [List.find?_cons, List.find?_nil] at h
  split at h
  · simp_all
  · split at h
    · simp_all
    · split at h
      · simp_all
      · split at h <;> simp_all

private theorem laneLabel_inj {l₁ l₂ ln : String} (h₁ : laneLabel l₁ = some ln) (h₂ : laneLabel l₂ = some ln) : l₁ = l₂ := by
  have a := laneLabel_is h₁
  have b := laneLabel_is h₂
  rcases a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases b with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    first | rfl | exact absurd h (by decide)

private theorem str_append_left_inj {p a b : String} (h : p ++ a = p ++ b) : a = b := by
  have hl : (p ++ a).toList = (p ++ b).toList := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  simpa using congrArg String.ofList (List.append_cancel_left hl)

/-- **Same words, same effect (Spec 19 §2):** `means` leaves no doubt which card, lane, or content is changed. -/
theorem same_effect : rules.SameEffect := by
  intro s tx c₁ c₂ w h₁ h₂
  cases c₁ <;> cases c₂ <;> simp only [rules, means] at h₁ h₂
  all_goals repeat' (split at h₁ <;> try cases h₁)
  all_goals repeat' (split at h₂ <;> try cases h₂)
  all_goals try rfl
  all_goals try (simp only [Option.some.injEq, Sentence.mk.injEq] at h₂; first
    | exact absurd h₂.1 (by decide)
    | exact absurd h₂.2.1 (by decide)
    | exact absurd h₂.2.2.2.1 (by decide)
    | (have hf := congrArg List.length h₂.2.2.1; simp at hf))
  · rename_i heq₁ _ _ _ heq₂; have hl := laneLabel_inj heq₁ heq₂; subst hl; rfl
  · rename_i heq₁ _ _ _ _ _ _ heq₂; have hl := laneLabel_inj heq₁ heq₂; subst hl; rfl
  · rename_i k₁ e₁ t₁ n₁ k₂ e₂ t₂ n₂ _ _ _ _
    simp only [List.cons.injEq, Field.mk.injEq] at h₂
    obtain ⟨-, htitle, ⟨⟨_, hk⟩, ⟨_, ht⟩, ⟨_, hn⟩, -⟩, -⟩ := h₂
    have he := str_append_left_inj htitle
    subst hk; subst ht; subst hn; subst he; rfl
  · rename_i k₁ e₁ k₂ e₂ _ _ _ _
    simp only [List.cons.injEq, Field.mk.injEq] at h₂
    obtain ⟨-, htitle, ⟨⟨_, hk⟩, -⟩, -⟩ := h₂
    have he := str_append_left_inj htitle
    subst hk; subst he; rfl

/-- **Truthfulness:** if `means` allows removing a card, `apply` removes that card when its title still matches,
    and refuses if somebody rewrote its title in the meantime (the "Old draft" race). -/
theorem remove_precondition (s : State) (tx : Tx) (k expected : String) (t : Task)
    (found : s.find k = some t) (changed : t.title ≠ expected) :
    (rules.apply s tx (.remove k expected)).isOk = false := by
  simp [rules, found, changed, Except.isOk, Except.toBool]

-- ---- What somebody has before them

inductive Tab | board | table | numbers
structure Draft where
  task : String
  originalTitle : String
  title : String
  notes : String
structure Sorting where
  column : String
  down : Bool
structure Model where
  tab : Tab := .board
  search : String := ""
  sort : Sorting := ⟨"title", false⟩
  /-- The title of a card to be added, while somebody writes one. -/
  adding : Option String := none
  editing : Option Draft := none
  /-- What was refused last, and why. -/
  refused : Option String := none
/-- Purely local UI events — can NEVER send a command. -/
inductive Happens
  | show_ (t : Tab)
  | search (s : String)
  | sort (column : String)
  | open_ (task : String)
  | draft (d : Draft)
  | adding (title : Option String)
  | noted
  | cleared

def Tab.key : Tab → String | .board => "board" | .table => "table" | .numbers => "numbers"
def Tab.of (k : String) : Tab := if k = "table" then .table else if k = "numbers" then .numbers else .board

abbrev V := View Happens Command
def Model.found (m : Model) (s : State) : List Task := if m.search = "" then s.tasks else s.tasks.filter fun t => holds t.title m.search
def laneName (l : String) : String := (laneLabel l).getD l
def cell (column : String) (t : Task) : String := if column = "lane" then laneName t.lane else t.title

def cardView (t : Task) : V :=
  <Draggable value={t.key}><Card variant="outlined"><CardActionArea onClick={.open_ t.key} sx={{p: 1.5}}>{t.title}</CardActionArea></Card></Draggable>
def boardView (s : State) (m : Model) : V :=
  <DragArea sendMove={fun k l => match s.find k with
      | some t => if t.lane == l then none else some (.move k t.title l)
      | none => none} afterMove={fun _ _ => .cleared}>
    <Box sx={{display: "grid", gridAutoFlow: "column", gridAutoColumns: "minmax(168px, 1fr)", gap: 1.5, overflowX: "auto"}}>
      {.each lanes (·.key) fun l =>
        <Droppable value={l.key} label={l.label}>
          <Stack spacing={1} sx={{minHeight: 200}}>{.each ((m.found s).filter (·.lane = l.key)) (·.key) cardView}</Stack>
        </Droppable>}
    </Box>
  </DragArea>

def heading (m : Model) (column label : String) : V :=
  <TableCell><TableSortLabel active={m.sort.column == column} direction={if m.sort.down then "desc" else "asc"} onClick={.sort column}>{label}</TableSortLabel></TableCell>
def Sorting.before (by_ : Sorting) (a b : Task) : Bool := if by_.down then upTo (cell by_.column b) (cell by_.column a) else upTo (cell by_.column a) (cell by_.column b)
def tableView (s : State) (m : Model) : V :=
  <TableContainer><Table>
    <TableHead><TableRow>{heading m "title" "Title"}{heading m "lane" "Lane"}</TableRow></TableHead>
    <TableBody>{.each (sorted m.sort.before (m.found s)) (·.key) fun t =>
      <TableRow hover>
        <TableCell><Button size="small" onClick={.open_ t.key}>{t.title}</Button></TableCell>
        <TableCell>{laneName t.lane}</TableCell>
      </TableRow>}</TableBody>
  </Table></TableContainer>
def numbersView (s : State) (m : Model) : V :=
  <BarChart height={280} xAxis={[{scaleType: "band", data: lanes.map (·.label)}]} series={[{label: "Cards", data: lanes.map fun l => ((m.found s).filter (·.lane = l.key)).length}]}/>

def editView (k : Known rules) (d : Draft) : V :=
  <Drawer anchor="right" open onClose={.noted}>
    <DialogTitle>{((k.state.find d.task).map (·.title)).getD "Card"}</DialogTitle>
    <DialogContent>
      <Stack spacing={2} sx={{pt: 1, width: "min(400px, 80vw)"}}>
        <TextField label="Title" value={d.title} error={d.title == ""} helperText={if d.title = "" then "A card needs a title" else ""} onChange={fun t => .draft { d with title := t }}/>
        <TextField label="Notes" multiline minRows={5} value={d.notes} onChange={fun t => .draft { d with notes := t }}/>
      </Stack>
    </DialogContent>
    <DialogActions>
      <Button color="error" disabled={!(k.state.find d.task).any (fun x => x.by_ == k.me && x.title == d.originalTitle)} send={Command.remove d.task d.originalTitle} after={.noted}>{"Remove " ++ d.originalTitle}</Button>
      <Button onClick={.noted}>Close</Button>
      <Button variant="contained" disabled={d.title == ""} sendForm={Command.write d.task d.originalTitle d.title d.notes} after={.noted}>Save</Button>
    </DialogActions>
  </Drawer>
def addView (title : String) : V :=
  <Dialog fullWidth maxWidth="xs" open onClose={.adding none}>
    <DialogTitle>New card</DialogTitle>
    <DialogContent><TextField fullWidth autoFocus margin="dense" label="Title" placeholder="What is there to do?" value={title} onChange={fun t => .adding (some t)} sendEnter={Command.add title "todo"} after={.adding none}/></DialogContent>
    <DialogActions><Button onClick={.adding none}>Cancel</Button><Button variant="contained" disabled={title == ""} sendForm={Command.add title "todo"} after={.adding none}>Add to To do</Button></DialogActions>
  </Dialog>

def view (k : Known rules) (m : Model) : V := .all [
  <Container maxWidth="lg" sx={{py: 3}}>
    <Stack spacing={2}>
      <Typography variant="h5">Tasks</Typography>
      <Stack direction="row" spacing={2} sx={{justifyContent: "space-between"}}>
        <TextField size="small" type="search" label="Search" value={m.search} onChange={.search}/>
        <Button variant="contained" onClick={.adding (some "")}>New card</Button>
      </Stack>
      {match m.refused with
        | some why => <Alert severity="error"><AlertTitle>That was not done</AlertTitle>{why}</Alert>
        | none => .nothing}
      <Tabs aria-label="View" value={m.tab.key} onChange={fun t => .show_ (.of t)}><Tab value="board" label="Board"/><Tab value="table" label="Table"/><Tab value="numbers" label="Numbers"/></Tabs>
      {match m.tab with
        | .board => boardView k.state m
        | .table => tableView k.state m
        | .numbers => numbersView k.state m}
    </Stack>
  </Container>,
  match m.editing with | some d => editView k d | none => .nothing,
  match m.adding with | some t => addView t | none => .nothing]

def next (k : Known rules) (m : Model) : Happens → Model
  | .show_ t => { m with tab := t }
  | .search s => { m with search := s }
  | .sort c => { m with sort := ⟨c, m.sort.column = c && !m.sort.down⟩ }
  | .open_ t => { m with editing := (k.state.find t).map fun x => ⟨x.key, x.title, x.title, x.notes⟩, refused := none }
  | .draft d => { m with editing := some d }
  | .adding t => { m with adding := t, refused := none }
  | .noted => { m with editing := none }
  | .cleared => { m with refused := none }

def app : App rules where
  Model := Model
  Happens := Happens
  start := {}
  next := next
  answered m _ why := { m with refused := why }
  view := view

/-- Whole-history law: the board app never leaks drafts via links or CAS image fetches. -/
def promise : HistoryLaw rules := fun tr => ∀ e ∈ tr, e.links = [] ∧ e.fetches = []

private theorem list_flatMap_nil {A : Type} {xs : List A} {f : A → List String} (h : ∀ x ∈ xs, f x = []) : xs.flatMap f = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem view_quiet (k : Known rules) (m : Model) : (view k m).links = [] ∧ (view k m).fetches = [] := by
  have hb : (boardView k.state m).links = [] ∧ (boardView k.state m).fetches = [] := by
    unfold boardView
    simp only [ui, View.each, View.links_all, View.fetches_all, List.flatMap_map]
    exact ⟨list_flatMap_nil fun _ _ => by simp [ui, cardView],
           list_flatMap_nil fun _ _ => by simp [ui, cardView]⟩
  have ht : (tableView k.state m).links = [] ∧ (tableView k.state m).fetches = [] := by
    unfold tableView heading
    simp only [ui, View.each, View.links_all, View.fetches_all, List.flatMap_map, List.append_nil]
    exact ⟨list_flatMap_nil fun _ _ => by simp [ui], list_flatMap_nil fun _ _ => by simp [ui]⟩
  have hn : (numbersView k.state m).links = [] ∧ (numbersView k.state m).fetches = [] := by
    unfold numbersView; simp [ui]
  have he : ∀ d, (editView k d).links = [] ∧ (editView k d).fetches = [] := fun d => by unfold editView; simp [ui]
  have ha : ∀ t, (addView t).links = [] ∧ (addView t).fetches = [] := fun t => by unfold addView; simp [ui]
  unfold view
  cases m.refused <;> cases m.tab <;> cases m.editing <;> cases m.adding <;>
    simp [ui, View.all, hb.1, hb.2, ht.1, ht.2, hn.1, hn.2, he, ha]

/-- **The app keeps the whole-history law** (command meaning and one-gesture-one-command hold for every app via `Guard.always_means`). -/
theorem keeps : app.KeepsHistory promise := by
  intro tr sent k m run
  induction run with
  | start k => intro e he; cases List.mem_singleton.mp he; exact view_quiet k _
  | told l _ ih => intro e he; rcases List.mem_append.mp he with h | h; exact ih e h; cases List.mem_singleton.mp h; exact view_quiet l _
  | answered _ _ _ ih => intro e he; rcases List.mem_append.mp he with h | h; exact ih e h; cases List.mem_singleton.mp h; exact view_quiet _ _
  | didLocal _ _ ih => intro e he; rcases List.mem_append.mp he with h | h; exact ih e h; cases List.mem_singleton.mp h; exact view_quiet _ _
  | didSend _ _ _ _ ih => intro e he; rcases List.mem_append.mp he with h | h; exact ih e h; cases List.mem_singleton.mp h; exact view_quiet _ _

end Board
