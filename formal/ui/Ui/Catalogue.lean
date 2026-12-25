import Ui.Core

/-!
# The catalogue

Each of these has a component in `packages/ui/src/components`, and a test in a browser that holds it to what is said here: `shows` is there to be read, somebody who does the thing
gets the event, and the words of `acts` stand on what they acted on.
-/

namespace Ui

/-- Nothing comes of it. -/
inductive Never
private def never {P : Type} : P → Never → Option (List String) := fun _ e => nomatch e
abbrev saying (words : Option String) : List String := words.toList
def on (ok : Bool) (words : List String) : Option (List String) := if ok then some words else none

theorem on_some {ok : Bool} {words out : List String} (h : on ok words = some out) : ok = true ∧ out = words := by
  unfold on at h; split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

structure Choice where
  key : String
  label : String
def Choice.find (cs : List Choice) (key : String) : Option String := (cs.find? (·.key = key)).map (·.label)
def Choice.labels (cs : List Choice) : List String := cs.map (·.label)

-- ---- To be read

inductive Tone | plain | quiet | strong | title | heading | good | bad | code
structure TextProps where
  tone : Tone
  text : String
abbrev text : Component where
  name := "text"; Props := TextProps; Event := Never
  shows p := [p.text]; acts := never

structure BadgeProps where
  tone : Tone
  label : String
abbrev badge : Component where
  name := "badge"; Props := BadgeProps; Event := Never
  shows p := [p.label]; acts := never

structure NoteProps where
  tone : Tone
  title : String
  text : String
/-- Something that somebody should notice. -/
abbrev note : Component where
  name := "note"; Props := NoteProps; Event := Never
  shows p := [p.title, p.text]; acts := never

structure PersonProps where
  name : String
  detail : Option String
abbrev person : Component where
  name := "person"; Props := PersonProps; Event := Never
  shows p := p.name :: saying p.detail; acts := never

structure MeterProps where
  label : String
  value : Nat
  max : Nat
abbrev meter : Component where
  name := "meter"; Props := MeterProps; Event := Never
  shows p := [p.label]; acts := never

structure LinkProps where
  label : String
  host : String
  path : String
/-- Leads out of the app. Where to is always on it. -/
abbrev link : Component where
  name := "link"; Props := LinkProps; Event := Never
  shows p := [p.label, p.host]; acts := never

-- ---- To put others into

inductive Layout | stack | row | bar | card | grid | split
structure BoxProps where
  layout : Layout
abbrev box : Component where
  name := "box"; Props := BoxProps; Event := Never
  shows _ := []; acts := never

structure FrameProps where
  title : String
  detail : Option String
/-- What a whole app stands in. -/
abbrev frame : Component where
  name := "frame"; Props := FrameProps; Event := Never
  shows p := p.title :: saying p.detail; acts := never

inductive Closing | closed
inductive DialogLook | window | side
structure DialogProps where
  title : String
  look : DialogLook
/-- Over everything else, which can't be reached meanwhile. -/
abbrev dialog : Component where
  name := "dialog"; Props := DialogProps; Event := Closing
  shows p := [p.title]; acts p _ := some [p.title]

structure SectionProps where
  title : String
  isOpen : Bool
inductive SectionEvent | toggled
/-- What lies in it is seen while it is open. An app leaves it out while it isn't. -/
abbrev fold : Component where
  name := "fold"; Props := SectionProps; Event := SectionEvent
  shows p := [p.title]; acts p _ := some [p.title]

inductive Chose | chose (key : String)
structure TabsProps where
  label : String
  tabs : List Choice
  current : String
abbrev tabs : Component where
  name := "tabs"; Props := TabsProps; Event := Chose
  shows p := Choice.labels p.tabs; acts p | .chose k => (Choice.find p.tabs k).map ([·])

-- ---- To act with

inductive Look | main | plain | quiet | danger
structure ButtonProps where
  label : String
  look : Look
  enabled : Bool
inductive Pressed | pressed
abbrev button : Component where
  name := "button"; Props := ButtonProps; Event := Pressed
  shows p := [p.label]; acts p _ := on p.enabled [p.label]

structure MenuProps where
  label : String
  items : List Choice
/-- A button that opens a list of things to do. -/
abbrev menu : Component where
  name := "menu"; Props := MenuProps; Event := Chose
  shows p := [p.label]; acts p | .chose k => (Choice.find p.items k).map (fun l => [p.label, l])

inductive FieldKind | line | area | search | secret
structure FieldProps where
  label : String
  kind : FieldKind
  value : String
  hint : Option String
  error : Option String
  enabled : Bool
/-- `typed`: all that stands there now. `entered`: they pressed Enter. -/
inductive FieldEvent | typed (value : String) | entered
abbrev field : Component where
  name := "field"; Props := FieldProps; Event := FieldEvent
  shows p := p.label :: saying p.error ++ (match p.kind with | .secret => [] | _ => [p.value]); acts p _ := on p.enabled [p.label]

inductive ToggleLook | checkbox | switch
structure ToggleProps where
  label : String
  look : ToggleLook
  isOn : Bool
  enabled : Bool
inductive ToggleEvent | set (on : Bool)
abbrev toggle : Component where
  name := "toggle"; Props := ToggleProps; Event := ToggleEvent
  shows p := [p.label]; acts p | .set b => on (p.enabled && (b != p.isOn)) [p.label]

inductive ChoiceLook | menu | radio | segments | search
structure ChoiceProps where
  label : String
  look : ChoiceLook
  options : List Choice
  chosen : Option String
  enabled : Bool
/-- One out of several. `search`: whoever types there finds it. -/
abbrev choice : Component where
  name := "choice"; Props := ChoiceProps; Event := Chose
  shows p := p.label :: saying (p.chosen.bind (Choice.find p.options)); acts p | .chose k => if p.enabled then (Choice.find p.options k).map (fun l => [p.label, l]) else none

structure ChoicesProps where
  label : String
  options : List Choice
  chosen : List String
inductive ChoicesEvent | set (key : String) (on : Bool)
/-- Any of several. -/
abbrev choices : Component where
  name := "choices"; Props := ChoicesProps; Event := ChoicesEvent
  shows p := p.label :: Choice.labels p.options; acts p | .set k b => if b != p.chosen.contains k then (Choice.find p.options k).map (fun l => [p.label, l]) else none

inductive NumberLook | field | slider
structure NumberProps where
  label : String
  look : NumberLook
  value : Nat
  min : Nat
  max : Nat
  step : Nat
inductive NumberEvent | set (value : Nat)
abbrev number : Component where
  name := "number"; Props := NumberProps; Event := NumberEvent
  shows p := [p.label]; acts p | .set n => on (decide (p.min ≤ n ∧ n ≤ p.max)) [p.label]

structure DateProps where
  label : String
  /-- As `2026-12-25`. -/
  value : Option String
inductive DateEvent | set (day : String)
abbrev date : Component where
  name := "date"; Props := DateProps; Event := DateEvent
  shows p := [p.label]; acts p _ := some [p.label]

structure EditorProps where
  label : String
  language : String
  value : String
inductive EditorEvent | typed (value : String)
/-- A longer text or a program, with colours and numbered lines. -/
abbrev editor : Component where
  name := "editor"; Props := EditorProps; Event := EditorEvent
  shows p := [p.label, p.value]; acts p _ := some [p.label]

-- ---- Many things

structure Item where
  key : String
  title : String
  detail : Option String
structure ItemsProps where
  label : String
  items : List Item
inductive ItemsEvent | opened (key : String)
/-- A list, however long. -/
abbrev items : Component where
  name := "items"; Props := ItemsProps; Event := ItemsEvent
  shows p := p.items.map (·.title); acts p | .opened k => (p.items.find? (·.key = k)).map ([·.title])

structure OrderProps where
  label : String
  items : List Choice
/-- `before`: the one that it was dropped in front of, or none at the end. -/
inductive OrderEvent | moved (key : String) (before : Option String)
/-- A list that is put in order by dragging. -/
abbrev order : Component where
  name := "order"; Props := OrderProps; Event := OrderEvent
  shows p := Choice.labels p.items
  acts p
    | .moved k none => (Choice.find p.items k).map ([·])
    | .moved k (some b) => match Choice.find p.items k, Choice.find p.items b with
      | some x, some y => some [x, y]
      | _, _ => none

structure Column where
  key : String
  label : String
  isNumber : Bool
structure Row where
  key : String
  cells : List String
structure Sorting where
  column : String
  down : Bool
structure TableProps where
  label : String
  columns : List Column
  rows : List Row
  sorted : Option Sorting
inductive TableEvent | opened (key : String) | sorted (column : String)
abbrev table : Component where
  name := "table"; Props := TableProps; Event := TableEvent
  shows p := p.columns.map (·.label) ++ p.rows.flatMap (·.cells)
  acts p
    | .opened k => (p.rows.find? (·.key = k)).map (·.cells)
    | .sorted c => (p.columns.find? (·.key = c)).map ([·.label])

structure TreeNode where
  key : String
  /-- The one it lies in. It comes before what lies in it. -/
  parent : Option String
  label : String
structure TreeProps where
  label : String
  nodes : List TreeNode
  opened : List String
  current : Option String
inductive TreeEvent | chose (key : String) | set (key : String) (isOpen : Bool)
abbrev tree : Component where
  name := "tree"; Props := TreeProps; Event := TreeEvent
  shows p := (p.nodes.filter fun n => n.parent.all p.opened.contains).map (·.label)
  acts p
    | .chose k => (p.nodes.find? (·.key = k)).map ([·.label])
    | .set k b => if b != p.opened.contains k then (p.nodes.find? (·.key = k)).map ([·.label]) else none

structure Card where
  key : String
  title : String
  detail : Option String
  lane : String
structure BoardProps where
  label : String
  lanes : List Choice
  cards : List Card
inductive BoardEvent | dropped (card lane : String) | opened (card : String)
/-- Lanes of cards, to be dragged from one to another. -/
abbrev board : Component where
  name := "board"; Props := BoardProps; Event := BoardEvent
  shows p := Choice.labels p.lanes ++ p.cards.map (·.title)
  acts p
    | .dropped k l => match p.cards.find? (·.key = k), Choice.find p.lanes l with
      | some c, some lane => some [c.title, lane]
      | _, _ => none
    | .opened k => (p.cards.find? (·.key = k)).map ([·.title])

inductive ChartLook | bars | line | share
structure Point where
  key : String
  label : String
  value : Nat
structure ChartProps where
  label : String
  look : ChartLook
  points : List Point
abbrev chart : Component where
  name := "chart"; Props := ChartProps; Event := Chose
  shows p := p.label :: p.points.map (·.label); acts p | .chose k => (p.points.find? (·.key = k)).map ([·.label])

-- ---- Of others

structure WidgetProps where
  title : String
  /-- An ES module, whole. Its default export is called with an element and with `{ data, onData, say }`. `include_str` reads one from a file. -/
  code : String
  /-- What the app tells it. It is told again when this changes. -/
  data : String
  height : Nat
/-- Whatever it likes to say, whenever it does. Nobody need have done anything. -/
inductive WidgetEvent | said (text : String)
/-- A program that nobody has proved anything about, made with whatever library. It draws in a frame of its own, from where it reaches neither the app nor the log, the network or
    what the device keeps, and what it says is input like what somebody types. It acts on no words: so nothing that a promise wants words for can come of it, and what it shows
    there is no part of what the app shows (`shows`). -/
abbrev widget : Component where
  name := "widget"; Props := WidgetProps; Event := WidgetEvent
  shows p := [p.title]; acts _ _ := some []

end Ui
