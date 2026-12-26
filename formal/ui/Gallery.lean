import Ui
open Ui

/-! # One of everything, for a test in browsers (`packages/ui/test/gallery.ts`).
    Exercises all four sending places (action, direct input, whole form, confirmation sheet) and local controls. -/

namespace Gallery

structure State where
  heard : List String
  deriving DecidableEq, BEq
structure Command where
  kind : PlaceKind
  label : String
  what : String
  deriving DecidableEq, BEq

def means (_ : State) (_ : String) (c : Command) : Option Sentence :=
  let fields := if c.kind == .sheet then [⟨"Action", c.what⟩] else []
  some ⟨c.kind, c.label, fields, if c.kind == .form || c.kind == .sheet then some c.label else none, "en"⟩

def rules : Rules where
  State := State
  Command := Command
  means := means
  start := ⟨[]⟩
  apply s _ c := .ok ⟨s.heard ++ [c.what]⟩

def promise : HistoryLaw rules := fun _ => True

/-- What was set last at each place. -/
abbrev Model := List (String × String)
inductive Happens
  | setLocal (at_ what : String)
  | show_ (what : String)
def Model.get (m : Model) (at_ : String) (or_ : String := "") : String := ((m.find? (·.1 = at_)).map (·.2)).getD or_
def Model.nat (m : Model) (at_ : String) (or_ : Nat) : Nat := ((List.range 101).find? fun n => toString n = m.get at_).getD or_
def set (m : Model) (at_ what : String) : Model := (at_, what) :: m.filter (·.1 ≠ at_)
def next (_ : Known rules) (m : Model) : Happens → Model
  | .setLocal a w => set (if a = "Shown" then m else set m "Shown" "") a w
  | .show_ w => set m "Shown" w

abbrev V := View Happens Command
def yes (b : Bool) : String := if b then "yes" else "no"
def cmd (k : PlaceKind) (lbl a w : String) : Command := ⟨k, lbl, a ++ ": " ++ w⟩
def part (title : String) (v : V) : V := <Card variant="outlined"><CardHeader title={title}/><CardContent><Stack spacing={2} sx={{alignItems: "flex-start"}}>{v}</Stack></CardContent></Card>
def fruits : List (String × String) := [("a", "Apple"), ("b", "Banana"), ("c", "Cherry")]
def fruitName (k : String) : String := ((fruits.find? (·.1 == k)).map (·.2)).getD k

def pressed : V := part "Pressed" <| .all [
  <ButtonGroup variant="outlined">
    <Button send={cmd .action "One" "Button" "one"} after={.setLocal "Button" "one"}>One</Button>
    <Button send={cmd .action "Two" "Button" "two"} after={.setLocal "Button" "two"} startIcon={<Avatar variant="square" sx={{width: 18, height: 18}}>2</Avatar>}>Two</Button>
    <Button disabled send={cmd .action "Off" "Button" "off"}>Off</Button>
  </ButtonGroup>,
  <IconButton aria-label="Refresh" send={cmd .action "Refresh" "IconButton" "pressed"} after={.setLocal "IconButton" "pressed"}>{"↻"}</IconButton>,
  <Fab variant="extended" size="small" send={cmd .action "Float" "Fab" "pressed"} after={.setLocal "Fab" "pressed"}>Float</Fab>,
  <Stack direction="row" spacing={1}>
    <Chip label="Chip" send={cmd .action "Chip" "Chip" "pressed"} after={.setLocal "Chip" "pressed"}/>
    <Chip label="Only there" color="success" variant="outlined" avatar={<Avatar>O</Avatar>}/>
  </Stack>,
  <Card><CardActionArea send={cmd .action "A card to press" "CardActionArea" "pressed"} after={.setLocal "CardActionArea" "pressed"}><CardContent>A card to press</CardContent></CardActionArea></Card>,
  <Link href="https://example.com/a" underline="hover">A place elsewhere</Link>]

def typed (m : Model) : V := part "Typed" <| .all [
  <TextField label="Name" value={m.get "TextField"} helperText="As others know you" sendChange={fun s => some (cmd .input "Name" "TextField" s)} afterChange={Happens.setLocal "TextField"}/>,
  <TextField label="Long" multiline minRows={2} value={m.get "Long"} sendChange={fun s => some (cmd .input "Long" "Long" s)} afterChange={Happens.setLocal "Long"}/>,
  <TextField label="Day" type="date" value={m.get "Day" "2026-12-25"} sendChange={fun s => some (cmd .input "Day" "Day" s)} afterChange={Happens.setLocal "Day"}/>,
  <TextField label="Secret" type="password" value={m.get "Secret"} sendChange={fun s => some (cmd .input "Secret" "Secret" s)} afterChange={Happens.setLocal "Secret"}/>,
  <TextField label="Not now" disabled value="Fixed"/>,
  <Editor label="Notes" language="markdown" value={m.get "Editor" "# Start"} sendChange={fun s => some (cmd .input "Notes" "Editor" s)} afterChange={Happens.setLocal "Editor"}/>]

def chosen (m : Model) : V := part "Chosen" <| .all [
  <Tabs value={m.get "Tabs" "a"} sendChange={fun k => some (cmd .input (fruitName k) "Tabs" k)} afterChange={Happens.setLocal "Tabs"}>{.each fruits (·.1) fun f => <Tab value={f.1} label={f.2}/>}</Tabs>,
  <Select size="small" label="Fruit" value={m.get "Select" "a"} sendChange={fun k => some (cmd .input "Fruit" "Select" k)} afterChange={Happens.setLocal "Select"} sx={{minWidth: 160}}>{.each fruits (·.1) fun f => <MenuItem value={f.1}>{f.2}</MenuItem>}</Select>,
  <Search size="small" label="Find" value={m.get "Search"} sendChange={fun k => some (cmd .input "Find" "Search" k)} afterChange={Happens.setLocal "Search"} sx={{width: 220}}>{.each fruits (·.1) fun f => <MenuItem value={f.1}>{f.2}</MenuItem>}</Search>,
  <FormControl><FormLabel>One of them</FormLabel><RadioGroup row value={m.get "RadioGroup" "a"} sendChange={fun k => some (cmd .input ("Take " ++ fruitName k) "RadioGroup" k)} afterChange={Happens.setLocal "RadioGroup"}>{.each fruits (·.1) fun f => <FormControlLabel value={f.1} label={"Take " ++ f.2} control={<Radio/>}/>}</RadioGroup></FormControl>,
  <ToggleButtonGroup exclusive size="small" value={m.get "ToggleButtonGroup" "a"} sendChange={fun k => some (cmd .input ("Only " ++ fruitName k) "ToggleButtonGroup" k)} afterChange={Happens.setLocal "ToggleButtonGroup"}>{.each fruits (·.1) fun f => <ToggleButton value={f.1}>{"Only " ++ f.2}</ToggleButton>}</ToggleButtonGroup>,
  <FormGroup>
    <FormControlLabel label="Agreed" checked={m.get "Checkbox" == "yes"} sendChange={fun b => some (cmd .input "Agreed" "Checkbox" (yes b))} afterChange={fun b => Happens.setLocal "Checkbox" (yes b)} control={<Checkbox/>}/>
    <FormControlLabel label="Awake" checked={m.get "Switch" == "yes"} sendChange={fun b => some (cmd .input "Awake" "Switch" (yes b))} afterChange={fun b => Happens.setLocal "Switch" (yes b)} control={<Switch/>}/>
  </FormGroup>,
  <Rating aria-label="Stars" value={m.nat "Rating" 2} sendChange={fun n => some (cmd .input "Stars" "Rating" (toString n))} afterChange={fun n => Happens.setLocal "Rating" (toString n)}/>,
  <Slider aria-label="Volume" value={m.nat "Slider" 30} sendChange={fun n => some (cmd .input "Volume" "Slider" (toString n))} afterChange={fun n => Happens.setLocal "Slider" (toString n)} sx={{width: 220}}/>]

def moved (m : Model) : V := part "Moved"
  <DragArea sendMove={fun a b => some (cmd .action "Take me" "DragArea" (a ++ " onto " ++ b))} afterMove={fun a b => .setLocal "DragArea" (a ++ " onto " ++ b)}>
    <Stack direction="row" spacing={2}>{.each [("left", "Left"), ("right", "Right")] (·.1) fun l =>
      <Droppable value={l.1} label={l.2}><Box sx={{width: 160, minHeight: 60}}>{.when ((m.get "DragArea" "it onto left") == "it onto " ++ l.1) <Draggable value="it"><Paper sx={{p: 1}}>Take me</Paper></Draggable>}</Box></Droppable>}</Stack>
  </DragArea>

def sheet_ : V := part "Sheet"
  <Button variant="contained" sendSheet={cmd .sheet "Confirm sheet" "Sheet" "confirmed"} after={.setLocal "Sheet" "confirmed"}>Confirm sheet</Button>

def view (k : Known rules) (m : Model) : V :=
  <Container maxWidth="md" sx={{py: 2}}>
    <Typography>Heard {toString k.state.heard.length}</Typography><Typography>{(k.state.heard.getLast?).getD "Nothing yet"}</Typography>
    <Stack spacing={2}>{pressed}{typed m}{chosen m}{moved m}{sheet_}</Stack>
  </Container>

def app : App rules where
  Model := Model
  Happens := Happens
  start := []
  next := next
  view := view

theorem keeps : app.KeepsHistory promise := fun _ _ _ _ _ => trivial

end Gallery
