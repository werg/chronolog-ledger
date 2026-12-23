import ChronologLedger
import Lean.Data.Json
import Std.Data.HashMap

/-!
# The state tree in the oracle

`tree-root`, `tree-get` and `tree-edit` answer one request a line, and `tree-check` goes through Chronolog's own
vectors (`packages/state-tree/vectors/tree-v1.json`) and says what does not agree.
-/

namespace Oracle.StateTrees

open ChronologLedger ChronologLedger.StateTree
open Lean (Json)

def digits (b : ByteArray) : String := Prolly.lowerHex b
def text (s : String) : String := "\"" ++ s ++ "\""

def fromHex (s : String) : Result ByteArray := do
  let digit := fun (c : Char) =>
    let n := c.toNat
    if 48 ≤ n && n ≤ 57 then Except.ok (n - 48) else if 97 ≤ n && n ≤ 102 then .ok (n - 87) else .error "invalid_hex"
  let rec go : List Char → ByteArray → Result ByteArray
    | [], out => .ok out
    | a :: b :: rest, out => do go rest (out.push (16 * (← digit a) + (← digit b)).toUInt8)
    | _, _ => .error "invalid_hex"
  go s.toList ByteArray.empty

/-- Wide enough for whatever a request can hold. -/
def wide : WitnessLimits := ⟨maxCborBytes, maxCborBytes⟩

/-- An answer as a line: what was found, `missing`, or why it was refused. -/
def line {α : Type} (show_ : α → String) : Read α → String
  | .ok x => show_ x
  | .error (.missing d) => "{\"missing\":" ++ text (digits d) ++ "}"
  | .error (.witness e) | .error (.edit e) | .error (.value e) => "{\"refused\":" ++ text e ++ "}"

def found (t : Option Tree) : String := match t with
  | none => "{\"found\":false}"
  | some t =>
    let row := fun (kind : String) (more : String) => "{\"found\":" ++ text kind ++ ",\"digest\":" ++ text (digits (t.digest blake)) ++ more ++ "}"
    match t.bare with
    | .value b => row "value" (",\"value\":" ++ text (digits b))
    | .record b => row "record" (",\"bytes\":" ++ text (digits b))
    | .top k n _ => row (match k with | .map => "map" | .list => "list" | .text => "text" | .bytes => "bytes") (",\"count\":" ++ toString n)
    | _ => row "part" ""
def rootLine (t : Tree) : String := "{\"root\":" ++ text (digits (t.digest blake)) ++ "}"

/-- A path is refused as a whole if a step of it is none. -/
def pathOf (steps : List ByteArray) : Read (List ByteArray) :=
  if steps.all stepOk then .ok steps else .error (.edit "a step of a path is text, bytes or a whole number")
def getAt (root : Digest32) (witness : ByteArray) (path : List ByteArray) : Read (Option Tree) := do
  let (tree, path) := (← openWitness root witness wide, ← pathOf path)
  if maxDepth < path.length then return none else tree.at blake path

/-- What a path is set to: a value in CBOR, a record, or nothing. -/
inductive What where
  | value (bytes : ByteArray)
  | record (bytes : ByteArray)
  | gone
def editOf (path : List ByteArray) : What → Read (List ByteArray × Edits)
  | .value b => do
    let path ← pathOf path
    if maxDepth < path.length then throw (.edit "a path is too long")
    return (path, .set (← readVal b (maxDepth - path.length)))
  | .record b => do
    let path ← pathOf path
    if maxDepth < path.length then throw (.edit "a path is too long")
    return (path, .record b)
  | .gone => do
    let path ← pathOf path
    if maxDepth < path.length then throw (.edit "a path is too long")
    return (path, .gone)
def editAt (root : Digest32) (witness : ByteArray) (edits : List (List ByteArray × What)) (secrets : Option Secrets) : Read Tree := do
  (← openWitness root witness wide).edited blake (← edits.mapM fun (p, w) => editOf p w) secrets

/-! ## Requests -/

def steps : CborVal → Result (List ByteArray) := Read.list Read.bytes
def edit : CborVal → Result (List ByteArray × What)
  | .array [path, what] => do
    let path ← steps path
    match what with
    | .array [.text "value", b] => return (path, .value (← Read.bytes b))
    | .array [.text "record", b] => return (path, .record (← Read.bytes b))
    | .array [.text "gone"] => return (path, .gone)
    | _ => throw "oracle:request"
  | _ => throw "oracle:request"

def request (name : String) (raw : ByteArray) : Result String := do
  match name, ← decodeLedgerCbor raw with
  | "tree-root", .array [state] => return line rootLine (do treeOf blake (← readVal (← (Read.bytes state).mapError .value)) none)
  | "tree-get", .array [root, witness, path] => return line found (getAt (← Read.digest root) (← Read.bytes witness) (← steps path))
  | "tree-edit", .array [root, witness, edits] => return line rootLine (editAt (← Read.digest root) (← Read.bytes witness) (← Read.list edit edits) none)
  | _, _ => throw "oracle:request"

/-! ## Chronolog's vectors -/

/-- What does not agree, by name. -/
abbrev Check := ExceptT String (StateM (Nat × Array String))
def same (name : String) (agrees : Bool) : Check Unit :=
  modify fun (n, bad) => (n + 1, if agrees then bad else bad.push name)

def items (j : Json) (name : String) : Except String (List Json) := do return (← (← j.getObjVal? name).getArr?).toList
def str (j : Json) (name : String) : Except String String := j.getObjValAs? String name
def bin (j : Json) (name : String) : Except String ByteArray := do fromHex (← str j name)
def nat (j : Json) (name : String) : Except String Nat := j.getObjValAs? Nat name
def stepFrom (j : Json) : Except String ByteArray :=
  match str j "text", bin j "bytes", str j "number" with
  | .ok s, _, _ => .ok (textStep s)
  | _, .ok b, _ => .ok (bytesStep b)
  | _, _, .ok n => match n.toInt? with
    | some n => .ok (numberStep n)
    | none => .error "a step"
  | _, _, _ => .error "a step"
def pathFrom (j : Json) : Except String (List ByteArray) := do (← items j "path").mapM stepFrom
def hexes (j : Json) (name : String) : Except String (List ByteArray) := do
  (← items j name).mapM fun x => do fromHex (← x.getStr?)

def rootOf (t : Read Tree) : Option ByteArray := t.toOption.map (·.digest blake)
def missingOf {α : Type} : Read α → Bool
  | .error (.missing _) => true
  | _ => false
def refusedOf {α : Type} : Read α → Bool
  | .error (.witness _) => true
  | _ => false
def unit {α : Type} (x : Read α) : Read Unit := x.map fun _ => ()

/-- Whether the theorems (`StateTreeSound.lean`) say something of a witness and a state: everything they ask for holds,
    `NoCollision` among it. Worked out here, node by node. -/
def met (root : Digest32) (witness : ByteArray) (state : Tree) : Bool :=
  match openWitness root witness wide with
  | .error _ => false
  | .ok w =>
    let hashes := (w.inputs ++ state.inputs).map fun x => (digits (Blake3.keyedHash x.1.hashKey x.2), x)
    let first := Std.HashMap.ofList hashes
    state.good && state.whole && state.digest blake == root
      && hashes.all fun (h, x) => h != digits emptyDigest && (first[h]?.any fun y => decide (y.1 = x.1) && y.2 == x.2)

def vectors (j : Json) : Check Unit := do
  same "format" ((← str j "format") == format)
  let uses ← j.getObjVal? "uses"
  for (u, name) in [(Use.value, "value"), (.piece, "piece"), (.record, "record"), (.top, "top"),
      (.leaf, "mapLeaf"), (.inner, "mapInner"), (.pair, "listInner"), (.key, "key"), (.secret, "secret")] do
    same s!"uses {name}" ((← bin uses name) == u.hashKey)
  -- The two uses that no state has: what an unnamed member of a log shows
  for name in ["commitment", "tag"] do
    same s!"uses {name}" ((← bin uses name) == Blake3.hash (format ++ "/" ++ name).toUTF8)
  let empty ← j.getObjVal? "empty"
  same "empty map" ((← bin empty "map") == emptyDigest)
  for e in ← items empty "list" do same s!"empty list {← nat e "level"}" ((← bin e "root") == blankDigest blake (← nat e "level"))
  for k in ← items j "keys" do
    let step ← stepFrom (← k.getObjVal? "key")
    same s!"key {digits step}" (step == (← bin k "bytes") && stepOk step && (← bin k "place") == blake (.key step))
  for (m, i) in (← items j "maps").zipIdx do
    let entries ← (← items m "entries").mapM fun e => do
      let [p, d] := (← e.getArr?).toList | throw "an entry"
      return (← fromHex (← p.getStr?), Tree.stub (← fromHex (← d.getStr?)))
    same s!"map {i}" (rootOf (mapOf 256 0 entries) == some (← bin m "root"))
    -- Entry by entry, and in the other order
    same s!"map {i} by steps" (rootOf (entries.reverse.foldlM (fun t e => mapWith 0 t [(e.1, some e.2)]) Tree.empty) == some (← bin m "root"))
  for (l, i) in (← items j "lists").zipIdx do
    let leaves := (← hexes l "items").map Tree.stub
    same s!"list {i}" ((listOf (depth leaves.length) leaves).digest blake == (← bin l "root"))
    same s!"list {i} by steps" (rootOf (leaves.zipIdx.foldlM (fun t (x, i) => listWith t i (i + 1) [(i, x)]) (.blank 0)) == some (← bin l "root"))
  for (t, i) in (← items j "tops").zipIdx do
    let kind := match ← nat t "kind" with | 1 => Kind.map | 2 => .list | 3 => .text | _ => .bytes
    let (n, root) := (← nat t "count", ← bin t "root")
    same s!"top {i}" (blake (.top kind n root) == (← bin t "digest"))
  for r in ← items j "records" do same "record" (blake (.record (← bin r "bytes")) == (← bin r "digest"))
  let secrets := stateSecrets (← bin j "stateKey")
  let states ← items j "states"
  let mut sample := Val.plain ByteArray.empty
  for (s, i) in states.zipIdx do
    let .ok v := readVal (← bin s "state") | throw s!"state {i} does not read"
    let (plain, salted) := (treeOf blake v none, treeOf blake v (some secrets))
    same s!"state {i}" (rootOf plain == some (← bin s "digest"))
    same s!"state {i} has the shape of a state" (match plain, salted with | .ok a, .ok b => a.good && b.good && a.whole && b.whole | _, _ => false)
    sample := v
  for (p, i) in (← items j "proofs").zipIdx do
    let (root, proof, path) := (← bin p "root", ← bin p "proof", ← pathFrom p)
    let salted := proof[0]? == some 1
    let .ok whole := treeOf blake sample (if salted then some secrets else none) | throw "the sample"
    same s!"proof {i} in the same bytes" (witnessFor whole (fun t => unit (t.at blake path)) == proof)
    let answer ← p.getObjVal? "answer"
    let got := getAt root proof path
    same s!"proof {i}" (match got with
      | .ok none => answer == Json.bool false
      | .ok (some t) => (do
          let digest ← bin answer "digest"
          let kind ← str answer "found"
          let more ← match t.bare with
            | .value b => do pure (kind == "value" && b == (← bin answer "value"))
            | .top k n _ => do pure (kind == (match k with | .map => "map" | .list => "list" | .text => "text" | .bytes => "bytes") && n == (← nat answer "count"))
            | _ => pure false
          pure (more && digest == t.digest blake)).toOption.getD false
      | .error _ => false)
    same s!"proof {i} meets what the theorems ask" (met root proof whole)
    -- Any changed byte, and any shorter form, is refused
    for at_ in (List.range proof.size).filter (· % (1 + proof.size / 40) == 0) do
      let bad := proof.set! at_ (proof.get! at_ ^^^ 1)
      same s!"proof {i} changed at {at_}" (refusedOf (openWitness root bad wide) && refusedOf (openWitness root (proof.extract 0 at_) wide))
  for (c, i) in (← items j "changes").zipIdx do
    let salted := (← c.getObjValAs? Bool "salted")
    let secrets := if salted then some secrets else none
    let .ok whole := treeOf blake sample secrets | throw "the sample"
    let edits ← (← items c "edits").mapM fun e => do
      let what ← match bin e "state" with
        | .ok b => pure (What.value b)
        | .error _ => pure .gone
      match editOf (← pathFrom e) what with
      | .ok e => pure e
      | .error _ => throw "an edit"
    let (root, witness, after) := (← bin c "root", ← bin c "witness", ← bin c "after")
    same s!"change {i} meets what the theorems ask" (met root witness whole)
    same s!"change {i} on the whole" (rootOf (whole.edited blake edits secrets) == some after)
    same s!"change {i} in the same bytes" (witnessFor whole (fun t => unit (t.edited blake edits secrets)) == witness)
    same s!"change {i} through the witness" (rootOf (do (← openWitness root witness wide).edited blake edits secrets) == some after)
  for m in ← items j "missing" do same s!"missing: {← str m "why"}" (missingOf (getAt (← bin m "root") (← bin m "proof") (← pathFrom m)))
  for r in ← items j "refused" do same s!"refused: {← str r "why"}" (refusedOf (openWitness (← bin r "root") (← bin r "proof") wide))

/-- How many of the vectors were looked at, and which do not agree. -/
def check (file : String) : String :=
  let (result, n, bad) := (do vectors (← Json.parse file) : Check Unit).run.run (0, #[])
  let bad := match result with | .ok _ => bad | .error e => bad.push s!"not read to the end: {e}"
  "{\"checked\":" ++ toString n ++ ",\"wrong\":[" ++ String.intercalate "," (bad.toList.map text) ++ "]}"

end Oracle.StateTrees
