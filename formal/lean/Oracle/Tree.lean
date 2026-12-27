import ChronologLedger.GenesisForm
import ChronologLedger.StateTreeJudge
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

def digits (b : ByteArray) : String := lowerHex b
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
  if pathOk steps then .ok steps else .error (.edit "a step of a path is text, bytes or a whole number, and an amount is the last one")
def getAt (root : Digest32) (witness : ByteArray) (path : List ByteArray) : Read (Option Tree) := do
  let (tree, path) := (← openWitness root witness wide, ← pathOf path)
  if maxDepth < path.length then return none else tree.at blake path

/-- What a path is set to: a value in CBOR, a record, or nothing. -/
inductive What where
  | value (bytes : ByteArray)
  | record (bytes : ByteArray)
  | gone
/-- Whether a value may stand at such a path: in the place of an amount only a whole number that isn't below zero, and of a map of them only an empty one, as each is written by itself. -/
def amountsFit (path : List ByteArray) (value : ByteArray) : Bool := match (path.getLast?.map stepKind).getD 0 with
  | 4 => match cborHead value 0 with
    | .ok (0, _, _) => isPlain value
    | .ok (6, 2, _) => isPlain value
    | _ => false
  | 5 => value == ⟨#[0xa0]⟩
  | _ => true
def editOf (path : List ByteArray) : What → Read (List ByteArray × Edits)
  | .value b => do
    let path ← pathOf path
    if maxDepth < path.length then throw (.edit "a path is too long")
    unless amountsFit path b do throw (.edit "something else than an amount in place of one")
    return (path, .set (← readVal b (maxDepth - path.length)))
  | .record b => do
    let path ← pathOf path
    if maxDepth < path.length then throw (.edit "a path is too long")
    if 4 ≤ (path.getLast?.map stepKind).getD 0 then throw (.edit "something else than an amount in place of one")
    return (path, .record b)
  | .gone => do
    let path ← pathOf path
    if maxDepth < path.length then throw (.edit "a path is too long")
    return (path, .gone)
/-- A set of edits. One that is none, or two that contradict each other, are refused before any state is looked at. -/
def editsOf (edits : List (List ByteArray × What)) : Read (List (List ByteArray × Edits)) := do
  let edits ← edits.mapM fun (p, w) => editOf p w
  if contradict edits then throw (.edit "one place is changed twice, or inside another")
  return edits
def editAt (root : Digest32) (witness : ByteArray) (edits : List (List ByteArray × What)) (secrets : Option Secrets) : Read Tree := do
  (← openWitness root witness wide).edited blake (← editsOf edits) secrets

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

/-- The keys of an edit as they are hashed, read back. -/
def keysFrom (b : ByteArray) : Except String (List EditKey) := do
  let size := fun (i : Nat) => fromLittleEndian (b.extract i (i + 4))
  let rec path : Nat → Nat → List ByteArray → List ByteArray × Nat
    | 0, i, out => (out.reverse, i)
    | n + 1, i, out => path n (i + 4 + size i) (b.extract (i + 4) (i + 4 + size i) :: out)
  let rec go : Nat → Nat → List EditKey → Except String (List EditKey)
    | 0, _, _ => throw "too many keys"
    | fuel + 1, i, out => if b.size ≤ i then .ok out.reverse else
      let (steps, i) := path (size i) (i + 4) []
      let form := (b[i]?.getD 0).toNat
      if form < 1 ∨ 4 < form then throw "the form of a key" else
      let (inside, old) := (form % 2 == 0, decide (form > 2))
      let at_ := fun (n : Nat) => b.extract (i + 1 + 32 * n) (i + 33 + 32 * n)
      let used := 1 + (if inside then 1 else 0) + (if old then 1 else 0)
      go fuel (i + 1 + 32 * used) (⟨steps, at_ 0, if inside then some (at_ 1) else none, if old then some (at_ (used - 1)) else none⟩ :: out)
  go (b.size + 1) 0 []
def keysOf? (j : Json) : Except String (Option (List EditKey)) := match j.getObjVal? "keys" with
  | .ok _ => do return some (← keysFrom (← bin j "keys"))
  | .error _ => .ok none
def secretsBy (edits : List (List ByteArray × Edits)) (keys : Option (List EditKey)) : Option Secrets := keys.map (editSecrets edits)
/-- What somebody has for an edit: its keys, the state's key, or nothing. -/
def secretsFrom (edits : List (List ByteArray × Edits)) (j : Json) : Except String (Option Secrets) := do
  match hexes j "stateKeys" with
    | .ok keys@(_ :: _) => return stateSecrets keys
    | _ => return secretsBy edits (← keysOf? j)
def sameKeys (a b : List EditKey) : Bool := a.length == b.length && (a.zip b).all fun (a, b) => a.path == b.path && a.secret == b.secret && a.inside == b.inside && a.old == b.old

def whatFrom (j : Json) : What := match bin j "state", bin j "record" with
  | .ok b, _ => .value b
  | _, .ok b => .record b
  | _, _ => .gone
def editsFrom (j : Json) (name := "edits") : Except String (Read (List (List ByteArray × Edits))) := do
  let all ← (← items j name).mapM fun e => do return (← pathFrom e, whatFrom e)
  return editsOf all

/-- Whether a map shows other entries than those asked for: a key is missing, put in or taken away, and there are
    more entries than were asked for and there. -/
partial def showsOthers (t : Tree) (asked : List (List ByteArray × Bool)) : Bool := match t.bare with
  | .top k n _ =>
    let steps := (asked.filterMap fun (p, _) => p.head?).eraseDups
    let there := steps.filterMap fun s => match t.member blake s with | .ok (some v) => some (s, v) | _ => none
    let last := fun (s : ByteArray) => asked.any fun (p, gone) => p == [s] && gone
    let changed := steps.length != there.length || there.any fun (s, _) => last s
    (k = .map && changed && there.length < n) || there.any fun (s, v) => showsOthers v (asked.filterMap fun (p, g) => if p.head? = some s then some (p.drop 1, g) else none)
  | _ => false

def vectors (j : Json) : Check Unit := do
  same "format" ((← str j "format") == format)
  let uses ← j.getObjVal? "uses"
  for (u, name) in [(Use.value, "value"), (.piece, "piece"), (.record, "record"), (.top, "top"),
      (.leaf, "mapLeaf"), (.inner, "mapInner"), (.pair, "listInner"), (.key, "key"), (.inside, "inside"), (.secret, "secret"),
      (.salt, "salt"), (.blind, "blind"), (.editKeys, "editKeys")] do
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
  let stateKey ← bin j "stateKey"
  let some secrets := stateSecrets [stateKey] | throw "the state key"
  for (p, i) in (← items j "places").zipIdx do
    -- Both ways to read a whole number: as an item, and as a member of a map
    let keys := (← pathFrom p).foldl (fun (ks : List (Digest32 × Digest32)) step =>
        ks.flatMap fun (_, inside) => (blake (.key step) :: ((stepIndex step).map itemPlace).toList).map fun place => (blake (.secret (inside ++ place)), blake (.inside (inside ++ place))))
      [(blake (.secret stateKey), blake (.inside stateKey))]
    let (secret, salt) := (← bin p "secret", ← bin p "salt")
    let one := Tree.value (← bin p "state")
    same s!"place {i}" (keys.any fun k => k.1 == secret && k.2.data == ((bin p "inside").toOption.getD ByteArray.empty).data)
    same s!"place {i} blind" (blake (.salt secret (one.digest blake)) == salt && (Tree.blind salt one).digest blake == (← bin p "blind"))
  let sizes := fun (name : String) => do return (← items j name).zipIdx
  let mut sample := Val.plain ByteArray.empty
  for name in ["states", "deepStates"] do
    for (s, i) in ← sizes name do
      let .ok v := readVal (← bin s "state") | throw s!"{name} {i} does not read"
      let (plain, hidden) := (treeOf blake v none, treeOf blake v (some secrets))
      same s!"{name} {i}" (rootOf plain == some (← bin s "digest"))
      same s!"{name} {i} in private" (rootOf hidden == some (← bin s "private"))
      same s!"{name} {i} has the shape of a state" (match plain, hidden with | .ok a, .ok b => a.good && b.good && a.whole && b.whole | _, _ => false)
      if name == "states" then sample := v
  for (s, i) in ← sizes "refusedStates" do same s!"refused state {i}: {← str s "why"}" (match readVal (← bin s "state") with | .error (.value _) => true | _ => false)
  for (p, i) in (← items j "proofs").zipIdx do
    let (root, proof, path) := (← bin p "root", ← bin p "proof", ← pathFrom p)
    let hidden ← p.getObjValAs? Bool "private"
    let .ok whole := treeOf blake sample (if hidden then some secrets else none) | throw "the sample"
    same s!"proof {i} in the same bytes" (witnessFor whole (fun t => unit (t.at blake path)) == proof)
    same s!"proof {i} neighbours" (!hidden || showsOthers whole [(path, false)] == (← p.getObjValAs? Bool "neighbours"))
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
  for (s, i) in ← sizes "shown" do
    let value ← bin s "value"
    same s!"shown {i}: {← str s "why"}" (match getAt (← bin s "root") (← bin s "proof") (← pathFrom s) with
      | .ok (some t) => (match t.bare with | .value b => b == value | _ => false)
      | _ => false)
  for name in ["changes", "smallChanges"] do
    for (c, i) in ← sizes name do
      let hidden ← c.getObjValAs? Bool "private"
      let (root, witness, after) := (← bin c "root", ← bin c "witness", ← bin c "after")
      let .ok edits ← editsFrom c | throw "an edit"
      let given ← keysOf? c
      if name == "changes" then
        let .ok whole := treeOf blake sample (if hidden then some secrets else none) | throw "the sample"
        same s!"{name} {i} meets what the theorems ask" (met root witness whole)
        same s!"{name} {i} on the whole" (rootOf (whole.edited blake edits (if hidden then some secrets else none)) == some after)
        same s!"{name} {i} in the same bytes" (witnessFor whole (fun t => unit (t.edited blake edits (if hidden then some secrets else none))) == witness)
        same s!"{name} {i} neighbours" (!hidden || showsOthers whole (edits.map fun (p, e) => (p, match e with | .gone => true | _ => false)) == (← c.getObjValAs? Bool "neighbours"))
      same s!"{name} {i} through the witness" (rootOf (do (← openWitness root witness wide).edited blake edits (if hidden then some secrets else none)) == some after)
      if let some keys := given then
        same s!"{name} {i} with its keys" (rootOf (do (← openWitness root witness wide).edited blake edits (secretsBy edits given)) == some after)
        same s!"{name} {i} keys" (match (do (← openWitness root witness wide).keysOfEdit edits (.root stateKey) : Read _) with | .ok made => sameKeys made keys | _ => false)
        same s!"{name} {i} hash of the keys" (keysHash keys == (← bin c "keysHash"))
  let stateOf := fun (x : Json) (secrets : Option Secrets) => (do
    let .ok v := readVal (← bin x "state") | throw "a state does not read"
    let .ok t := treeOf blake v secrets | throw "a state"
    return t : Except String Tree)
  for x in ← items j "neighbours" do
    let t ← stateOf x none
    let asked ← match x.getObjVal? "edits" with
      | .ok _ => (do
        let .ok edits := ← editsFrom x | throw "the edits"
        return edits.map fun (p, e) => (p, match e with | .gone => true | _ => false) : Except String (List (List ByteArray × Bool)))
      | .error _ => pure [(← pathFrom x, false)]
    same s!"neighbours: {← str x "why"}" (showsOthers t asked == (← x.getObjValAs? Bool "neighbours"))
  let wrong ← j.getObjVal? "wrongKey"
  for name in ["right", "wrong"] do
    let one ← wrong.getObjVal? name
    let .ok edits ← editsFrom wrong | throw "an edit"
    let keys ← keysOf? one
    same s!"the {name} key" (rootOf ((← stateOf wrong (some secrets)).edited blake edits (secretsBy edits keys)) == some (← bin one "after"))
    same s!"the {name} key's hash" (keys.map keysHash == some (← bin one "keysHash"))
  let editRefused := fun {α : Type} (x : Read α) => match x with | .error (.edit _) => true | _ => false
  for x in ← items j "refusedKeys" do
    let .ok edits ← editsFrom x | throw "an edit"
    let t ← stateOf x (if ← x.getObjValAs? Bool "private" then some secrets else none)
    same s!"refused keys: {← str x "why"}" (editRefused (t.edited blake edits (← secretsFrom edits x)))
  for x in ← items j "refusedEdits" do
    let edits ← editsFrom x
    for s in [none, some secrets] do
      let t ← stateOf x s
      same s!"refused edit: {← str x "why"}" (editRefused (do t.edited blake (← edits) s))
  let covered ← j.getObjVal? "covered"
  let (hidden, open_) := (← stateOf covered (some secrets), ← stateOf covered none)
  same "covered root" (hidden.digest blake == (← bin covered "root") && open_.digest blake == (← bin covered "publicRoot"))
  let says := fun (x : Read Bool) (yes : Bool) => match x with | .ok b => b == yes | _ => false
  for c in ← items covered "cases" do
    let why ← str c "why"
    let .ok edits ← editsFrom c | throw "an edit"
    let (witness, root) := (← bin c "witness", hidden.digest blake)
    same s!"covered, {why}: witness" (witnessFor hidden (fun t => unit (t.covered blake edits (some secrets))) == witness)
    let refused ← c.getObjValAs? Bool "refused"
    same s!"covered, {why}: refused" (match hidden.edited blake edits (some secrets) with | .ok _ => !refused | .error (.edit _) => refused | _ => false)
    let .ok w := openWitness root witness wide | throw s!"covered, {why}: the witness does not open"
    for b in ← items c "by" do
      let (keys, given) := (← keysOf? b, ← secretsFrom edits b)
      let yes ← b.getObjValAs? Bool "covered"
      let by_ ← str b "why"
      same s!"covered, {why}, {by_}" (says (w.covered blake edits given) yes && says (hidden.covered blake edits given) yes)
      -- "Yes" says that a refusal is that of the public edit
      if yes then same s!"covered, {why}, {by_}: as in public" (match open_.edited blake edits none, hidden.edited blake edits given with
        | .ok a, .ok b => a.digest blake == b.strip.digest blake
        | .error (.edit a), .error (.edit b) => a == b
        | _, _ => false)
      if by_ == "all" then same s!"covered, {why}: the keys" (match w.keysOfEdit edits (.root stateKey), keys with | .ok made, some keys => sameKeys made keys | _, _ => false)
    let pub ← c.getObjVal? "public"
    same s!"covered, {why}: public witness" (witnessFor open_ (fun t => unit (t.covered blake edits none)) == (← bin pub "witness"))
    same s!"covered, {why}: public" (says (open_.covered blake edits none) (← pub.getObjValAs? Bool "without") && says (open_.covered blake edits (some secrets)) (← pub.getObjValAs? Bool "with"))
  let closed ← covered.getObjVal? "closed"
  let .ok edits ← editsFrom closed | throw "an edit"
  let .ok w := openWitness (hidden.digest blake) (← bin closed "witness") wide | throw "covered: the closed one does not open"
  for (b, i) in ← (do return (← items closed "by").zipIdx) do
    same s!"covered, closed {i}" (missingOf (w.covered blake edits (← secretsFrom edits b)))
  for c in ← items j "contradictions" do same s!"contradiction: {← str c "why"}" (editRefused (← editsFrom c))
  for c in ← items j "otherKeys" do
    let why ← str c "why"
    let .ok edits ← editsFrom c | throw "an edit"
    let (keys, after, yes) := (← secretsFrom edits c, (bin c "after").toOption, ← c.getObjValAs? Bool "covered")
    same s!"other keys, {why}" (says (hidden.covered blake edits keys) yes && rootOf (hidden.edited blake edits keys) == after)
    if yes then same s!"other keys, {why}: the state key" (rootOf (hidden.edited blake edits (some secrets)) == after)
  for x in ← items j "written" do
    let all ← hexes x "stateKeys"
    let mut now ← stateOf x (stateSecrets (all.take 1))
    let mut open_ ← stateOf x none
    for step in ← items x "steps" do
      let why ← str step "why"
      let .ok edits ← editsFrom step | throw "an edit"
      let had := all.take ((← step.getObjValAs? Nat "with") + 1)
      let some last := had.getLast? | throw "a state key"
      let (root, readers) := (← bin step "root", stateSecrets had)
      -- The readers, and a judge who has the keys of the edit and a witness for it
      let .ok next := now.edited blake edits readers | same s!"written, {why}" false
      same s!"written, {why}" (next.digest blake == root && next.good && next.whole)
      let made := now.keysOfEdit edits (.root last) ((had.dropLast.reverse).map .root)
      same s!"written, {why}: with the keys of the edit" (match made with
        | .ok keys =>
          let mine := secretsBy edits (some keys)
          let look := fun (t : Tree) => do let _ ← t.covered blake edits mine; unit (t.edited blake edits mine)
          (keysFrom (keysBytes keys)).toOption.any (sameKeys keys) && (match openWitness (now.digest blake) (witnessFor now look) wide with
            | .ok w => says (w.covered blake edits mine) true && rootOf (w.edited blake edits mine) == some root
            | .error _ => false)
        | .error _ => false)
      let .ok plain := open_.edited blake edits none | throw s!"written, {why}: in public"
      same s!"written, {why}: as in public" (next.strip.digest blake == plain.digest blake)
      now := next
      open_ := plain
  let random ← j.getObjVal? "randomEdits"
  let (hidden, open_) := (← stateOf random (some secrets), ← stateOf random none)
  for (c, i) in (← items random "cases").zipIdx do
    let .ok edits ← editsFrom c | throw "an edit"
    let keys ← keysOf? c
    let after := (bin c "after").toOption
    let hash ← bin c "keysHash"
    let got := hidden.edited blake edits (secretsBy edits keys)
    same s!"random edit {i}" (match got, after with | .ok t, some r => t.digest blake == r | .error (.edit _), none => true | _, _ => false)
    same s!"random edit {i} with the state key" (rootOf (hidden.edited blake edits (some secrets)) == after)
    same s!"random edit {i} in public" ((open_.edited blake edits none).toBool == after.isSome)
    same s!"random edit {i} is covered" (says (hidden.covered blake edits (secretsBy edits keys)) true)
    same s!"random edit {i} keys" (match hidden.keysOfEdit edits (.root stateKey), keys with | .ok made, some keys => sameKeys made keys && keysHash made == hash | _, _ => false)
  for m in ← items j "missing" do same s!"missing: {← str m "why"}" (missingOf (getAt (← bin m "root") (← bin m "proof") (← pathFrom m)))
  for r in ← items j "refused" do same s!"refused: {← str r "why"}" (refusedOf (openWitness (← bin r "root") (← bin r "proof") wide))

/-- How many of the vectors were looked at, and which do not agree. -/
def check (file : String) : String :=
  let (result, n, bad) := (do vectors (← Json.parse file) : Check Unit).run.run (0, #[])
  let bad := match result with | .ok _ => bad | .error e => bad.push s!"not read to the end: {e}"
  "{\"checked\":" ++ toString n ++ ",\"wrong\":[" ++ String.intercalate "," (bad.toList.map text) ++ "]}"

/-! ## Cases somebody else makes up: the same questions to every implementation -/

/-- `"missing"`, `"refused"`, or what came out. -/
def said {α : Type} (show_ : α → String) : Read α → String
  | .ok a => show_ a
  | .error (.missing _) => "missing"
  | .error _ => "refused"
def foundWords (t : Option Tree) : String := match t with
  | none => "nothing"
  | some t => match t.bare with
    | .value b => s!"value {digits (t.digest blake)} {digits b}"
    | .record b => s!"record {digits (t.digest blake)} {digits b}"
    | .top k n _ => s!"{match k with | .map => "map" | .list => "list" | .text => "text" | .bytes => "bytes"} {digits (t.digest blake)} {n}"
    | _ => "no state"

/-- What is made of a state (`op` = `make`), or what is said of a witness. -/
def oneCase (j : Json) : Except String Json := do
  let path ← hexes j "path"
  let edits ← (← items j "edits").mapM fun e => do
    let [p, kind, b] := (← e.getArr?).toList | throw "an edit"
    let (steps, b) := (← (← p.getArr?).toList.mapM fun x => do fromHex (← x.getStr?), ← fromHex (← b.getStr?))
    return (steps, match (← kind.getStr?) with | "value" => What.value b | "record" => What.record b | _ => What.gone)
  let edits := editsOf edits
  let at_ := fun (t : Tree) => do
    let path ← pathOf path
    if maxDepth < path.length then return none else t.at blake path
  let yes := fun (b : Bool) => toString b
  let root := fun (t : Tree) => digits (t.digest blake)
  if (← str j "op") == "make" then
    let key := (bin j "key").toOption
    let secrets := key.bind fun k => stateSecrets [k]
    let raw ← bin j "state"
    let .ok t := (do treeOf blake (← readVal raw) secrets : Read Tree) | throw "a state"
    let edited : Read Tree := do t.edited blake (← edits) secrets
    return Json.mkObj [("root", root t), ("proof", digits (witnessFor t fun t => unit (at_ t))), ("edit", said root edited),
      ("witness", digits (witnessFor t fun t => match edits with
        | .ok edits => match t.edited blake edits secrets with
          | .error (.missing d) => .error (.missing d)
          | .error _ => unit (t.covered blake edits secrets)
          | .ok _ => .ok ()
        | .error _ => .ok ())),
      ("covered", said yes (do t.covered blake (← edits) secrets)),
      ("keys", match key with
        | some key => said (fun k => digits (keysBytes k) ++ " " ++ digits (keysHash k)) (do t.keysOfEdit (← edits) (.root key))
        | none => "")]
  else
    let secrets := secretsBy (edits.toOption.getD []) (← match bin j "keys" with
      | .ok b => some <$> keysFrom b
      | .error _ => pure none)
    match openWitness (← bin j "root") (← bin j "witness") wide with
    | .error _ => return Json.mkObj [("opens", false)]
    | .ok t => return Json.mkObj [("opens", true), ("get", said foundWords (at_ t)), ("covered", said yes (do t.covered blake (← edits) secrets)),
        ("edit", said root (do t.edited blake (← edits) secrets))]
def cases (file : String) : String := "\n".intercalate ((file.splitOn "\n").filter (· ≠ "") |>.map fun line => match Json.parse line >>= oneCase with
  | .ok j => j.compress
  | .error e => Json.compress (Json.mkObj [("error", e)]))

end Oracle.StateTrees
