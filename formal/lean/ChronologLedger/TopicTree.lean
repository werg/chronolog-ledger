import ChronologLedger.StateTreeLayout
import ChronologLedger.Tables

/-!
# Topics in a state tree (Spec 14 §2)

A map of topics by name, and each topic a map of its rows, whose steps are byte strings. A topic with nothing in it is
not there.
-/

namespace ChronologLedger.StateTree

/-- A byte string as a value: plain, or cut in pieces if it is long. -/
def bytesVal (b : ByteArray) : Val := if b.size ≤ pieceBytes then .plain (headBytes 2 b.size ++ b) else .long .bytes b

def rowTree : Row → Read Tree
  | .bytes b => treeOf blake (bytesVal b) none
  | .record b => if b.size = 64 then .ok (.record b) else .error (.value "a record has 64 bytes")
  | .marks rows => treeOf blake (.map (rows.map fun (k, v) => (bytesStep k, bytesVal v))) none

/-- A map of trees that stand already. -/
def mapTree (members : List (ByteArray × Tree)) : Read Tree := do
  closeTop .map members.length (← mapOf 256 0 (members.map fun (step, t) => (blake (.key step), t)))

def topicTree (rows : List (ByteArray × Row)) : Read Tree := do
  mapTree (← rows.mapM fun (k, v) => do return (bytesStep k, ← rowTree v))
/-- The state tree of a ledger's topics. -/
def topicsTree (tables : Tables) : Read Tree := do
  mapTree (← (tables.filter (·.2 ≠ [])).mapM fun (name, rows) => do return (textStep name, ← topicTree rows))

/-- What a witness must show for a row: the topic's place has the tree of `value`, or there is nothing at it. -/
def showsRow (root : Digest32) (witness : ByteArray) (limits : WitnessLimits) (topic : String) (key : ByteArray) (value : Option Row) : Read Tree := do
  let w ← openWitness root witness limits
  match ← w.at blake [textStep topic, bytesStep key], value with
  | none, none => return w
  | some shown, some v =>
    if shown.digest blake = (← rowTree v).digest blake then return w else throw (.witness "another row")
  | _, _ => throw (.witness "another row")

/-- What a reader's refusal is called where only that it refused matters. -/
def Err.text : Err → String
  | .missing _ => "tree:missing"
  | .witness _ => "tree:witness"
  | .edit _ => "tree:edit"
  | .value _ => "tree:value"

/-- The topics' state tree, for witnesses within `limits`. -/
def commitment (limits : WitnessLimits) : Commitment where
  rootOf tables := ((topicsTree tables).map (·.digest blake)).mapError Err.text
  shows root topic key value witness := ((showsRow root witness limits topic key value).map fun _ => ()).mapError Err.text

end ChronologLedger.StateTree
