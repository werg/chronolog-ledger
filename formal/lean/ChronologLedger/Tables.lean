import ChronologLedger.StateTree

/-!
# A ledger's rows as one state

Chronolog keeps the state of a program that uses topics as one value: a map of the topics, each a map of its tables, each with its rows or, where there is only
one, that row itself (its `docs/BATCH_PROGRAMS.md`; Spec 14 §2). A row is bytes, or an amount. Whoever has the root can be shown a row by its path. The rules use nothing
of that but what a `Commitment` says; that Chronolog's tree is one is proved in `StateTreeRows.lean`.
-/

namespace ChronologLedger
open StateTree

/-- What stands at a row's place. To an amount others can add without looking what is there. -/
inductive Cell where
  | bytes (b : ByteArray)
  | amount (n : Nat)
  deriving DecidableEq

/-- A number as canonical CBOR has it, of any size. -/
def numberBytes (n : Nat) : ByteArray :=
  if n < 2 ^ 64 then headBytes 0 n else
    let width := n.log2 / 8 + 1
    headBytes 6 2 ++ (headBytes 2 width ++ bigEndian width n)
/-- A row as a value of the tree: a long one is cut in pieces. -/
def Cell.val : Cell → Val
  | .bytes b => if b.size ≤ pieceBytes then .plain (headBytes 2 b.size ++ b) else .long .bytes b
  | .amount n => .plain (numberBytes n)

/-- Rows, each by its path: the steps of its topic, of its table, and of its key if the table has several. -/
abbrev StateRows := List (List ByteArray × Cell)

/-- What stands under one step of the rows, each by the rest of its path. -/
def rowsBelow (step : ByteArray) (rows : StateRows) : StateRows := rows.filterMap fun (path, cell) => match path with
  | first :: rest => if first = step then some (rest, cell) else none
  | [] => none
/-- The row of which this is the whole path. -/
def ends (rows : StateRows) : Option Cell := (rows.find? (·.1.isEmpty)).map (·.2)
/-- The value with these rows, whose paths have so many steps at most. -/
def nest : Nat → StateRows → Val
  | 0, _ => .map []
  | depth + 1, rows => .map ((rows.filterMap (·.1.head?)).eraseDups.map fun step => (step, match ends (rowsBelow step rows) with
    | some cell => cell.val
    | none => nest depth (rowsBelow step rows)))
/-- Maximum number of path steps in a state tree (domain segments + topic segments + `""` + table + key). -/
def maxRowDepth : Nat := 16

/-- The state of a ledger with these rows. -/
def stateOf (rows : StateRows) : Val := nest maxRowDepth rows

/-- Every row has a place of its own, with at most `maxRowDepth` steps, and none stands on the way to another. -/
structure Laid (rows : StateRows) : Prop where
  steps : ∀ r ∈ rows, r.1 ≠ [] ∧ r.1.length ≤ maxRowDepth
  apart : ∀ r ∈ rows, ∀ q ∈ rows, r.1 <+: q.1 → r = q

instance (rows : StateRows) : Decidable (Laid rows) :=
  decidable_of_iff ((∀ r ∈ rows, r.1 ≠ [] ∧ r.1.length ≤ maxRowDepth) ∧ ∀ r ∈ rows, ∀ q ∈ rows, r.1 <+: q.1 → r = q) ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

/-- The row is there, or, if there is none, nothing is at its path. -/
def RowIs (rows : StateRows) (path : List ByteArray) : Option Cell → Prop
  | some cell => (path, cell) ∈ rows
  | none => path ∉ rows.map Prod.fst

/-- A root of a state, none if two rows are in one place, and a check of a proof that the row at a path is this one or that there is none. -/
structure Commitment where
  rootOf : StateRows → Result Digest32
  shows : (root : Digest32) → (path : List ByteArray) → (value : Option Cell) → (proof : ByteArray) → Result Unit

/-- That what a check accepts is so in all states with that root, if the hash can be trusted (`Apart`) for what is hashed
    in the check and in making the root. -/
structure Commitment.Sound (c : Commitment) where
  Apart : StateRows → (root : Digest32) → (path : List ByteArray) → (value : Option Cell) → (proof : ByteArray) → Prop
  sound : ∀ {rows root path value proof}, path ≠ [] → c.shows root path value proof = .ok () → c.rootOf rows = .ok root →
    Apart rows root path value proof → RowIs rows path value

end ChronologLedger
