import ChronologLedger.Cbor

/-!
# Tables, and roots that commit to them

A ledger's state as rows of bytes, and what it takes to show one of them to somebody who has only the root. How the root
comes from the rows is Chronolog's: a prolly tree (`ProllyRows.lean`) or the state tree (`StateTreeRows.lean`). The rules
and the disputes use nothing of either but what a `Commitment` says.
-/

namespace ChronologLedger

/-- Each table by its name, each row by its key. -/
abbrev Tables := List (String × List (ByteArray × ByteArray))

/-- The row is in the table with this name, or, if there is no value, nothing is there at its key. -/
def RowIs (tables : Tables) (table : String) (key : ByteArray) : Option ByteArray → Prop
  | some v => ∃ rows, (table, rows) ∈ tables ∧ (key, v) ∈ rows
  | none => ∀ rows, (table, rows) ∈ tables → key ∉ rows.map Prod.fst

/-- A root of tables, and a check of a proof that the row at a key is this one or that there is none. What it accepts is
    so in all tables with that root, if the hash can be trusted (`Apart`) for what is hashed in the check and in
    making the root. -/
structure Commitment where
  rootOf : Tables → Result Digest32
  shows : (root : Digest32) → (table : String) → (key : ByteArray) → (value : Option ByteArray) → (proof : ByteArray) → Result Unit
  Apart : Tables → (root : Digest32) → (table : String) → (key : ByteArray) → (value : Option ByteArray) → (proof : ByteArray) → Prop
  sound : ∀ {tables root table key value proof}, shows root table key value proof = .ok () → rootOf tables = .ok root →
    Apart tables root table key value proof → RowIs tables table key value

end ChronologLedger
