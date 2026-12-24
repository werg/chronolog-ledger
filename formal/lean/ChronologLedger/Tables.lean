import ChronologLedger.Cbor

/-!
# Topics as rows, and roots that commit to them

A ledger's state as rows, and what it takes to show one of them to somebody who has only the root. How the root comes
from the rows is Chronolog's (`TopicTree.lean`). The rules and the disputes use nothing of it but what a `Commitment`
says.
-/

namespace ChronologLedger

/-- What stands at a row's place in its topic. -/
inductive Row where
  | bytes (b : ByteArray)
  /-- 64 bytes in one hash of their own: a device. -/
  | record (b : ByteArray)
  /-- A map in one place, which goes in one write: marks of one period. -/
  | marks (rows : List (ByteArray × ByteArray))
  deriving DecidableEq

/-- Each topic by its name, each row by its place in it: its table's number, then its key (Spec 14 §2). -/
abbrev Tables := List (String × List (ByteArray × Row))

/-- Two rows that say the same: a map's entries have no order. -/
def Row.Same : Row → Row → Prop
  | .marks xs, .marks ys => ∀ x, x ∈ xs ↔ x ∈ ys
  | a, b => a = b
theorem Row.Same.refl : ∀ a : Row, a.Same a
  | .marks _ => fun _ => Iff.rfl
  | .bytes _ | .record _ => rfl
theorem Row.Same.trans {a b c : Row} (h : a.Same b) (k : b.Same c) : a.Same c := by
  cases a <;> cases b <;> simp only [Row.Same, reduceCtorEq] at h <;> cases c <;> simp only [Row.Same, reduceCtorEq] at k ⊢
  · exact h.trans k
  · exact h.trans k
  · exact fun x => (h x).trans (k x)

/-- The row is in the topic with this name, or, if there is no value, nothing is there at its place. -/
def RowIs (tables : Tables) (topic : String) (key : ByteArray) : Option Row → Prop
  | some v => ∃ rows w, (topic, rows) ∈ tables ∧ (key, w) ∈ rows ∧ w.Same v
  | none => ∀ rows, (topic, rows) ∈ tables → key ∉ rows.map Prod.fst

/-- A root of a state, and a check of a proof that the row at a place is this one or that there is none. -/
structure Commitment where
  rootOf : Tables → Result Digest32
  shows : (root : Digest32) → (topic : String) → (key : ByteArray) → (value : Option Row) → (proof : ByteArray) → Result Unit

/-- That what a check accepts is so in all states with that root, if the hash can be trusted (`Apart`) for what is hashed
    in the check and in making the root. -/
structure Commitment.Sound (c : Commitment) where
  Apart : Tables → (root : Digest32) → (topic : String) → (key : ByteArray) → (value : Option Row) → (proof : ByteArray) → Prop
  sound : ∀ {tables root topic key value proof}, c.shows root topic key value proof = .ok () → c.rootOf tables = .ok root →
    Apart tables root topic key value proof → RowIs tables topic key value

end ChronologLedger
