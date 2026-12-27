import ChronologLedger.Shown
import ChronologLedger.Work
import ChronologLedger.Allowance
import ChronologLedger.Blake3

/-!
# What work costs, and who has some for nothing (Spec 20 §2.5; `crates/ledger/src/fees.rs`)

Here are the config, what an entry says of how it pays, and what shows that somebody is a member of the log. What is taken for an entry is in
`Enter.lean`.
-/

namespace ChronologLedger

/-- What every member of the log may cause for nothing: so many units in each window. It counts for the person, whichever of their devices writes. -/
structure Share where
  units : Nat
  /-- For how long the ledger goes by what the log said of a member. -/
  lastsMs : Nat
  /-- Which of the log's audiences are its members. -/
  audience : String
  windowMs : Nat
  deriving DecidableEq
structure Fees where
  /-- The account that gets what is paid. -/
  to_ : PrincipalId
  asset : ResourceId
  /-- For each unit that is not free. -/
  price : U256
  share : Option Share
  deriving DecidableEq

/-- Two slots of a seat, that of a device and that of a cohort, and until when the second says that the person is in it. -/
structure Opens where
  slots : ByteArray
  until_ : Nat
  cohort : Nat
  deriving DecidableEq
/-- A member, by the number of their seat in the log. -/
structure Seat where
  /-- What shows that the device is theirs. Not needed while the ledger still goes by what it was shown before. -/
  opens : Option Opens
  number : Nat
  deriving DecidableEq
/-- How an entry pays. It is under the signature of the entry alone, and nobody else who signs the transaction has to do with it. -/
structure PaysFee where
  /-- Who wrote the entry. -/
  by_ : PrincipalId
  /-- More than this it never costs. -/
  most : U256
  seat : Option Seat
  deriving DecidableEq
/-- Whether it brings rows of the log that every device has to check first. -/
def PaysFee.shows (p : PaysFee) : Bool := (p.seat.bind (·.opens)).isSome

/-- Rows of the log's own list of members, that Chronolog checked against a state which its signers agreed on. -/
structure Right where
  throughMs : Nat
  rows : List ShownEntryRow
  deriving DecidableEq

/-- What everything of a member of the log is found by. -/
def memberId (seat : Nat) : Digest32 := prefixedHash "chronolog-ledger/member/v1" (bigEndian 4 seat)
def PaysFee.member (p : PaysFee) (f : Fees) : Option Digest32 := if f.share.isSome then p.seat.map (memberId ·.number) else none

/-- What a paid entry does beside its transaction: it takes from its author, gives to whom the config names, and counts for a member. -/
def feeUses (f : Fees) (p : PaysFee) : Uses :=
  [(.account p.by_, .write), (.account f.to_, .add)] ++ (p.member f).toList.map (.member ·, .write)
/-- What the rows of a right cost: their proofs, and the signatures under the state they are of. -/
def rightWork : Nat := 4 * entryWork
/-- The rows that paying can reach: the money of both, the device, and the share. -/
def feeRows : Nat := 4

namespace Read
def share (v : CborVal) : Result Share := do
  let [u, l, a, w] ← record ["units", "lastsMs", "audience", "windowMs"] v | throw invalid
  return ⟨← u64 u, ← u64 l, ← text a, ← u64 w⟩
def fees (v : CborVal) : Result Fees := do
  let [t, a, p, s] ← record ["to", "asset", "price", "share"] v | throw invalid
  return ⟨← digest t, ← digest a, ← amount p, ← opt share s⟩
/-- Two slots at the end of the longest way. -/
def maxSlots : Nat := 1 + 2 * (36 + 32 * 10)
def opens (v : CborVal) : Result Opens := do
  let [s, u, c] ← record ["slots", "until", "cohort"] v | throw invalid
  let s ← bytes s
  unless s.size ≤ maxSlots do throw invalid
  return ⟨s, ← u32 u, ← u32 c⟩
def seat (v : CborVal) : Result Seat := do
  let [o, n] ← record ["opens", "number"] v | throw invalid
  return ⟨← opt opens o, ← u32 n⟩
def paysFee (v : CborVal) : Result PaysFee := do
  let [b, m, s] ← record ["by", "most", "seat"] v | throw invalid
  let m ← amount m
  unless m.val < 2 ^ 128 do throw invalid
  return ⟨← digest b, m, ← opt seat s⟩
end Read

/-! ## Who is a member

A seat is a record of 64 bytes in the log's list `seats`. Its second half is the root of a tree of salted slots, one for each device of a person and one
for each cohort that they are in (Chronolog's docs/AUTHORITY_MODEL.md §2.10). -/

def seatKey (use : String) : Digest32 := Blake3.hash ("chronolog/state-tree/v1/seat-" ++ use).toUTF8
#guard (seatKey "device").toList.take 4 == [0xfe, 0xad, 0x92, 0xe8] && (seatKey "cohort").toList.take 4 == [0x75, 0x6e, 0x36, 0x34] && (seatKey "inner").toList.take 4 == [0xe7, 0x34, 0x7d, 0x83]

def lowestFirst (size n : Nat) : ByteArray := ⟨((List.range size).map fun i => (n >>> (8 * i)).toUInt8).toArray⟩
def fromLowest (b : ByteArray) : Nat := b.data.toList.foldr (fun x n => x.toNat + 256 * n) 0

/-- One slot as it is shown: its place, its salt and what lies beside its way up. -/
structure Slot_ where
  at_ : Nat
  salt : ByteArray
  beside : List ByteArray
def readSlot (steps : Nat) (b : ByteArray) : Slot_ :=
  ⟨fromLowest (b.extract 0 4), b.extract 4 36, (List.range steps).map fun i => b.extract (36 + 32 * i) (68 + 32 * i)⟩
def readSlots (b : ByteArray) : Option (Slot_ × Slot_) :=
  let steps := (b.data[0]?.map (·.toNat)).getD 0
  let size := 36 + 32 * steps
  if 2 ≤ steps ∧ steps < 11 ∧ b.size = 1 + 2 * size then some (readSlot steps (b.extract 1 (1 + size)), readSlot steps (b.extract (1 + size) b.size)) else none
/-- Up from a digest, at a place in its row; none if the way is too short for that place. -/
def Slot_.top (s : Slot_) (digest : Digest32) : Option Digest32 :=
  let (digest, at_) := s.beside.foldl (fun (digest, at_) other =>
    (Blake3.keyedHash (seatKey "inner") (if at_ % 2 = 1 then other ++ digest else digest ++ other), at_ / 2)) (digest, s.at_)
  if at_ = 0 then some digest else none
/-- Whether a device and a cohort until some minute are both in the seat with this root. -/
def inSlots (root : Digest32) (slots : Slot_ × Slot_) (device : Digest32) (cohort until_ : Nat) : Bool :=
  slots.1.top (Blake3.keyedHash (seatKey "device") (slots.1.salt ++ device)) = some root ∧
  slots.2.top (Blake3.keyedHash (seatKey "cohort") (slots.2.salt ++ lowestFirst 4 cohort ++ lowestFirst 4 until_ ++ lowestFirst 24 0)) = some root

/-- When something of the log ends, given in minutes; what has no end lasts longer than any date. -/
def endOf (minute : Nat) : Nat := if minute = 2 ^ 32 - 1 then 2 ^ 64 - 1 else minute * 60000
/-- How a seat names a device that somebody only signed in on. -/
def onSignIn (device : Digest32) : Digest32 := sha256 ("chronolog/seat/on-a-sign-in/v1".toUTF8 ++ device)

/-- Until when the log says that the holder of a key is a member. None if it does not say so by this. -/
def memberUntil (f : Share) (number : Nat) (o : Opens) (r : Right) (by_ : PrincipalId) : Option Nat := do
  let [seat, cohort] := r.rows | none
  guard (seat.path = [.text "seats", .index number] ∧ cohort.path = [.text "audience", .text f.audience, .text "cohorts", .text (toString o.cohort)])
  let record ← seat.value
  guard (record.size = 64)
  let slots ← readSlots o.slots
  let root := record.extract 32 64
  guard (inSlots root slots by_ o.cohort o.until_ ∨ inSlots root slots (onSignIn by_) o.cohort o.until_)
  let ends ← (cohort.value.bind fun v => (decodeAs Read.u32 v).toOption)
  return min (min (min (2 ^ 64 - 1) (r.throughMs + f.lastsMs)) (endOf o.until_)) (endOf ends)

end ChronologLedger
