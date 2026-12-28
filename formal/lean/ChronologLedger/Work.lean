import ChronologLedger.Topics

/-!
# What a transition costs whoever runs it (`crates/book/src/work.rs`, `crates/rules/src/work.rs`; Spec 03 §2.2, Spec 07 §7.2)

Counted from the entry's bytes alone, before anything is looked up. Chronolog bills evidence directly at 125 instructions/byte
(1 fuel = 80 bytes), so the step's witness size follows directly from `topics` and `fuel`: `9,300 * topics + 80 * fuel`.
-/

namespace ChronologLedger

/-- The instructions of one unit of fuel, for Chronolog as for the limit of an ask. -/
def unitWork : Nat := 10000
/-- So many instructions in fuel, a part of a unit for a whole one. -/
def inFuel (instructions : Nat) : Nat := (instructions + (unitWork - 1)) / unitWork
/-- An entry by itself, also one that cannot be read: its message, and the mark of what it carries out once. -/
def entryWork : Nat := 450 * unitWork
/-- Reading and hashing a byte. -/
def byteWork : Nat := 1000
/-- A row that something is taken from, with the definition and the supply of what lies there. -/
def rowWork : Nat := 420 * unitWork
/-- A take: the balance it goes to, or the row it is laid in. -/
def takeWork : Nat := 300 * unitWork
/-- One more row that a contract or a take lays, and one of another contract that is read. -/
def laidWork : Nat := 160 * unitWork
/-- A want, a statement, a contract that is asked. -/
def partWork : Nat := 130 * unitWork
/-- An asset that is new. -/
def definitionWork : Nat := 260 * unitWork
/-- Somebody a contract may pay. -/
def payWork : Nat := 300 * unitWork
/-- A signature that is looked at, with the key of whoever gave it. -/
def signerWork : Nat := 230 * unitWork
/-- The rules' own part: an entry by itself, and each row that they look at. -/
def rulesEntryWork : Nat := 150 * unitWork
def rulesRowWork : Nat := 130 * unitWork
/-- Per-byte evidence cost charged by Chronolog's runner: 125 instructions/byte = 80 bytes/fuel. -/
def evidenceInstPerByte : Nat := 125
/-- Maximum evidence bytes per topic (name, roots, 256-level path in `StateTree`). -/
def evidencePerTopic : Nat := 9300
/-- Maximum evidence bytes per unit of fuel (`unitWork / evidenceInstPerByte = 80`). -/
def evidencePerFuel : Nat := 80
/-- Maximum step evidence size for checkable vaults (512 KiB). -/
def maxStepBytes : Nat := 512 * 1024

/-- How many rows a take lays beside the first (`lanes`). -/
def RowTake.moreLanes (t : RowTake) : Nat := match t.laid.bind (·.lanes) with
  | some k => min k maxLanes - 1
  | none => 0
/-- What it takes the book to ask a contract, beside telling it the deal. -/
def Ask.work (a : Ask) : Nat := partWork + laidWork * (a.lays + a.reads.length) + payWork * a.pays.length

/-- What the bytes of an entry say beside its deal, for what it counts: how large the book's part is, who signed statements, and whom the contracts want to see among the signers. -/
structure Brings where
  bytes : Nat := 0
  statements : List (List PrincipalId) := []
  contracts : List (List PrincipalId) := []

/-- All whose signature is looked at, each once. -/
def Deal.lookedAt (d : Deal) (b : Brings) : List PrincipalId := (d.signers ++ b.statements.flatten ++ b.contracts.flatten).eraseDups

/-- The most keys that Chronolog has ready for an entry. -/
def maxLookedAt : Nat := 64

/-- Instructions of the book itself, beside what those it asks take. -/
def Deal.bookInstructions (d : Deal) (b : Brings) : Nat :=
  entryWork + byteWork * (b.bytes + d.shows) + rowWork * d.sources.length + takeWork * d.takes.length +
  laidWork * (d.takes.map (·.moreLanes)).sum + partWork * (d.wants.length + b.statements.length) +
  definitionWork * d.definitions.length + (d.asks.map (·.work)).sum + signerWork * (d.lookedAt b).length
def Deal.bookFuel (d : Deal) (b : Brings) : Nat := inFuel (d.bookInstructions b)

/-- The most that the book tells the contracts, with room for the rows, takes and ids of the largest deal: Chronolog's runner hands down 1 MiB for all of them. -/
def maxToldBytes : Nat := 960 * 1024
/-- A row of another contract that is read, at its largest. -/
def readBytes : Nat := 4300
/-- Whether that is enough for all that a deal of `bytes` has them told: what it says and brings itself, the rows of other logs, and those of other contracts. -/
def Deal.canBeTold (d : Deal) (bytes : Nat) : Prop := bytes + d.shows + readBytes * (d.asks.map (·.reads.length)).sum ≤ maxToldBytes
instance (d : Deal) (bytes : Nat) : Decidable (d.canBeTold bytes) := by unfold Deal.canBeTold; infer_instance

/-- What a contract may take in all: what it named, and what it takes to be told of a deal of `bytes` and of `shows` bytes of other logs. -/
def Ask.may (a : Ask) (bytes shows : Nat) : Nat := a.fuel + inFuel (byteWork * (bytes + shows))
/-- What the whole deal may take, with all that it asks (`total_book_fuel`). -/
def Deal.totalBookFuel (d : Deal) (b : Brings) : Nat := d.bookFuel b + (d.asks.map (·.may b.bytes d.shows)).sum

/-- What the rules take themselves, for an entry of `bytes` that may be shown `shows` bytes of other logs, and in which they look at `rows` (`rules_fuel`). -/
def rulesFuel (bytes shows rows : Nat) : Nat := inFuel (rulesEntryWork + byteWork * (bytes + shows) + rulesRowWork * rows)

/-- What an entry counts that nobody can read. -/
def bytesCost (bytes : Nat) : Nat := inFuel (rulesEntryWork + byteWork * bytes)

/-- Step evidence bound from topic count and book fuel (Spec 07 §7.2, Spec 03 §6): `9,300 * topics + 80 * fuel`. -/
def stepEvidenceBound (topics fuel : Nat) : Nat :=
  evidencePerTopic * topics + evidencePerFuel * fuel

/-- Fuel stands for at least the instructions it was made of. -/
theorem inFuel_covers (n : Nat) : n ≤ unitWork * inFuel n := by unfold inFuel unitWork; omega
theorem inFuel_mono {m n : Nat} (h : m ≤ n) : inFuel m ≤ inFuel n := Nat.div_le_div_right (Nat.add_le_add_right h _)

theorem bytes_counted (bytes shows rows : Nat) : bytesCost bytes ≤ rulesFuel bytes shows rows :=
  inFuel_mono (by simp only [Nat.mul_add]; omega)

end ChronologLedger
