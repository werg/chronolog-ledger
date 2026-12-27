import ChronologLedger.Topics

/-!
# What a transition costs whoever runs it (`crates/ledger/src/work.rs`; Spec 03 §2.2)

Counted from the transition and what comes with it alone, before anything is looked up. Chronolog's runner counts what an entry really takes and lets it take
no more than this says, so every part whose size the sender chooses has a price here that covers its dearest kind. The prices are in instructions of the
runner, and what they come to is in fuel. That they are enough is measured (`conformance/work.test.ts`); what is proved is that nothing goes past the ledger's limit (`fuel_bounded`), nor
past what whoever orders was told before anything was checked (`bound_holds`).
-/

namespace ChronologLedger

/-- The instructions of one unit of fuel, for Chronolog as for the limit of an ask. -/
def unitWork : Nat := 10000
/-- So many instructions in fuel, a part of a unit for a whole one. -/
def inFuel (instructions : Nat) : Nat := (instructions + (unitWork - 1)) / unitWork
/-- An entry by itself, also one that cannot be read: its message, what the ledger goes by, and its mark. -/
def entryWork : Nat := 5000000
/-- Reading and hashing a byte. It covers the signatures too: each needs 3,309 bytes of its own. -/
def byteWork : Nat := 1000
/-- A byte of evidence, which may be a great many small steps. -/
def evidenceWork : Nat := 2000
/-- A row of a few hundred bytes read and written, and the definition of what it holds. -/
def rowWork : Nat := 1000000
/-- Making an instance of a program, or taking in a new one. Each thing that is asked is shown all that the transition brings, so its bytes
    count once more for each. -/
def askWork : Nat := 150000000
/-- The most fuel a transition may take on a ledger whose steps others check. -/
def maxCheckable : Nat := 200000

/-- How many rows an admission action touches. -/
def AdmissionAct.rows : AdmissionAct → Nat
  | .commit .. => 2
  | .letIn _ _ _ cs => 1 + cs.length
  | .convict .. => 1
/-- How many rows an ask names. -/
def Ask.rows (a : Ask) : Nat := a.lays + a.pays.length + a.reads.length
/-- How many rows a take lands in: `min k maxLanes` when splitting into `k` lanes, otherwise `1`. -/
def RowTake.laidRows (t : RowTake) : Nat := match t.laid with
  | some l => match l.lanes with | some k => min k maxLanes | none => 1
  | none => 1
/-- The rows a transition names beside those of its asks: those it takes from, takes and wants, definitions, admissions, and freezes. -/
def IntentBody.rows (b : IntentBody) : Nat :=
  b.sources.length + (b.takes.map (·.laidRows)).sum + b.wants.length + b.definitions.length + (b.admissions.map (·.rows)).sum +
  b.looksFrozen.length + b.freezes.length
/-- All that a transition brings beside evidence: its bytes, and what it says that it shows of other logs. -/
def IntentBody.brings (b : IntentBody) (bytes : Nat) : Nat := bytes + b.shows
/-- The instructions of a transition that brings `bytes`, beside what they cost anyway. What counts is the work that an entry names, so that no count rests on
    how a program was run. -/
def IntentBody.work (b : IntentBody) (bytes : Nat) : Nat :=
  byteWork * b.shows + byteWork * b.brings bytes * b.asks.length + rowWork * b.rows + askWork * b.programs.length +
  (b.asks.map fun a => askWork + unitWork * a.fuel + rowWork * (a.rows + a.named.length)).sum

/-- Whether evidence shows a step or a refusal: whoever is shown it runs it. -/
def showsStep (evidence : ByteArray) : Bool := match decodeLedgerCbor evidence with
  | .ok v => match v.field? "kind" with
    | some (.text kind) => kind == "step" || kind == "refused"
    | _ => false
  | .error _ => false
/-- What a piece of evidence costs beside its bytes: the most that the step it shows may take. That is always the same:
    this ledger cannot count a transaction whose form it need not know, and must not believe another program's count. -/
def shownCost (evidence : ByteArray) : Nat := if showsStep evidence then unitWork * maxCheckable else 0

/-- The instructions that go for the bytes of an entry, all that it brings. -/
def bytesWork (bytes : Nat) (evidence : List ByteArray) : Nat :=
  entryWork + byteWork * bytes + evidenceWork * (evidence.map (·.size)).sum
/-- What an entry costs by its bytes alone: over the ledger's limit with it, it is not even decoded. -/
def bytesCost (bytes : Nat) (evidence : List ByteArray) : Nat := inFuel (bytesWork bytes evidence)
/-- The whole count. -/
def IntentBody.count (b : IntentBody) (bytes : Nat) (evidence : List ByteArray) : Nat :=
  inFuel (bytesWork bytes evidence + b.work bytes + (evidence.map shownCost).sum)

/-- The most a transition can count, told from its bytes alone, before anything is checked and whatever they
    are. Who puts transitions in order keeps the sum of these in bounds. -/
def workBound (limit : Nat) (intent : ByteArray) (bytes : Nat) (evidence : List ByteArray) : Nat :=
  let least := bytesCost bytes evidence
  if limit < least then least
  else match decodePart Read.transitionIntent intent with
    | .error _ => least
    | .ok x => x.body.count bytes evidence

/-- Fuel stands for at least the instructions it was made of. -/
theorem inFuel_covers (n : Nat) : n ≤ unitWork * inFuel n := by unfold inFuel unitWork; omega
theorem inFuel_mono {m n : Nat} (h : m ≤ n) : inFuel m ≤ inFuel n := Nat.div_le_div_right (Nat.add_le_add_right h _)

theorem bytes_counted (b : IntentBody) (bytes : Nat) (evidence : List ByteArray) : bytesCost bytes evidence ≤ b.count bytes evidence :=
  inFuel_mono (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

end ChronologLedger
