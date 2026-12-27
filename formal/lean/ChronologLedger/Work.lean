import ChronologLedger.Topics

/-!
# What a transition costs whoever runs it (`crates/ledger/src/work.rs`; Spec 03 §2.2)

Counted from the transition and what comes with it alone, before anything is looked up. One unit is some hundreds of instructions of a
thing's program. Every part whose size the sender chooses has a price, each for its dearest kind, so
that no transition takes a replica much longer than its count says. That is measured
(`conformance/work.test.ts`); what is proved is that nothing goes past the ledger's limit (`fuel_bounded`), nor
past what whoever orders was told before anything was checked (`bound_holds`).
-/

namespace ChronologLedger

/-- An entry by itself, also one that cannot be read: its signature, what the ledger goes by, and its mark. -/
def entryWork : Nat := 5000
/-- Reading and hashing a byte. It covers the signatures too: each needs 3,309 bytes of its own. -/
def byteWork : Nat := 1
/-- A byte of evidence, which may be a great many small steps. -/
def evidenceWork : Nat := 3
/-- A row of a few hundred bytes read and written, and the definition of what it holds. -/
def rowWork : Nat := 1000
/-- Making an instance of a program, or taking in a new one. Each thing that is asked is shown all that the transition brings, so its bytes
    count once more for each. -/
def askWork : Nat := 40000
/-- The most a transition may take on a ledger whose steps others check. -/
def maxCheckable : Nat := 4000000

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
/-- The work of a transition that brings `bytes`, beside what they cost anyway. Everybody pays for the work they name, so that no count rests on
    how a program was run. -/
def IntentBody.work (b : IntentBody) (bytes : Nat) : Nat :=
  byteWork * b.shows + byteWork * b.brings bytes * b.asks.length + rowWork * b.rows + askWork * b.programs.length +
  (b.asks.map fun a => askWork + a.units + rowWork * (a.rows + if a.laws.isSome then 1 else 0)).sum

/-- Whether evidence shows a step or a refusal: whoever is shown it runs it. -/
def showsStep (evidence : ByteArray) : Bool := match decodeLedgerCbor evidence with
  | .ok v => match v.field? "kind" with
    | some (.text kind) => kind == "step" || kind == "refused"
    | _ => false
  | .error _ => false
/-- What a piece of evidence costs beside its bytes: the most that the step it shows may take. That is always the same:
    this ledger cannot count a transaction whose form it need not know, and must not believe another program's count. -/
def shownCost (evidence : ByteArray) : Nat := if showsStep evidence then maxCheckable else 0

/-- What an entry costs by its bytes alone, all that it brings: over the ledger's limit with it, it is not even decoded. -/
def bytesCost (bytes : Nat) (evidence : List ByteArray) : Nat :=
  entryWork + byteWork * bytes + evidenceWork * (evidence.map (·.size)).sum
/-- The whole count. -/
def IntentBody.count (b : IntentBody) (bytes : Nat) (evidence : List ByteArray) : Nat :=
  bytesCost bytes evidence + b.work bytes + (evidence.map shownCost).sum

/-- The most a transition can count, told from its bytes alone, before anything is checked and whatever they
    are. `pays`: what it costs to check how the entry pays. Who puts transitions in order keeps the sum of these in bounds. -/
def workBound (limit : Nat) (intent : ByteArray) (bytes : Nat) (evidence : List ByteArray) (pays : Nat := 0) : Nat :=
  let least := bytesCost bytes evidence
  if limit < least then least
  else match decodePart Read.transitionIntent intent with
    | .error _ => least
    | .ok x => x.body.count bytes evidence + pays

/-! ## How much memory it takes

Told from the bytes too, so that whoever runs transitions knows it before anything is loaded (`size.rs`). -/

/-- What a transition makes or destroys some of, as often as it says so. -/
def IntentBody.supplied (b : IntentBody) : Nat := (b.sources.filterMap (·.supply?)).length + (b.takes.filterMap (·.to_.supply?)).length
/-- The most rows it can reach, whatever is there and whether or not it is right. A row that two of its parts reach counts
    twice. -/
def IntentBody.mostRows (b : IntentBody) (looks : Nat) : Nat :=
  -- The mark of what it carries out, and the period of the marks beside it
  2 + looks + b.sources.length + (b.takes.map (·.laidRows)).sum +
  -- Whether they are frozen, and who may freeze
  b.looksFrozen.length + 2 * b.freezes.length +
  -- Definition, supply, and that a unit was made
  3 * b.supplied + 2 * b.definitions.length + b.programs.length +
  -- Law-governed admission rows
  (b.admissions.map (·.rows)).sum +
  -- The thing, its program, any admission checks, and what else it names
  (b.asks.map fun a => 2 + a.rows + if a.laws.isSome then 1 + b.programs.length else 0).sum
/-- 16 MiB beside the state, 8 bytes for each that it brings, and 256 KiB for each row with the nodes above it. -/
def roomFor (bytes rows : Nat) : Nat := 16 * 2 ^ 20 + 8 * bytes + 2 ^ 18 * rows

theorem bytes_counted (b : IntentBody) (bytes : Nat) (evidence : List ByteArray) : bytesCost bytes evidence ≤ b.count bytes evidence :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

end ChronologLedger
