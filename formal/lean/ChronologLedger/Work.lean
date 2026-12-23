import ChronologLedger.Objects

/-!
# What a transition costs whoever runs it (`work.ts`, `crates/ledger/src/work.rs`; Spec 03 §2.2)

Counted from the transition and what comes with it alone, before anything is looked up. One unit is one
step of a predicate. Every part whose size the sender chooses has a price, each for its dearest kind, so
that no transition takes a replica much longer than its count says. That is measured
(`conformance/work.test.ts`); what is proved is that nothing goes past the ledger's limit (`fuel_bounded`), nor
past what whoever orders was told before anything was checked (`bound_holds`).
-/

namespace ChronologLedger

/-- The transition by itself, with its receipts. -/
def transitionWork : Nat := 2000
/-- Reading and hashing a byte. It covers the signatures too: each needs 3,309 bytes of its own. -/
def byteWork : Nat := 1
/-- A byte of evidence, which may be a great many small steps. -/
def evidenceWork : Nat := 3
/-- A row of a few hundred bytes read and written, and the definition of what it holds. -/
def rowWork : Nat := 1000
/-- An object with all that is in it, or a capability with all it came from. -/
def objectWork : Nat := 10000
/-- Reading and checking a program, and making what a predicate sees. -/
def predicateWork : Nat := 40000
/-- `CHECKABLE_FUEL`: the most a transition may take on a ledger whose steps others check. -/
def maxCheckable : Nat := 4000000

/-- The rows a transition names: those it takes from, takes and wants, definitions and imports. -/
def IntentBody.rows (b : IntentBody) : Nat :=
  b.sources.length + b.takes.length + b.wants.length + b.definitions.length +
  b.readOnlyRefs.countP fun | .imported .. => true | _ => false
/-- The objects and capabilities it names. -/
def IntentBody.named (b : IntentBody) : Nat :=
  b.consumedInputs.length + b.proposedOutputs.length + b.capabilityUses.length + b.revocations.length +
  b.readOnlyRefs.countP fun | .object _ => true | _ => false

/-- Every redeemer, wherever it stands. -/
def IntentBody.redeemers (b : IntentBody) : List Redeemer :=
  b.consumedInputs.filterMap (·.redeemer) ++ b.takes.flatMap (fun t => t.redeemer.toList ++ t.supply.toList) ++
  b.proposedOutputs.flatMap (fun o => o.redeemer.toList ++ o.grant.toList) ++ b.revocations.filterMap (·.redeemer)

/-- The work of a transition that brings `bytes`, without the steps of its predicates and without evidence. -/
def IntentBody.work (b : IntentBody) (bytes : Nat) : Nat :=
  transitionWork + byteWork * bytes + rowWork * b.rows + objectWork * b.named + predicateWork * (b.redeemers.length + b.programs.length)
/-- The most steps its predicates may take. -/
def IntentBody.steps (b : IntentBody) : Nat := (b.redeemers.map (·.fuelLimit)).sum

/-- Whether evidence shows a step or a refusal: whoever is shown it runs it. -/
def showsStep (evidence : ByteArray) : Bool := match decodeLedgerCbor evidence with
  | .ok v => match v.field? "kind" with
    | some (.text kind) => kind == "step" || kind == "refused"
    | _ => false
  | .error _ => false
/-- What a piece of evidence costs: its bytes, and the most that the step it shows may take. That is always the same:
    this ledger cannot count a transaction whose form it need not know, and must not believe another program's count. -/
def evidenceCost (evidence : ByteArray) : Nat :=
  evidenceWork * evidence.size + if showsStep evidence then maxCheckable else 0

/-- What bytes alone cost, all a transition brings: over the ledger's limit with it, it is not even decoded. -/
def bytesCost (bytes : Nat) (evidence : List ByteArray) : Nat := byteWork * bytes + evidenceWork * (evidence.map (·.size)).sum
/-- The whole count, but for the steps its own predicates take. -/
def IntentBody.count (b : IntentBody) (bytes : Nat) (evidence : List ByteArray) : Nat := b.work bytes + (evidence.map evidenceCost).sum

/-- The most a transition can count, told from its bytes alone, before anything is checked and whatever they
    are. Who puts transitions in order keeps the sum of these in bounds. -/
def workBound (limit : Nat) (intent : ByteArray) (bytes : Nat) (evidence : List ByteArray) : Nat :=
  let least := bytesCost bytes evidence
  if limit < least then least
  else match decodePart Read.transitionIntent intent with
    | .error _ => least
    | .ok x => x.body.count bytes evidence + x.body.steps

theorem bytes_counted (b : IntentBody) (bytes : Nat) (evidence : List ByteArray) : bytesCost bytes evidence ≤ b.count bytes evidence := by
  have each : evidenceWork * (evidence.map (·.size)).sum ≤ (evidence.map evidenceCost).sum := by
    induction evidence with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      exact Nat.add_le_add (Nat.le_add_right _ _) ih
  have own : byteWork * bytes ≤ b.work bytes := by
    unfold IntentBody.work
    omega
  exact Nat.add_le_add own each

end ChronologLedger
