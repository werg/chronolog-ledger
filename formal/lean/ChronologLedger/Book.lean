import ChronologLedger.Kernel

/-!
# The money book by itself (Spec 07 §8; `crates/book`)

What a vault's home runs of a ledger: that nothing is made or lost, that nothing leaves without its owner's word, and that contracts answer for themselves. It knows
nothing of the rules around it: not who may enter what, which programs are let in or under which laws, what is frozen, what an entry may cost.

`strike` is written out here by itself, so that one can read all that home goes by. The rules can refuse what it lets through and can change nothing else: what an
accepted transition leaves of the book is what `strike` leaves (`by_the_book`). So whatever is proved of `strike` holds whatever the rules are and whoever wrote them.
-/

namespace ChronologLedger

/-- What of a ledger is the book's: everything but the rules' own tables. -/
def LedgerState.book (s : LedgerState) : LedgerState := { s with admitted := [], admitCommits := [], frozen := [] }

/-- That it was signed as it stands, for this ledger and this time, and is new. -/
def bookOpens (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) : Result Prepared := do
  let b := tx.body
  require (readsBack b = true) Read.invalid
  let id ← recode Read.invalid (txId b)
  let plan ← recode Read.invalid (planId b)
  require (b.logId = s.logId ∧ b.domainId = s.domainId) "intent:wrong_domain"
  require (∀ t ∈ b.validFromMs, t ≤ c.effectiveTimeMs) "bounds:not_yet"
  require (∀ t ∈ b.validUntilMs, c.effectiveTimeMs ≤ t) "bounds:over"
  checkOnce b c.effectiveTimeMs
  require b.fits "bounds:exceeded"
  require (wellFormed tx) "intent:malformed_inputs"
  checkRowShapes b
  checkAskShapes b
  require (onlySayers b id) "intent:no_say"
  require (¬s.done b.once) "once:done"
  .ok ⟨id, plan, b.programs.map fun p => (programName p, p), c.uses b id⟩

/-- What it takes from, whose word it has for that, and which contracts it asks. -/
def bookReads (s : LedgerState) (b : IntentBody) (p : Prepared) : Result Loaded := do
  let things ← collect (readThing s.said none p.id) b.asks.zipIdx
  each (checkDefinition s b fun who => who ∈ b.signers ∨ who ∈ things.map (·.id)) b.definitions.zipIdx
  let takes := b.gos p.id
  let rows ← loadRows (s.ledgered b) b.sources s.accounts s.laid takes
  each (checkTake (s.ledgered b) b.signers) takes
  .ok ⟨things, takes, rows, []⟩

/-- What the contracts say to it. -/
def bookAsks (c : BatchContext) (s : LedgerState) (b : IntentBody) (p : Prepared) (statements : List (Digest32 × StatementCore)) (a : Loaded) : Result (List Heard) := do
  require (∀ t ∈ a.things, hasProgram s p t.ask.program = true) "ask:unknown_program"
  let answers ← collect (putQuestion c.answers (told c b p statements a)) a.things
  let heard ← collect (hearThing ⟨s.ledgered b, p.uses, b.sources, a.rows, p.brought.map Prod.fst, none⟩) (a.things.zip answers).zipIdx
  require (b.once.at_ ∈ b.signers ∨ ∃ h ∈ heard, h.thing.id = b.once.at_ ∧ h.said.once = true) "once:not_by_its_account"
  .ok heard

/-- One deal, in which everybody gets what is due to them. -/
def bookDeals (c : BatchContext) (s : LedgerState) (b : IntentBody) (a : Loaded) (heard : List Heard) : Result Settled := do
  let takes := a.takes ++ heard.flatMap (·.takes)
  let after ← deal c.effectiveTimeMs a.rows (b.wants ++ heard.flatMap (·.wants)) takes
  let supply ← settleSupplies (s.ledgered b) takes
  .ok ⟨c.effectiveTimeMs, takes, after, supply, []⟩

/-- **All that the book does with an entry**, and all that home runs. -/
def strike (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) : Result Accepted := do
  let p ← bookOpens c s tx
  let statements ← authenticate c tx p.id
  let a ← bookReads s tx.body p
  let heard ← bookAsks c s tx.body p statements a
  let x ← bookDeals c s tx.body a heard
  .ok ⟨commit s tx.body p a heard x, c.count tx.body, p, statements, a, heard, x⟩

end ChronologLedger
