import ChronologLedger.Kernel

/-!
# The money book by itself (Spec 07 §8, Spec 03 §2.2 and §6; `crates/book`)

What a vault's home runs of a ledger: that nothing is made or lost, that nothing leaves without its owner's word,
and that contracts answer for themselves. It knows nothing of the rules around it: not who may enter what,
what is frozen, or what the rules cost.

`strike` is written out here by itself, so that one can read all that home goes by. Any rules
(`ArbitraryRules`) can only refuse what `strike` lets through and can change nothing else in the book
(`rules_only_refuse`, `by_the_book`).
-/

namespace ChronologLedger

/-- What of a ledger is the book's: everything except the rules' `frozen` table. -/
def LedgerState.book (s : LedgerState) : LedgerState := { s with frozen := [] }

/-- That it was signed as it stands, for this ledger and this time, and is new. -/
def bookOpens (c : BatchContext) (s : LedgerState) (tx : BookTx) : Result Prepared := do
  let d := tx.deal
  require (readsBack d = true) Read.invalid
  let id ← recode Read.invalid (txId d tx.own)
  let plan ← recode Read.invalid (planId d tx.own)
  require (d.logId = s.logId ∧ d.domainId = s.domainId) "intent:wrong_domain"
  require (∀ t ∈ d.validFromMs, t ≤ c.effectiveTimeMs) "bounds:not_yet"
  require (∀ t ∈ d.validUntilMs, c.effectiveTimeMs ≤ t) "bounds:over"
  checkOnce d c.effectiveTimeMs
  require d.fits "bounds:exceeded"
  require (wellFormed d tx.signatures) "intent:malformed_inputs"
  checkRowShapes d
  checkAskShapes d
  require (onlySayers d id) "intent:no_say"
  let brings ← resolveBrings d.asks tx.brings
  require (¬s.done d.once) "once:done"
  .ok ⟨id, plan, tx.own, brings, bookTopicsOf d id⟩

/-- What it takes from, whose word it has for that, and which contracts it asks. -/
def bookReads (s : LedgerState) (d : Deal) (p : Prepared) : Result Loaded :=
  readStage s d p

/-- What the contracts say to it. -/
def bookAsks (c : BatchContext) (s : LedgerState) (d : Deal) (p : Prepared) (statements : List (Digest32 × StatementCore)) (a : Loaded) : Result (List Heard) :=
  askStage c s d p statements a

/-- One deal, in which everybody gets what is due to them. -/
def bookDeals (c : BatchContext) (s : LedgerState) (d : Deal) (a : Loaded) (heard : List Heard) : Result Settled := do
  let takes := a.takes ++ heard.flatMap (·.takes)
  let after ← deal c.effectiveTimeMs a.rows (d.wants ++ heard.flatMap (·.wants)) takes
  checkKeeps d.sources (keptBy heard) a.rows after takes
  let supply ← settleSupplies (s.ledgered d) takes
  .ok ⟨c.effectiveTimeMs, takes, after, supply, []⟩

/-- **All that the book does with a `BookTx`**, and all that home runs. -/
def strike (c : BatchContext) (s : LedgerState) (tx : BookTx) : Result Accepted := do
  let p ← bookOpens c s tx
  let statements ← authenticate c tx.deal tx.signatures p.id
  let a ← bookReads s tx.deal p
  let heard ← bookAsks c s tx.deal p statements a
  let x ← bookDeals c s tx.deal a heard
  .ok ⟨commit s tx.deal p a x, c.bookCount tx.deal, p, statements, a, heard, x⟩

/-- Any rules sitting above `book` (Spec 03 §2.2 and §6): may inspect `Entry` before the book runs
    (`letsIn`, their `admit`) and inspect `leftHolders` after the book runs (`settle`), updating only its own private state `α`
    or refusing. It has zero write access to the book's state. -/
structure ArbitraryRules (α : Type) where
  letsIn : α → Entry → Result Unit
  settle : α → Entry → List AccountKey → Result α

/-- Run arbitrary rules `r` above `book`'s `strike`: rules may refuse before or after `strike`,
    and otherwise the book transitions via `strike`. -/
def runWithRules {α : Type} (r : ArbitraryRules α) (c : BatchContext) (rs : α) (bs : LedgerState) (e : Entry) : α × LedgerState :=
  match r.letsIn rs e with
  | .error _ => (rs, bs)
  | .ok () => match ownHash e.own with
    | .error _ => (rs, bs)
    | .ok ownDigest => match strike c bs (e.toBookTx ownDigest) with
      | .error _ => (rs, bs)
      | .ok a =>
        let left := leftHolders e.deal a.loaded.rows a.settled.takes (c.effectiveTimeMs / 86400000)
        match r.settle rs e left with
        | .error _ => (rs, bs)
        | .ok rs' => (rs', a.next)

end ChronologLedger
