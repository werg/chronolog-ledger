import ChronologLedger.Authorization
import ChronologLedger.SupplyHistory
import ChronologLedger.Window

/-!
# What holds of the money book, whatever the rules around it are (Spec 07 §8.2)

A vault's home runs `strike` and nothing of the ledger's rules. Here is that this is enough to follow a ledger (`by_the_book`), and what nobody can do who makes new
rules, even if they carry out entries that the rules refuse: a `BookRun` is any run of what the book lets through.

1. What there is and what was destroyed to leave come to just what there was and what was made for what came: `run_conservation`. Of the claim to a vault, what is made is what
   was deposited there, and what is destroyed is what is paid out.
2. Whoever signed nothing and gave no contract a say has afterwards what they had before: `untouched_balance`. Of a row that they laid others take only as it says (`Rows.untouched`).
3. Whoever signed loses at most what they were shown: `never_more_than_shown`.
4. What was signed takes effect at most once: `carried_out_once`, `once_until`.
5. What lies in a contract, its money and its state, leaves it only by its program's own word: `untouched_balance` and `untouched_state`, for a contract that nobody asked.
   That another program is in its place only after a notice is not said here.
-/

namespace ChronologLedger

/-! ## Home follows -/

private theorem book_mark (s : LedgerState) (x : Topic × Mark × Marked) : (s.mark x).book = s.book.mark x := by
  obtain ⟨t, m, b⟩ := x
  simp only [LedgerState.mark]
  split <;> rfl
private theorem book_marks : ∀ (xs : List (Topic × Mark × Marked)) (s : LedgerState), (xs.foldl LedgerState.mark s).book = xs.foldl LedgerState.mark s.book
  | [], _ => rfl
  | x :: xs, s => by rw [List.foldl_cons, List.foldl_cons, book_marks xs, book_mark]

/-- An accepted transition as the book did it. -/
def Accepted.booked (a : Accepted) (c : BatchContext) (tx : TransitionIntent) : Accepted :=
  { a with next := a.next.book, fuel := c.count tx.body, loaded := { a.loaded with admitted := [] }, settled := { a.settled with frozen := [] } }

/-- The book lets through what these facts are true of, and it needs nothing of the rules' tables for that. -/
theorem strikes {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : Carried c s tx a) : strike c s.book tx = .ok (a.booked c tx) := by
  obtain ⟨o, auth, reads, known, ⟨answers, asked, heard⟩, once, takes, dealt, supplies, atMs, nextIs⟩ := h
  have opens : bookOpens c s.book tx = .ok a.prepared := by
    simp only [bookOpens, bind_ok, require_ok, recode_ok, Except.ok.injEq]
    refine ⟨(), o.reads, _, o.named, _, o.planned, (), o.home, (), o.window.1, (), o.window.2, (), o.tried, (), o.fits, (), o.formed, (), o.shapes, (), o.asks, (), o.says, (), o.first, ?_⟩
    rw [← o.brought, ← o.uses]
  have readsOk : bookReads s.book tx.body a.prepared = .ok { a.loaded with admitted := [] } := by
    simp only [bookReads, bind_ok, each_ok, Except.ok.injEq]
    exact ⟨_, reads.things, (), reads.defined, _, reads.takes ▸ reads.rows, (), reads.takes ▸ reads.leave, by rw [← reads.takes]⟩
  have asksOk : bookAsks c s.book tx.body a.prepared a.statements { a.loaded with admitted := [] } = .ok a.heard := by
    simp only [bookAsks, bind_ok, require_ok, Except.ok.injEq]
    exact ⟨(), known, answers, asked, _, heard, (), once, rfl⟩
  have dealsOk : bookDeals c s.book tx.body { a.loaded with admitted := [] } a.heard = .ok { a.settled with frozen := [] } := by
    simp only [bookDeals, bind_ok, Except.ok.injEq]
    exact ⟨_, takes ▸ dealt, _, takes ▸ supplies, by rw [← takes, ← atMs]⟩
  simp only [strike, bind_ok, Except.ok.injEq]
  refine ⟨_, opens, _, auth, _, readsOk, _, asksOk, _, dealsOk, ?_⟩
  simp only [Accepted.booked, Accepted.mk.injEq, and_true]
  rw [nextIs]
  simp only [commit, LedgerState.book, List.foldl_nil]
  have marks := book_marks (marksOf tx.body a.prepared.id a.settled) s
  simp only [LedgerState.book] at marks
  rw [show marksOf tx.body a.prepared.id { a.settled with frozen := [] } = marksOf tx.body a.prepared.id a.settled from rfl, ← marks]

/-- **Home follows a ledger without its rules**: from the book of the state before, `strike` comes to the book of the state after, with the same deal. The rules may have refused
    what they liked, and may have written what they liked in tables of their own. -/
theorem by_the_book {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : transition c s tx = .accepted a) :
    ∃ b, strike c s.book tx = .ok b ∧ b.next = a.next.book ∧ b.settled.takes = a.settled.takes := ⟨_, strikes (carried h), rfl, rfl⟩

/-! ## What no rules can do -/

/-- Somebody signed a step, or signed the entry that carried it. -/
def Step.agreed (x : Step) (who : PrincipalId) : Prop :=
  (∃ sig ∈ x.tx.signatures, sig.any (x.context.verify who (sigPayload x.tx.body.logId x.tx.body.domainId x.did.prepared.id)) = true) ∨ x.context.author = some who
instance (x : Step) (who : PrincipalId) : Decidable (x.agreed who) := by unfold Step.agreed; infer_instance
/-- A thing was asked in a step, and answered. -/
def Step.asked (x : Step) (id : PrincipalId) : Prop := ∃ h ∈ x.did.heard, h.thing.id = id
instance (x : Step) (id : PrincipalId) : Decidable (x.asked id) := by unfold Step.asked; infer_instance

/-- **Whoever signed nothing keeps what they have**, and so does a contract that nobody asked: no rules and no committee can take it. -/
theorem untouched_balance {s t : LedgerState} {txs : List Step} (run : BookRun s txs t) (good : Good s) {k : AccountKey}
    (no : ∀ x ∈ txs, ¬x.agreed k.1 ∧ ¬x.asked k.1) : balanceOf s.accounts k ≤ balanceOf t.accounts k := by
  induction run with
  | nil => exact Nat.le_refl _
  | @step c s t tx a rest accepted apart _ ih =>
    refine Nat.le_trans (Nat.le_of_not_lt fun less => ?_) (ih (good_next good accepted apart) fun x hx => no x (List.mem_cons_of_mem _ hx))
    obtain ⟨noSign, noAsk⟩ := no _ List.mem_cons_self
    obtain ⟨_, _, _, _, leave⟩ := balance_falls_by_leave accepted good less
    rcases leave with ⟨agreed, _⟩ | ⟨x, hx, is, _⟩
    · refine noSign ?_
      unfold Agreed at agreed
      rw [← accepted.opened.home.1, ← accepted.opened.home.2] at agreed
      exact agreed.imp (fun ⟨sig, mem, signed⟩ => ⟨_, mem, signed⟩) id
    · exact noAsk ⟨x, hx, is⟩

/-- **Nobody writes in a contract's state but its own program**: which program and which laws it has, and all that it keeps, stay as they are for as long as it isn't asked. -/
theorem untouched_state {s t : LedgerState} {txs : List Step} (run : BookRun s txs t) {id : PrincipalId} (no : ∀ x ∈ txs, ¬x.asked id) (key : ByteArray) :
    look t.said (id, key) = look s.said (id, key) := by
  induction run with
  | nil => rfl
  | @step c s t tx a rest accepted apart _ ih =>
    rw [ih fun x hx => no x (List.mem_cons_of_mem _ hx)]
    refine Classical.byContradiction fun new => ?_
    obtain ⟨x, hx, is, _⟩ := state_by_its_word accepted new
    exact no _ List.mem_cons_self ⟨x, hx, is⟩

end ChronologLedger
