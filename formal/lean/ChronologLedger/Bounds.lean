import ChronologLedger.History

/-!
# What a transition may take (Spec 03 §2.2, Spec 07 §7.2)

It counts what its bytes say (`fuel_counted`), so no transition past its first stage counts more than the ledger allows (`fuel_bounded`),
and what it shows of other logs is counted too (`shown_counted`).
On a checkable ledger, accepted steps satisfy the step evidence cap (`accepted_step_evidence_within_cap`).
-/

namespace ChronologLedger

/-- What a transition counts is told by its bytes, whatever becomes of it. -/
theorem fuel_counted {c : BatchContext} {s : LedgerState} {e : Entry} : (transition c s e).fuel = c.counted e := by
  unfold transition
  simp only
  repeat' split
  all_goals rfl

/-- **No transition counts more than the ledger allows**, accepted or refused, unless the first stage refused it. -/
theorem fuel_bounded {c : BatchContext} {s : LedgerState} {e : Entry} (later : (transition c s e).stage ≠ 1) :
    (transition c s e).fuel ≤ c.maxFuel := by
  rw [fuel_counted]
  unfold transition at later
  simp only at later
  split at later
  · exact absurd rfl later
  rename_i p syn
  rw [BatchContext.counted, ite_eq_left (syntax_ok syn).counted]
  exact (syntax_ok syn).counted

/-- **What is shown of other logs is paid for**: nothing that goes past its first stage shows more than the book counts for it. -/
theorem shown_counted {c : BatchContext} {s : LedgerState} {e : Entry} (later : (transition c s e).stage ≠ 1) :
    byteWork * c.shownSize ≤ unitWork * c.bookCount e.deal := by
  unfold transition at later
  simp only at later
  split at later
  · exact absurd rfl later
  rename_i p syn
  have once : byteWork * c.shownSize ≤ byteWork * e.deal.shows := Nat.mul_le_mul_left _ (syntax_ok syn).shows
  have bookLe : unitWork * e.deal.bookFuel c.brought ≤ unitWork * c.bookCount e.deal := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  refine Nat.le_trans ?_ (Nat.le_trans (inFuel_covers _) bookLe)
  unfold Deal.bookInstructions
  rw [Nat.mul_add]
  omega

/-- **Accepted step evidence fits in 512 KiB (Spec 07 §7.2, Spec 03 §6):** on a checkable ledger (`c.home.isSome`),
    every accepted step's evidence bound `9,300 * topics + 80 * bookFuel`, the topic of the book itself among them, is at most `maxStepBytes = 512 KiB`. -/
theorem accepted_step_evidence_within_cap {c : BatchContext} {s : LedgerState} {e : Entry} {a : Accepted}
    (h : transition c s e = .accepted a) (checked : c.home.isSome) :
    stepEvidenceBound (e.bookTopics a.prepared.id) (c.bookCount e.deal) ≤ maxStepBytes := by
  rcases (syntax_ok (accepted_stages h).syntaxOk).shown with none_ | ⟨fits, _⟩
  · rw [none_] at checked; cases checked
  · exact fits

end ChronologLedger
