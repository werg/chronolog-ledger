import ChronologLedger.Kernel

/-!
# What a transition may take

It counts what its bytes say (`fuel_counted`), so no transition past its first stage counts more than the ledger allows (`fuel_bounded`), and
none more than whoever orders was told before anything was checked (`bound_holds`).
-/

namespace ChronologLedger

/-- What a transition counts is told by its bytes, whatever becomes of it. -/
theorem fuel_counted {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} : (transition c s tx).fuel = c.count tx.body := by
  unfold transition
  simp only
  repeat' split
  all_goals rfl

/-- **No transition counts more than the ledger allows**, accepted or refused, unless the first stage refused it: that one looks up
    nothing but whether it was carried out before. -/
theorem fuel_bounded {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} (later : (transition c s tx).stage ≠ 1) :
    (transition c s tx).fuel ≤ c.maxFuel := by
  rw [fuel_counted]
  unfold transition at later
  simp only at later
  split at later
  · exact absurd rfl later
  rename_i p syn
  simp only [syntaxStage, bind_ok, require_ok] at syn
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fits, _⟩ := syn
  exact fits.2.2.2.2.2.2.2.2.2

/-- **Nothing counts more than its bytes said it could**, whatever they are and whatever the state: so whoever
    bounds the sum of what the transitions of a batch say bounds what the batch takes. -/
theorem bound_holds {c : BatchContext} {s : LedgerState} {intent : ByteArray} {whole : Bool} :
    (receive c s intent whole).fuel ≤ workBound c.maxFuel intent c.bytes c.evidence := by
  unfold receive workBound
  simp only
  split
  · exact Nat.le_refl _
  split
  · rename_i h
    simp only [h]
    exact Nat.le_of_eq fuel_counted
  · split
    · exact Nat.le_refl _
    · exact bytes_counted _ _ _

end ChronologLedger
