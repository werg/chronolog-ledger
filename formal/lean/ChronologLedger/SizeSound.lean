import ChronologLedger.History

/-!
# Nobody but its author decides whether a step can be shown (Spec 07 §7.2)

What a step counts rests on two things of the state, and neither changes while the step waits (`size_stays`). So nobody can make somebody else's step too large by what
they put beside its rows or into them.
-/

namespace ChronologLedger

/-- **What was accepted can be shown** to those who check the ledger. -/
theorem accepted_can_be_shown {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : transition c s tx = .accepted a) (checked : c.home.isSome) :
    stepSize s.sizes tx.body a.prepared.id (tx.body.brings c.bytes) a.prepared.uses.length ≤ maxStepBytes := by
  rcases (syntax_ok (accepted_stages h).syntaxOk).shown with none_ | fits
  · rw [none_] at checked; cases checked
  · exact fits

theorem lookup_put {κ α : Type} [DecidableEq κ] [BEq κ] [LawfulBEq κ] (t : List (κ × α)) (k : κ) (v : α) (j : κ) : (put t k v).lookup j = if j = k then some v else t.lookup j := by
  unfold put
  by_cases e : j = k
  · simp [e]
  · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr e, e, ↓reduceIte]
    induction t with
    | nil => rfl
    | cons x t ih =>
      obtain ⟨i, x⟩ := x
      by_cases f : i = k
      · have g : (j == i) = false := beq_eq_false_iff_ne.mpr fun g => e (g.trans f)
        rw [List.filter_cons_of_neg (by simp [f]), ih, List.lookup_cons, g]
      · rw [List.filter_cons_of_pos (by simp [f]), List.lookup_cons, List.lookup_cons, ih]

/-- A program that is there stays as it is, whatever is brought: a name is of one program only. -/
private theorem program_stays {id : Digest32} {q : ByteArray} : ∀ (brought : List ByteArray) (t : List (Digest32 × ByteArray)), t.lookup id = some q →
    (∀ p ∈ brought, programName p = id → p = q) → ((brought.map fun p => (programName p, p)).foldl (fun t (r, p) => put t r p) t).lookup id = some q
  | [], _, h, _ => h
  | p :: ps, t, h, one => by
    refine program_stays ps _ ?_ fun x hx => one x (List.mem_cons_of_mem _ hx)
    show (put t (programName p) p).lookup id = _
    rw [lookup_put]
    split
    · rename_i e; rw [one p List.mem_cons_self e.symm]
    · exact h

private theorem lookup_of_mem {α : Type} {id : Digest32} {x : α} : ∀ {l : List (Digest32 × α)}, (l.map Prod.fst).Nodup → (id, x) ∈ l → l.lookup id = some x
  | (k, v) :: l, nodup, h => by
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp h with e | h
    · cases e; simp
    · have : id ≠ k := fun e => nodup.1 (e ▸ (List.mem_map_of_mem h : (id, x).1 ∈ l.map Prod.fst))
      rw [List.lookup_cons, beq_eq_false_iff_ne.mpr this]
      exact lookup_of_mem nodup.2 h

/-- **What a step counts is the same after whatever others do.** `b` waits while `tx` goes through. Its programs are there, or it brings them, and the rows that
    it takes from are there before and after: without them it would be refused anyway. `one`: that a name is of one program only. -/
theorem size_stays {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (good : Good s) (h : transition c s tx = .accepted a) (apart : NoCollision s tx a)
    (one : ∀ p ∈ tx.body.programs, ∀ q ∈ s.programs.lookup (programName p), p = q) {b : IntentBody} {id : Digest32} {bytes topics : Nat}
    (asked : ∀ x ∈ b.asks, x.program ∉ b.programs.map programName → (s.programs.lookup x.program).isSome)
    (there : ∀ r, RowSource.row r ∈ b.sources → (s.laid.lookup r).isSome ∧ (a.next.laid.lookup r).isSome) :
    stepSize a.next.sizes b id bytes topics = stepSize s.sizes b id bytes topics := by
  refine size_rests_on (fun x hx own => ?_) fun r hr => ?_
  · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (asked x hx own)
    have next : a.next.programs = a.prepared.brought.foldl (fun t (r, q) => put t r q) s.programs := by rw [(accepted_stages h).nextIs]; rfl
    have := program_stays tx.body.programs s.programs hq fun p hp e => one p hp q (e ▸ hq)
    simp only [LedgerState.sizes, next, (syntax_ok (accepted_stages h).syntaxOk).brought, this, hq]
  · obtain ⟨old, new⟩ := there r hr
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp old
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp new
    have same : y.what = x.what := by
      rcases ((laid_next good (carried_deals (carried h)) apart).2 _ (lookup_mem hy)).2 with ⟨q, hq, e, w, _⟩ | ⟨_, _, _, _, _, _, not⟩
      · have : s.laid.lookup r = some q.2 := lookup_of_mem good.laid.1 (by rw [show r = q.1 from e]; exact hq)
        rw [hx] at this
        rw [show y.what = q.2.what from w, Option.some.inj this]
      · exact absurd (List.mem_map_of_mem (lookup_mem hx)) not
    simp only [LedgerState.sizes, hx, hy, Option.map_some, same]

end ChronologLedger
