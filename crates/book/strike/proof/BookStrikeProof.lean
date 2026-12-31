import BookStrike
/-!
What `crates/book/strike` reckons, proved over the Lean that Charon and Aeneas make of the Rust that `crates/book` runs. `AsTheKernel.lean` proves that this is
what `Strike` of the kernel says.
-/
open Aeneas Aeneas.Std Result
namespace BookStrikeProof

/-- Which gives pay for what is asked (`Strike.counts`). -/
theorem counts_eq (toOwn owed : Bool) : book_strike.counts toOwn owed ⦃ b => b = (!toOwn && !owed) ⦄ := by
  unfold book_strike.counts
  cases toOwn <;> cases owed <;> simp

theorem settle_balance_eq (balance takenOut paidIn : U128) :
    book_strike.settle_balance balance takenOut paidIn ⦃ r =>
      match r with
      | some v => takenOut.val ≤ balance.val ∧ balance.val - takenOut.val + paidIn.val ≤ U128.max ∧ v.val = balance.val - takenOut.val + paidIn.val
      | none => ¬ (takenOut.val ≤ balance.val ∧ balance.val - takenOut.val + paidIn.val ≤ U128.max) ⦄ := by
  unfold book_strike.settle_balance
  step as ⟨o, ho⟩
  cases o with
  | none => simp only at ho; rw [WP.spec_ok]; omega
  | some after =>
    simp only at ho
    have h := U128.checked_add_bv_spec after paidIn
    rw [WP.spec_ok]
    cases hadd : U128.checked_add after paidIn with
    | none => rw [hadd] at h; simp only at h; omega
    | some v => rw [hadd] at h; simp only at h; exact ⟨by omega, by omega, by omega⟩

/-- Sum of amounts given out of the `k`th across a list of moves. -/
def takenFrom (k : Nat) : List book_strike.Move → Nat
  | [] => 0
  | m :: ms => (if m.«from».val = k then m.n.val else 0) + takenFrom k ms

private theorem takenFrom_append (k : Nat) (a b : List book_strike.Move) :
    takenFrom k (a ++ b) = takenFrom k a + takenFrom k b := by
  induction a with
  | nil => simp [takenFrom]
  | cons m ms ih => simp [takenFrom, ih, Nat.add_assoc]

/-- What has to hold of the one that `m` takes from, once those of `before` are carried out: there is one, and enough is left. -/
def Holds (lots : List U128) (before : List book_strike.Move) (m : book_strike.Move) : Prop :=
  ∃ x, lots[m.«from».val]? = some x ∧ takenFrom m.«from».val before + m.n.val ≤ x.val

/-- **The moves go through just when each holds after those before it.** Then there is left what was there without all that was given. -/
theorem strike_moves_eq (lots : Slice U128) (moves : Slice book_strike.Move) :
    book_strike.strike_moves lots moves ⦃ r =>
      match r with
      | some left =>
        left.val.length = lots.val.length ∧
        (∀ (t : Nat) (ht : t < moves.val.length), Holds lots.val (moves.val.take t) moves.val[t]) ∧
        (∀ (k : Nat) (hk : k < lots.val.length) (hl : k < left.val.length), (left.val[k]'hl).val + takenFrom k moves.val = (lots.val[k]'hk).val)
      | none => ∃ (t : Nat) (ht : t < moves.val.length), ¬ Holds lots.val (moves.val.take t) moves.val[t] ⦄ := by
  unfold book_strike.strike_moves
  have copied : book_strike.strike_moves_loop0 lots (alloc.vec.Vec.new U128) 0#usize ⦃ left => left.val = lots.val ⦄ := by
    unfold book_strike.strike_moves_loop0
    apply loop.spec_decr_nat (measure := fun st : alloc.vec.Vec U128 × Usize => lots.val.length - st.2.val)
      (inv := fun st => st.2.val ≤ lots.val.length ∧ st.1.val = lots.val.take st.2.val)
    · rintro ⟨left, i⟩ ⟨hi_le, same⟩
      dsimp only at hi_le same ⊢
      simp only [book_strike.strike_moves_loop0.body]
      split <;> rename_i hlt
      · have hi_lt : i.val < lots.val.length := by scalar_tac
        have hroom : lots.val.length ≤ Usize.max := by scalar_tac
        have short : left.val.length = i.val := by rw [same, List.length_take]; omega
        step as ⟨x, hx⟩
        step as ⟨left1, hleft1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hleft1, same, hi1, hx, List.take_succ_eq_append_getElem hi_lt]
      · rw [WP.spec_ok]; dsimp only
        have hi_eq : i.val = lots.val.length := by scalar_tac
        rw [same, hi_eq, List.take_length]
    · dsimp only; exact ⟨by scalar_tac, by simp⟩
  step with copied as ⟨left0, same0⟩
  unfold book_strike.strike_moves_loop1
  apply loop.spec_decr_nat (measure := fun st : alloc.vec.Vec U128 × Usize => moves.val.length - st.2.val)
    (inv := fun st =>
      st.2.val ≤ moves.val.length ∧
      st.1.val.length = lots.val.length ∧
      (∀ (t : Nat) (_ : t < st.2.val) (hm : t < moves.val.length), Holds lots.val (moves.val.take t) (moves.val[t]'hm)) ∧
      ∀ (k : Nat) (hk : k < lots.val.length) (hl : k < st.1.val.length),
        (st.1.val[k]'hl).val + takenFrom k (moves.val.take st.2.val) = (lots.val[k]'hk).val)
  · rintro ⟨left, j⟩ ⟨hj_le, hlen, hall, hcons⟩
    dsimp only at hj_le hlen hall hcons ⊢
    simp only [book_strike.strike_moves_loop1.body]
    split <;> rename_i hlt
    · have hj_lt : j.val < moves.val.length := by scalar_tac
      have hroom : moves.val.length ≤ Usize.max := by scalar_tac
      step as ⟨m, hm⟩
      -- Any reason why this one doesn't hold is one why not all of them do
      have fails : ¬ Holds lots.val (moves.val.take j.val) m →
          ∃ (t : Nat) (ht : t < moves.val.length), ¬ Holds lots.val (moves.val.take t) moves.val[t] :=
        fun h => ⟨j.val, hj_lt, by rw [← hm]; exact h⟩
      split <;> rename_i hge
      · rw [WP.spec_ok]
        refine fails fun h => ?_
        obtain ⟨x, hx, _⟩ := h
        have := (List.getElem?_eq_some_iff.mp hx).1
        scalar_tac
      · have hfrom : m.«from».val < lots.val.length := by scalar_tac
        have hfrom_l : m.«from».val < left.val.length := by omega
        have hsum := hcons m.«from».val hfrom hfrom_l
        have hlot : lots.val[m.«from».val]? = some (lots.val[m.«from».val]'hfrom) := List.getElem?_eq_getElem hfrom
        step as ⟨cur, hcur⟩
        have hcur' : cur.val + takenFrom m.«from».val (moves.val.take j.val) = (lots.val[m.«from».val]'hfrom).val := by
          rw [← hsum, hcur]
        step as ⟨o, ho⟩
        cases o with
        | none =>
          simp only at ho
          rw [WP.spec_ok]
          refine fails fun ⟨x, hx, enough⟩ => ?_
          rw [hlot] at hx; cases hx
          omega
        | some rem =>
          simp only at ho
          step as ⟨_, back, _, hback⟩
          step as ⟨j1, hj1⟩
          have hthis : Holds lots.val (moves.val.take j.val) m := ⟨_, hlot, by omega⟩
          refine ⟨by omega, by simp [hback, hlen], fun t ht hmt => ?_, fun k hk hkl => ?_, by omega⟩
          · by_cases htj : t < j.val
            · exact hall t htj hmt
            · have hteq : t = j.val := by omega
              subst hteq; rw [← hm]; exact hthis
          · rw [hj1, List.take_succ_eq_append_getElem hj_lt, takenFrom_append, ← hm]
            have ht := hcons k hk (by omega)
            by_cases hkr : m.«from».val = k
            · subst hkr
              have hg : (back rem).val[m.«from».val]'hkl = rem := by simp [hback]
              rw [hg]
              simp only [takenFrom, if_true]; omega
            · have hg : (back rem).val[k]'hkl = left.val[k]'(by omega) := by simp [hback, List.getElem_set_ne hkr]
              rw [hg]
              simp only [takenFrom, hkr, if_false, Nat.add_zero]
              exact ht
    · rw [WP.spec_ok]
      have hj_eq : j.val = moves.val.length := by scalar_tac
      have htake : moves.val.take j.val = moves.val := by rw [hj_eq, List.take_length]
      refine ⟨hlen, fun t ht => hall t (by omega) ht, fun k hk hl => ?_⟩
      have hc := hcons k hk hl
      rw [htake] at hc
      exact hc
  · dsimp only
    refine ⟨by scalar_tac, by rw [same0], fun t ht => by scalar_tac, fun k hk hl => ?_⟩
    have h0 : (0#usize).val = 0 := rfl
    rw [h0]; simp only [List.take_zero, takenFrom, Nat.add_zero, same0]

/-- One obligation is covered iff `due_ok` holds and either `due = 0`, `paid` overflowed `u128` (`paid_ok = false`, so `paid ≥ 2^128 > due`), or `due ≤ paid`. -/
def obligationCovered (o : book_strike.Obligation) : Prop :=
  o.due_ok = true ∧ (o.due.val = 0 ∨ o.paid_ok = false ∨ o.due.val ≤ o.paid.val)

theorem all_covered_eq (items : Slice book_strike.Obligation) :
    book_strike.all_covered items ⦃ b =>
      b = true ↔ ∀ (k : Nat) (hk : k < items.val.length), obligationCovered items.val[k] ⦄ := by
  unfold book_strike.all_covered book_strike.all_covered_loop
  apply loop.spec_decr_nat (measure := fun j : Usize => items.val.length - j.val)
    (inv := fun j : Usize => j.val ≤ items.val.length ∧
      ∀ (k : Nat) (hk : k < items.val.length), k < j.val → obligationCovered items.val[k])
  · intro j ⟨hj_le, hj_inv⟩
    simp only [book_strike.all_covered_loop.body]
    split <;> rename_i hlt
    · have hj_lt : j.val < items.val.length := by scalar_tac
      have hroom : items.val.length ≤ Usize.max := by scalar_tac
      step as ⟨item, hitem⟩
      by_cases hdok : item.due_ok = true
      · rw [if_pos hdok]
        split <;> rename_i hpos
        · by_cases hpok : item.paid_ok = true
          · rw [if_pos hpok]
            split <;> rename_i hltp
            · rw [WP.spec_ok]; simp only [Bool.false_eq_true, false_iff]
              intro hall
              have := hall j.val hj_lt
              rw [← hitem] at this
              rcases this.2 with h0 | hnp | hge
              · scalar_tac
              · rw [hpok] at hnp; cases hnp
              · scalar_tac
            · step as ⟨j1, hj1⟩
              refine ⟨by omega, fun k hk hkj1 => ?_, by omega⟩
              by_cases hkj : k < j.val
              · exact hj_inv k hk hkj
              · have hkeq : k = j.val := by omega
                subst hkeq; rw [← hitem]
                exact ⟨hdok, Or.inr (Or.inr (by scalar_tac))⟩
          · rw [if_neg hpok]
            step as ⟨j1, hj1⟩
            refine ⟨by omega, fun k hk hkj1 => ?_, by omega⟩
            by_cases hkj : k < j.val
            · exact hj_inv k hk hkj
            · have hkeq : k = j.val := by omega
              subst hkeq; rw [← hitem]
              have hpf : item.paid_ok = false := by cases hp : item.paid_ok <;> simp_all
              exact ⟨hdok, Or.inr (Or.inl hpf)⟩
        · step as ⟨j1, hj1⟩
          refine ⟨by omega, fun k hk hkj1 => ?_, by omega⟩
          by_cases hkj : k < j.val
          · exact hj_inv k hk hkj
          · have hkeq : k = j.val := by omega
            subst hkeq; rw [← hitem]
            exact ⟨hdok, Or.inl (by scalar_tac)⟩
      · rw [if_neg hdok, WP.spec_ok]; simp only [Bool.false_eq_true, false_iff]
        intro hall
        have := hall j.val hj_lt
        rw [← hitem] at this
        exact absurd this.1 hdok
    · rw [WP.spec_ok]
      have hj_eq : j.val = items.val.length := by scalar_tac
      exact ⟨fun _ k hk => hj_inv k hk (by omega), fun _ => rfl⟩
  · exact ⟨by scalar_tac, fun _ _ h => by scalar_tac⟩

#print axioms counts_eq
#print axioms settle_balance_eq
#print axioms strike_moves_eq
#print axioms all_covered_eq
end BookStrikeProof
