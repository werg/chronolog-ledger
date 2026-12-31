import BookStrikeProof
import Strike
/-!
**What the Rust strikes is what the kernel says** (`Strike.lean`): a give counts for what is asked just when it does there, and the gives of a deal go through just when
they do there, leaving as much in each.
-/
open Aeneas Aeneas.Std Result BookStrikeProof
namespace AsTheKernel

theorem counts_is (l : Strike.Lot) (g : Strike.Give) :
    book_strike.counts (decide (g.to = l.owner)) g.owed ⦃ b => b = Strike.counts l g ⦄ := by
  refine WP.spec_mono (counts_eq _ _) fun b hb => ?_
  simp [hb, Strike.counts]

/-- What the Rust is told of a lot and of a give: how much. -/
def LotIs (l : Strike.Lot) (x : U128) : Prop := x.val = l.n
def MoveIs (g : Strike.Give) (m : book_strike.Move) : Prop := m.«from».val = g.from_ ∧ m.n.val = g.n

theorem taken_cons (k : Nat) (g : Strike.Give) (gs : List Strike.Give) : Strike.taken k (g :: gs) = (if g.from_ = k then g.n else 0) + Strike.taken k gs := by
  simp [Strike.taken, Strike.all]

theorem taken_upto (k : Nat) : ∀ (gs : List Strike.Give) (j : Nat) (hj : j < gs.length), gs[j].from_ = k → Strike.taken k (gs.take j) + gs[j].n ≤ Strike.taken k gs
  | g :: gs, 0, _, h => by simp only [List.getElem_cons_zero] at h ⊢; simp [taken_cons, h, Strike.taken, Strike.all]
  | g :: gs, j + 1, hj, h => by
    have := taken_upto k gs j (by simpa using hj) (by simpa using h)
    simp only [List.take_succ_cons, taken_cons, List.getElem_cons_succ]; omega

theorem moves_left : ∀ {gs : List Strike.Give} {s s' : Strike.State}, Strike.moves s gs = some s' →
    ∀ k l, s[k]? = some l → ∃ l', s'[k]? = some l' ∧ l'.n + Strike.taken k gs = l.n := by
  intro gs
  induction gs with
  | nil => intro s s' h k l hl; cases h; exact ⟨l, hl, by simp [Strike.taken, Strike.all]⟩
  | cons g gs ih =>
    intro s s' h k l hl
    simp only [Strike.moves] at h
    split at h
    · rename_i s1 h1
      unfold Strike.move at h1
      split at h1
      · rename_i x hx
        split at h1
        · rename_i hle
          cases h1
          have hk := (List.getElem?_eq_some_iff.mp hl).1
          by_cases hkg : g.from_ = k
          · subst hkg
            rw [hl] at hx; cases hx
            obtain ⟨l', h2, h3⟩ := ih h g.from_ { l with n := l.n - g.n } (by
              rw [List.getElem?_append_left (by simpa using hk)]; simp [hk])
            exact ⟨l', h2, by simp only at h3; rw [taken_cons, if_pos rfl]; omega⟩
          · obtain ⟨l', h2, h3⟩ := ih h k l (by
              rw [List.getElem?_append_left (by simpa using hk), List.getElem?_set_ne hkg]; exact hl)
            exact ⟨l', h2, by rw [taken_cons, if_neg hkg]; omega⟩
        · cases h1
      · cases h1
    · cases h

theorem taken_same {gs : List Strike.Give} {ms : List book_strike.Move} (k : Nat) (h : List.Forall₂ MoveIs gs ms) : takenFrom k ms = Strike.taken k gs := by
  induction h with
  | nil => rfl
  | cons h _ ih => obtain ⟨h1, h2⟩ := h; simp only [takenFrom, taken_cons, h1, h2, ih]

/-- **The gives of a deal go through in Rust just when they do in Lean's kernel,** and leave as much in each. -/
theorem strike_is (s : Strike.State) (gs : List Strike.Give) (lots : Slice U128) (moves : Slice book_strike.Move)
    (hl : List.Forall₂ LotIs s lots.val) (hm : List.Forall₂ MoveIs gs moves.val) (there : ∀ g ∈ gs, g.from_ < s.length) :
    book_strike.strike_moves lots moves ⦃ x => match x with
      | some left => ∃ after, Strike.moves s gs = some after ∧ ∀ (k : Nat) (l : Strike.Lot), s[k]? = some l →
          ∃ n l', left.val[k]? = some n ∧ after[k]? = some l' ∧ n.val = l'.n
      | none => Strike.moves s gs = none ⦄ := by
  have len := hl.length_eq
  have mlen := hm.length_eq
  have lot : ∀ {k : Nat} {l : Strike.Lot}, s[k]? = some l → ∃ x, lots.val[k]? = some x ∧ x.val = l.n := by
    intro k l h
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨lots.val[k]'(by omega), List.getElem?_eq_getElem _, (List.forall₂_iff_get.mp hl).2 k hk (by omega)⟩
  have mv : ∀ {j} (hj : j < gs.length), MoveIs gs[j] (moves.val[j]'(by omega)) := fun hj => (List.forall₂_iff_get.mp hm).2 _ hj (by omega)
  have here : ∀ g ∈ gs, (s[g.from_]?).isSome := fun g hg => by rw [List.getElem?_eq_getElem (there g hg)]; rfl
  refine WP.spec_mono (strike_moves_eq lots moves) fun x hx => ?_
  cases x with
  | none =>
    obtain ⟨t, ht, no⟩ := hx
    cases go : Strike.moves s gs with
    | none => rfl
    | some after =>
      refine absurd ?_ no
      have hgt : t < gs.length := by omega
      obtain ⟨h1, h2⟩ := mv hgt
      have hk := there _ (List.getElem_mem hgt)
      have here_ : s[gs[t].from_]? = some (s[gs[t].from_]'hk) := List.getElem?_eq_getElem hk
      have enough := (Strike.can here).mp ⟨after, go⟩ _ _ here_
      obtain ⟨y, hy, hyn⟩ := lot here_
      refine ⟨y, by rw [h1]; exact hy, ?_⟩
      rw [h1, taken_same _ (List.forall₂_take t hm), h2, hyn]
      exact Nat.le_trans (taken_upto _ gs t hgt rfl) enough
  | some left =>
    obtain ⟨hll, _, sums⟩ := hx
    have all_ : ∀ k l, s[k]? = some l → Strike.taken k gs ≤ l.n := by
      intro k l h
      have hk := (List.getElem?_eq_some_iff.mp h).1
      have a := sums k (by omega) (by omega)
      obtain ⟨y, hy, hyn⟩ := lot h
      rw [List.getElem?_eq_getElem (by omega : k < lots.val.length)] at hy
      rw [← Option.some.inj hy] at hyn
      rw [taken_same k hm] at a
      omega
    obtain ⟨after, go⟩ := (Strike.can here).mpr all_
    refine ⟨after, go, fun k l h => ?_⟩
    have hk := (List.getElem?_eq_some_iff.mp h).1
    obtain ⟨l', hl', hsum⟩ := moves_left go k l h
    have a := sums k (by omega) (by omega)
    obtain ⟨y, hy, hyn⟩ := lot h
    rw [List.getElem?_eq_getElem (by omega : k < lots.val.length)] at hy
    rw [← Option.some.inj hy] at hyn
    rw [taken_same k hm] at a
    exact ⟨left.val[k]'(by omega), l', List.getElem?_eq_getElem _, hl', by omega⟩

/-- An obligation summarizes `wants` and `Strike.paid` for a `(place, asset)` pair, with `ok = false` when the true sum exceeds `U128.max`. -/
def ObligationIs (s : Strike.State) (wants : Strike.Place → Strike.Asset → Nat) (gs : List Strike.Give)
    (pair : Strike.Place × Strike.Asset) (o : book_strike.Obligation) : Prop :=
  (o.due_ok = true → o.due.val = wants pair.1 pair.2) ∧
  (o.due_ok = false → U128.max < wants pair.1 pair.2) ∧
  (o.paid_ok = true → o.paid.val = Strike.paid s pair.1 pair.2 gs) ∧
  (o.paid_ok = false → U128.max < Strike.paid s pair.1 pair.2 gs)

/-- **Every obligation accepted by `book_strike.all_covered` satisfies `Strike.Ok.paid`** (`wants p a ≤ Strike.paid s p a gs`). -/
theorem all_covered_is (s : Strike.State) (wants : Strike.Place → Strike.Asset → Nat) (gs : List Strike.Give)
    (pairs : List (Strike.Place × Strike.Asset)) (items : Slice book_strike.Obligation)
    (ho : List.Forall₂ (ObligationIs s wants gs) pairs items.val) :
    book_strike.all_covered items ⦃ b =>
      (b = true → ∀ p ∈ pairs, wants p.1 p.2 ≤ Strike.paid s p.1 p.2 gs) ∧
      ((∀ (k : Nat) (hk : k < items.val.length), items.val[k].due_ok = true) →
        (∀ p ∈ pairs, wants p.1 p.2 ≤ Strike.paid s p.1 p.2 gs) → b = true) ⦄ := by
  have len := ho.length_eq
  refine WP.spec_mono (all_covered_eq items) fun b hb => ⟨?_, ?_⟩
  · intro htrue p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    have hki : k < items.val.length := by omega
    have hcov := hb.mp htrue k hki
    obtain ⟨hd1, _, hp1, hp2⟩ := (List.forall₂_iff_get.mp ho).2 k hk hki
    simp only [List.get_eq_getElem] at hd1 hp1 hp2
    rw [← hd1 hcov.1]
    rcases hcov.2 with h0 | hnp | hle
    · omega
    · have hgt := hp2 hnp
      have hdle : items.val[k].due.val ≤ U128.max := by scalar_tac
      omega
    · cases hpok : items.val[k].paid_ok with
      | true => rw [hp1 hpok] at hle; exact hle
      | false =>
        have hgt := hp2 hpok
        have hdle : items.val[k].due.val ≤ U128.max := by scalar_tac
        omega
  · intro hall_ok hpaid
    refine hb.mpr fun k hk => ?_
    have hkp : k < pairs.length := by omega
    obtain ⟨hd1, _, hp1, _⟩ := (List.forall₂_iff_get.mp ho).2 k hkp hk
    simp only [List.get_eq_getElem] at hd1 hp1
    have hdok := hall_ok k hk
    refine ⟨hdok, ?_⟩
    cases hpok : items.val[k].paid_ok with
    | false => exact Or.inr (Or.inl rfl)
    | true =>
      have hle := hpaid pairs[k] (List.getElem_mem hkp)
      rw [← hd1 hdok, ← hp1 hpok] at hle
      exact Or.inr (Or.inr hle)

/-- **Account settlement matches exact balance conservation** (`balance + paidIn = next + takenOut`, within `U128.max`). -/
theorem settle_balance_is (balance takenOut paidIn : U128) :
    book_strike.settle_balance balance takenOut paidIn ⦃ r =>
      match r with
      | some next => takenOut.val ≤ balance.val ∧ balance.val + paidIn.val = next.val + takenOut.val
      | none => balance.val < takenOut.val ∨ U128.max < balance.val - takenOut.val + paidIn.val ⦄ := by
  refine WP.spec_mono (settle_balance_eq balance takenOut paidIn) fun r hr => ?_
  cases r with
  | some next => exact ⟨hr.1, by omega⟩
  | none => omega

#print axioms counts_is
#print axioms strike_is
#print axioms all_covered_is
#print axioms settle_balance_is
end AsTheKernel
