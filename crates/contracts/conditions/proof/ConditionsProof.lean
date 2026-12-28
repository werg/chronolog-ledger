import Aeneas
import Conditions
/-!
What everything set aside goes by, proved about the Rust itself: `Conditions` is made from `src/lib.rs`. How much a period allows is `rights`' (`RightsProof`); that the account an offer takes
begins with the rest of the form is the program's to compare, and is tried.
-/
open Aeneas Aeneas.Std Result WP conditions
namespace ConditionsProof

/-- The time that others have is over. -/
def isOver (t : Terms) (now : Nat) : Prop := ∃ u, t.until_ms = some u ∧ u.val ≤ now
/-- How many pieces of `per` are begun by `n`. -/
def pieces (n per : Nat) : Nat := n / per + (if n % per = 0 then 0 else 1)

theorem go {α β : Type} (x : α) (f : α → Result β) : (do let y ← ok x; f y) = f x := by simp
theorem over_says (t : Terms) (now : U64) : ∃ b, conditions.over t now = ok b ∧ (b = true ↔ isOver t now.val) := by
  unfold conditions.over isOver
  cases h : t.until_ms with
  | none => exact ⟨false, rfl, by simp⟩
  | some u =>
    refine ⟨_, rfl, ?_⟩
    simp only [Option.some.injEq, exists_eq_left', decide_eq_true_eq]
    constructor <;> intro k <;> scalar_tac

theorem pieces_cover (n per : Nat) (h : 0 < per) : n ≤ pieces n per * per := by
  have := Nat.div_add_mod n per
  have := Nat.mod_lt n h
  unfold pieces
  split <;> rw [Nat.add_mul, Nat.mul_comm (n / per)] <;> omega

theorem cost_says (p : Price) (n : U128) : conditions.cost p n ⦃ r => ∀ c, r = some c → 0 < p.per.val ∧ c.val = pieces n.val p.per.val * p.least.val ⦄ := by
  unfold conditions.cost
  split
  · simp
  rename_i nz
  have pos : 0 < p.per.val := by
    have : p.per.val ≠ 0 := fun h => nz (by scalar_tac)
    omega
  step as ⟨q, qv⟩
  step as ⟨m, mv⟩
  have big : n.val ≤ U128.max := by scalar_tac
  have last : ∀ e : U128, e.val = (if n.val % p.per.val = 0 then 0 else 1) → q.val + e.val ≤ U128.max →
      (do let k ← q + e; ok (U128.checked_mul k p.least)) ⦃ r => ∀ c, r = some c → 0 < p.per.val ∧ c.val = pieces n.val p.per.val * p.least.val ⦄ := by
    intro e ev room
    step as ⟨k, kv⟩
    intro c h
    have mul := U128.checked_mul_bv_spec k p.least
    rw [h] at mul
    exact ⟨pos, by rw [mul.2.1, kv, qv, ev]; rfl⟩
  split
  · rename_i some_
    rw [go]
    have r : n.val % p.per.val ≠ 0 := by
      intro z
      have : m = 0#u128 := by
        have : m.val = 0 := by rw [mv]; exact z
        scalar_tac
      simp [this] at some_
    have two : 2 ≤ p.per.val := by
      rcases Nat.lt_or_ge p.per.val 2 with h | h
      · exact absurd (by rw [show p.per.val = 1 by omega, Nat.mod_one]) r
      · exact h
    have half : n.val / p.per.val ≤ n.val / 2 := Nat.div_le_div_left two (by omega)
    have any : 0 < n.val := by
      rcases Nat.eq_zero_or_pos n.val with h | h
      · exact absurd (by rw [h, Nat.zero_mod]) r
      · exact h
    exact last 1#u128 (by simp [r]) (by rw [qv]; simp; omega)
  · rename_i none_
    rw [go]
    have r : n.val % p.per.val = 0 := by
      have : m.val = 0 := by simpa using none_
      rw [← mv]; exact this
    exact last 0#u128 (by simp [r]) (by rw [qv]; have := Nat.div_le_self n.val p.per.val; simp; omega)

/-- All that a yes says. -/
def Says (t : Terms) (now : Nat) (who : Who) (n : Nat) (g : Goes) : Prop :=
  match who with
  | .Owner => (t.bound = true → isOver t now) ∧ g.owed = false ∧ g.price.val = 0
  | .Other speaks fits fixed => speaks = true ∧ fits = true ∧ t.from_ms.val ≤ now ∧ ¬ isOver t now ∧ g.owed = fixed ∧
      (∀ p, t.price = some p → 0 < p.per.val ∧ g.price.val = pieces n p.per.val * p.least.val) ∧ (t.price = none → g.price.val = 0)
  | .Back speaks => (speaks = true ∨ isOver t now) ∧ g.owed = true ∧ g.price.val = 0

theorem decide_says (t : Terms) (now : U64) (who : Who) (left n : U128) :
    conditions.decide t now who left n ⦃ r => ∀ g, r = some g → 0 < n.val ∧ n.val ≤ left.val ∧ Says t now.val who n.val g ⦄ := by
  unfold conditions.decide
  split
  · simp
  rename_i nz
  split
  · simp
  rename_i le
  have pos : 0 < n.val := by
    have : n.val ≠ 0 := fun k => nz (by scalar_tac)
    omega
  have le : n.val ≤ left.val := by scalar_tac
  obtain ⟨b, hb, isB⟩ := over_says t now
  cases who with
  | Owner =>
    simp only []
    split
    · rename_i bound
      rw [hb, go]
      split
      · rename_i yes_
        simp only [spec_ok, Option.some.injEq]
        rintro g rfl
        exact ⟨pos, le, fun _ => isB.1 yes_, rfl, rfl⟩
      · simp
    · rename_i free
      simp only [spec_ok, Option.some.injEq]
      rintro g rfl
      exact ⟨pos, le, fun k => absurd k free, rfl, rfl⟩
  | Other speaks fits fixed =>
    simp only []
    split
    swap
    · simp
    rename_i spoke
    split
    swap
    · simp
    rename_i fit
    split
    · simp
    rename_i begun
    have begun : t.from_ms.val ≤ now.val := by scalar_tac
    rw [hb, go]
    split
    · simp
    rename_i still
    have still : ¬ isOver t now.val := fun k => still (isB.2 k)
    cases price : t.price with
    | none =>
      simp only []
      simp only [spec_ok, Option.some.injEq]
      rintro g rfl
      exact ⟨pos, le, spoke, fit, begun, still, rfl, (fun p k => by rw [price] at k; cases k), fun _ => rfl⟩
    | some p =>
      simp only []
      apply WP.spec_bind (cost_says p n)
      intro r cost
      cases r with
      | none => simp
      | some c =>
        simp only []
        simp only [spec_ok, Option.some.injEq]
        rintro g rfl
        exact ⟨pos, le, spoke, fit, begun, still, rfl, (fun q k => by rw [price] at k; cases k; exact cost c rfl), fun k => by rw [price] at k; cases k⟩
  | Back speaks =>
    simp only []
    split
    · rename_i spoke
      simp only [spec_ok, Option.some.injEq]
      rintro g rfl
      exact ⟨pos, le, Or.inl spoke, rfl, rfl⟩
    · rw [hb, go]
      split
      · rename_i yes_
        simp only [spec_ok, Option.some.injEq]
        rintro g rfl
        exact ⟨pos, le, Or.inr (isB.1 yes_), rfl, rfl⟩
      · simp

theorem yes_says {t : Terms} {now : U64} {who : Who} {left n : U128} {g : Goes} (h : conditions.decide t now who left n = ok (some g)) :
    0 < n.val ∧ n.val ≤ left.val ∧ Says t now.val who n.val g := by
  have := decide_says t now who left n
  rw [h] at this
  exact (spec_ok _).1 this g rfl

/-- **Its owner gets their price:** whoever else takes has to see that every piece they begin is paid in full, so at least at the rate. -/
theorem owner_is_paid {t : Terms} {now : U64} {speaks fits fixed : Bool} {left n : U128} {g : Goes} {p : Price} (price : t.price = some p)
    (h : conditions.decide t now (.Other speaks fits fixed) left n = ok (some g)) :
    g.price.val = pieces n.val p.per.val * p.least.val ∧ n.val * p.least.val ≤ g.price.val * p.per.val := by
  obtain ⟨pos, is⟩ := (yes_says h).2.2.2.2.2.2.2.1 p price
  refine ⟨is, ?_⟩
  rw [is, Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (pieces_cover _ _ pos)

/-- **Its owner can leave:** where nothing is bound at any moment, and else from the end on, whatever others did, as long as something is left. -/
theorem owner_can_leave {t : Terms} {now : U64} {left n : U128} (some_ : 0 < n.val) (left_ : n.val ≤ left.val) (free : t.bound = true → isOver t now.val) :
    conditions.decide t now .Owner left n = ok (some { owed := false, price := 0#u128 }) := by
  unfold conditions.decide
  have nz : ¬ n = 0#u128 := fun k => by rw [k] at some_; exact absurd some_ (by decide)
  have le : ¬ n > left := by scalar_tac
  obtain ⟨b, hb, isB⟩ := over_says t now
  simp only [nz, le, ite_false]
  cases bound : t.bound with
  | false => simp
  | true => simp [hb, isB.2 (free bound)]

/-- **What is bound holds:** before the end its owner takes nothing. -/
theorem bound_holds {t : Terms} {now : U64} {left n : U128} {g : Goes} (bound : t.bound = true) (before : ¬ isOver t now.val) :
    conditions.decide t now .Owner left n ≠ ok (some g) :=
  fun h => before ((yes_says h).2.2.1 bound)

/-- **Only as it was said:** anybody else takes only when one who may speaks, only where it may go, and only from the first day until the end. -/
theorem only_as_named {t : Terms} {now : U64} {speaks fits fixed : Bool} {left n : U128} {g : Goes}
    (h : conditions.decide t now (.Other speaks fits fixed) left n = ok (some g)) :
    speaks = true ∧ fits = true ∧ t.from_ms.val ≤ now.val ∧ ¬ isOver t now.val := by
  obtain ⟨_, _, a, b, c, d, _⟩ := yes_says h
  exact ⟨a, b, c, d⟩

/-- **Never more than is left.** -/
theorem never_more {t : Terms} {now : U64} {who : Who} {left n : U128} {g : Goes} (h : conditions.decide t now who left n = ok (some g)) :
    0 < n.val ∧ n.val ≤ left.val :=
  ⟨(yes_says h).1, (yes_says h).2.1⟩

/-- **Taking in pieces never costs less than the whole.** -/
theorem pieces_cost_the_whole (a b per least : Nat) (h : 0 < per) : pieces (a + b) per * least ≤ pieces a per * least + pieces b per * least := by
  rw [← Nat.add_mul]
  refine Nat.mul_le_mul_right _ ?_
  have ha := pieces_cover a per h
  have hb := pieces_cover b per h
  have least_ : ∀ n k, n ≤ k * per → pieces n per ≤ k := by
    intro n k nk
    unfold pieces
    split
    · have := Nat.div_le_div_right (c := per) nk
      rw [Nat.mul_div_cancel _ h] at this
      omega
    · rename_i r
      have : n / per < k := by
        rw [Nat.div_lt_iff_lt_mul h]
        rcases Nat.lt_or_ge n (k * per) with l | l
        · exact l
        · exact absurd (by rw [Nat.le_antisymm nk l, Nat.mul_mod_left]) r
      omega
  refine least_ _ _ ?_
  rw [Nat.add_mul]
  omega

/-- **What goes back is its owner's already,** so it pays for nothing that is asked for them. -/
theorem back_is_owed {t : Terms} {now : U64} {speaks : Bool} {left n : U128} {g : Goes} (h : conditions.decide t now (.Back speaks) left n = ok (some g)) :
    g.owed = true ∧ g.price.val = 0 :=
  (yes_says h).2.2.2

/-- **Before the end only a taker hands it back.** -/
theorem back_needs_a_taker {t : Terms} {now : U64} {speaks : Bool} {left n : U128} {g : Goes} (before : ¬ isOver t now.val)
    (h : conditions.decide t now (.Back speaks) left n = ok (some g)) : speaks = true :=
  (yes_says h).2.2.1.resolve_right before

/-- **Nothing is left lying:** from the end on anybody sends what is left back to its owner. -/
theorem nothing_is_left {t : Terms} {now : U64} {left n : U128} (some_ : 0 < n.val) (left_ : n.val ≤ left.val) (ended : isOver t now.val) :
    conditions.decide t now (.Back false) left n = ok (some { owed := true, price := 0#u128 }) := by
  unfold conditions.decide
  have nz : ¬ n = 0#u128 := fun k => by rw [k] at some_; exact absurd some_ (by decide)
  have le : ¬ n > left := by scalar_tac
  obtain ⟨b, hb, isB⟩ := over_says t now
  simp [nz, le, hb, isB.2 ended]

/-- **What is begun pays for one offer alone,** and for just its price. -/
theorem form_pays_once {reference one other : U128 × U128} {amount p q : U128} (a : conditions.pays_for reference one amount p = ok true)
    (b : conditions.pays_for reference other amount q = ok true) : one = other ∧ p = q := by
  have both : ∀ me price, conditions.pays_for reference me amount price = ok true → reference = me ∧ amount = price := by
    intro me price h
    obtain ⟨i, i1⟩ := reference
    obtain ⟨i2, i3⟩ := me
    change (if i = i2 then if i1 = i3 then ok (Decidable.decide (amount = price)) else ok false else ok false) = ok true at h
    split at h
    · rename_i c1
      split at h
      · rename_i c2
        simp only [ok.injEq, decide_eq_true_eq] at h
        exact ⟨by rw [c1, c2], h⟩
      · simp at h
    · simp at h
  obtain ⟨a1, a2⟩ := both _ _ a
  obtain ⟨b1, b2⟩ := both _ _ b
  exact ⟨a1.symm.trans b1, a2.symm.trans b2⟩

#print axioms form_pays_once
#print axioms yes_says
#print axioms owner_is_paid
#print axioms owner_can_leave
#print axioms bound_holds
#print axioms only_as_named
#print axioms never_more
#print axioms pieces_cost_the_whole
#print axioms back_is_owed
#print axioms back_needs_a_taker
#print axioms nothing_is_left
end ConditionsProof
