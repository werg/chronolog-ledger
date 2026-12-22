import ChronologLedger.WeightedQuorum

/-!
What a committee must put into its next batch (docs/specs/10-MEMBER-CONSENSUS.md), for any number
of members and any weights. A certificate carries a list from each member that signed it. An entry is
**demanded** when members of more than a third of the whole weight name it (`T < 3 * named`).

- `demanded_is_held`: an honest member named it, so it exists and can be fetched from that member.
- `held_is_demanded`: what every honest signer of the certificate names is demanded, whichever
  members signed and whatever the dishonest ones wrote.
- `demanded_fit`: with at most `k` entries, bytes or steps of work on a list, at most `3 * k` are
  demanded, so a batch with room for that has room for all of them.

`formal/tla/ForcedInclusion.tla` has the same rule over time, in a small committee.
-/

namespace ChronologLedger

/-- **What is demanded exists.** The faulty members weigh less than a third. -/
theorem demanded_is_held {α : Type} (roster : List α) (w : α → Nat) (names faulty : α → Bool)
    (bounded : 3 * weightOf roster w faulty < (roster.map w).sum)
    (demanded : (roster.map w).sum < 3 * weightOf roster w names) :
    ∃ x ∈ roster, names x = true ∧ faulty x = false ∧ 0 < w x := by
  have split := weightOf_split roster w names faulty
  have sub := weightOf_mono roster w (fun x => names x && faulty x) faulty
    (fun x _ h => (Bool.and_eq_true _ _).mp h |>.2)
  obtain ⟨x, mem, sx, wx⟩ := weightOf_pos roster w (fun x => names x && !faulty x) (by omega)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at sx
  exact ⟨x, mem, sx.1, sx.2, wx⟩

/-- **What the honest hold is demanded**, by any certificate of more than two thirds. -/
theorem held_is_demanded {α : Type} (roster : List α) (w : α → Nat) (signed names faulty : α → Bool)
    (bounded : 3 * weightOf roster w faulty < (roster.map w).sum)
    (certified : 2 * (roster.map w).sum < 3 * weightOf roster w signed)
    (honest : ∀ x ∈ roster, signed x = true → faulty x = false → names x = true) :
    (roster.map w).sum < 3 * weightOf roster w (fun x => signed x && names x) := by
  have split := weightOf_split roster w signed faulty
  have liars := weightOf_mono roster w (fun x => signed x && faulty x) faulty
    (fun x _ h => (Bool.and_eq_true _ _).mp h |>.2)
  have rest := weightOf_mono roster w (fun x => signed x && !faulty x) (fun x => signed x && names x)
    (fun x mem h => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      exact ⟨h.1, honest x mem h.1 h.2⟩)
  omega

/-- The size of the entries that `names` picks. -/
def listed {β : Type} (size : β → Nat) (entries : List β) (names : β → Bool) : Nat :=
  ((entries.filter names).map size).sum

/-- Size times the weight behind an entry, summed over the entries, is each member's weight times the size of its list. -/
theorem named_weight_le {α β : Type} (roster : List α) (w : α → Nat) (entries : List β) (size : β → Nat)
    (names : α → β → Bool) (k : Nat) (short : ∀ x ∈ roster, listed size entries (names x) ≤ k) :
    (entries.map (fun e => size e * weightOf roster w (fun x => names x e))).sum ≤ k * (roster.map w).sum := by
  induction roster with
  | nil =>
    have zero : ∀ l : List β, (l.map (fun e => size e * weightOf ([] : List α) w (fun x => names x e))).sum = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons e es ih => simp only [List.map_cons, List.sum_cons, ih]; simp [weightOf]
    simp [zero]
  | cons x xs ih =>
    have step : ∀ l : List β, (l.map (fun e => size e * weightOf (x :: xs) w (fun y => names y e))).sum =
        listed size l (names x) * w x + (l.map (fun e => size e * weightOf xs w (fun y => names y e))).sum := by
      intro l; induction l with
      | nil => simp [listed]
      | cons e es ihl =>
        simp only [List.map_cons, List.sum_cons, ihl]
        cases h : names x e <;> simp [weightOf, listed, h, Nat.add_mul, Nat.mul_add] <;> omega
    have rest := ih (fun y hy => short y (List.mem_cons_of_mem x hy))
    have own := Nat.mul_le_mul_right (w x) (short x List.mem_cons_self)
    rw [step, List.map_cons, List.sum_cons, Nat.mul_add]
    omega

/-- **All that is demanded fits.** Whatever `size` counts (entries, bytes, steps of work): lists that
    hold at most `k` of it demand at most `3 * k`. -/
theorem demanded_fit {α β : Type} (roster : List α) (w : α → Nat) (entries : List β) (size : β → Nat)
    (names : α → β → Bool) (k : Nat) (short : ∀ x ∈ roster, listed size entries (names x) ≤ k)
    (demanded : ∀ e ∈ entries, (roster.map w).sum < 3 * weightOf roster w (fun x => names x e)) :
    (entries.map size).sum ≤ 3 * k := by
  have upper := named_weight_le roster w entries size names k short
  have lower : ∀ l : List β, (∀ e ∈ l, (roster.map w).sum < 3 * weightOf roster w (fun x => names x e)) →
      (l.map size).sum * (roster.map w).sum ≤ 3 * (l.map (fun e => size e * weightOf roster w (fun x => names x e))).sum := by
    intro l; induction l with
    | nil => intro _; simp
    | cons e es ih =>
      intro all
      have here := Nat.mul_le_mul_left (size e) (Nat.le_of_lt (all e List.mem_cons_self))
      have rest := ih (fun d hd => all d (List.mem_cons_of_mem e hd))
      rw [Nat.mul_left_comm] at here
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      omega
  match entries, demanded, upper, lower with
  | [], _, _, _ => simp
  | e :: es, demanded, upper, lower =>
    have first := demanded e List.mem_cons_self
    have some := weightOf_le_total roster w (fun x => names x e)
    have both := lower (e :: es) demanded
    have chain : ((e :: es).map size).sum * (roster.map w).sum ≤ 3 * k * (roster.map w).sum := by
      rw [Nat.mul_assoc]; omega
    exact Nat.le_of_mul_le_mul_right chain (by omega)

end ChronologLedger
