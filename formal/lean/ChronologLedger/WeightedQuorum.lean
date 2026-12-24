/-!
Weighted quorum intersection.

A roster lists members with natural weights; `W` is their total weight. Two signer sets
that each reach weight `q`, with `2q > W + f`, share weight greater than `f`, so if the
faulty members weigh at most `f` the two sets share an honest member of positive weight.
The same counting shows that a weighted anchor policy which accepts at listed weight
`≥ q` and refuses once vetoing weight exceeds `W − q` can only do both if some member of
positive weight both signed and vetoed.

Distinctness of the roster entries is not needed: weights are summed per roster entry, on
both sides of every inequality.
-/

namespace ChronologLedger

/-- Total weight of the roster entries selected by `S`. -/
def weightOf {α : Type} (roster : List α) (w : α → Nat) (S : α → Bool) : Nat :=
  ((roster.filter S).map w).sum

theorem weightOf_union_inter {α : Type} (roster : List α) (w : α → Nat) (A B : α → Bool) :
    weightOf roster w A + weightOf roster w B =
      weightOf roster w (fun x => A x && B x) + weightOf roster w (fun x => A x || B x) := by
  induction roster with
  | nil => rfl
  | cons x xs ih =>
    simp only [weightOf] at ih ⊢
    cases hA : A x <;> cases hB : B x <;> simp [hA, hB] <;> omega

theorem weightOf_le_total {α : Type} (roster : List α) (w : α → Nat) (S : α → Bool) :
    weightOf roster w S ≤ (roster.map w).sum := by
  induction roster with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [weightOf] at ih ⊢
    cases hS : S x <;> simp [hS] <;> omega

theorem weightOf_split {α : Type} (roster : List α) (w : α → Nat) (S F : α → Bool) :
    weightOf roster w S =
      weightOf roster w (fun x => S x && F x) + weightOf roster w (fun x => S x && !F x) := by
  induction roster with
  | nil => rfl
  | cons x xs ih =>
    simp only [weightOf] at ih ⊢
    cases hS : S x <;> cases hF : F x <;> simp [hS, hF] <;> omega

theorem weightOf_mono {α : Type} (roster : List α) (w : α → Nat) (S T : α → Bool)
    (sub : ∀ x ∈ roster, S x = true → T x = true) : weightOf roster w S ≤ weightOf roster w T := by
  induction roster with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have rest := ih (fun y hy => sub y (List.mem_cons_of_mem x hy))
    simp only [weightOf] at rest ⊢
    cases hS : S x
    · cases hT : T x <;> simp [hS, hT] <;> omega
    · have hT := sub x List.mem_cons_self hS
      simp [hS, hT]
      omega

/-- Positive selected weight is carried by a selected roster entry of positive weight. -/
theorem weightOf_pos {α : Type} (roster : List α) (w : α → Nat) (S : α → Bool)
    (pos : 0 < weightOf roster w S) : ∃ x ∈ roster, S x = true ∧ 0 < w x := by
  induction roster with
  | nil => simp [weightOf] at pos
  | cons y ys ih =>
    simp only [weightOf] at ih pos
    cases hS : S y <;> simp [hS] at pos
    · obtain ⟨x, mem, sx, wx⟩ := ih pos
      exact ⟨x, List.mem_cons_of_mem y mem, sx, wx⟩
    · by_cases hw : 0 < w y
      · exact ⟨y, List.mem_cons_self, hS, hw⟩
      · obtain ⟨x, mem, sx, wx⟩ := ih (by omega)
        exact ⟨x, List.mem_cons_of_mem y mem, sx, wx⟩

/-- **Weighted quorum intersection.** Two signer sets of weight at least `q`, where
    `2q > W + f`, share weight greater than `f`. -/
theorem weighted_quorum_intersection {α : Type} (roster : List α) (w : α → Nat) (A B : α → Bool)
    (q f : Nat) (hA : q ≤ weightOf roster w A) (hB : q ≤ weightOf roster w B)
    (threshold : (roster.map w).sum + f < 2 * q) :
    f < weightOf roster w (fun x => A x && B x) := by
  have := weightOf_union_inter roster w A B
  have := weightOf_le_total roster w (fun x => A x || B x)
  omega

/-- If the faulty entries weigh at most `f`, two such signer sets share an honest member of
    positive weight. -/
theorem weighted_quorum_honest {α : Type} (roster : List α) (w : α → Nat) (A B faulty : α → Bool)
    (q f : Nat) (hA : q ≤ weightOf roster w A) (hB : q ≤ weightOf roster w B)
    (threshold : (roster.map w).sum + f < 2 * q) (bounded : weightOf roster w faulty ≤ f) :
    ∃ x ∈ roster, A x = true ∧ B x = true ∧ faulty x = false ∧ 0 < w x := by
  have inter := weighted_quorum_intersection roster w A B q f hA hB threshold
  have split := weightOf_split roster w (fun x => A x && B x) faulty
  have sub := weightOf_mono roster w (fun x => (A x && B x) && faulty x) faulty
    (fun x _ h => (Bool.and_eq_true _ _).mp h |>.2)
  obtain ⟨x, mem, sx, wx⟩ := weightOf_pos roster w (fun x => (A x && B x) && !faulty x) (by omega)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at sx
  exact ⟨x, mem, sx.1.1, sx.1.2, sx.2, wx⟩

/-- **Anchor policy consistency.** Accepting at listed weight `≥ q` and refusing at vetoing
    weight `> W − q` are only both possible when a member of positive weight is in both sets,
    that is, signed and vetoed. -/
theorem weighted_accept_refuse_overlap {α : Type} (roster : List α) (w : α → Nat)
    (signers vetoers : α → Bool) (q : Nat) (accept : q ≤ weightOf roster w signers)
    (refuse : (roster.map w).sum - q < weightOf roster w vetoers) :
    ∃ x ∈ roster, signers x = true ∧ vetoers x = true ∧ 0 < w x := by
  have := weightOf_union_inter roster w signers vetoers
  have := weightOf_le_total roster w (fun x => signers x || vetoers x)
  have := weightOf_le_total roster w signers
  obtain ⟨x, mem, sx, wx⟩ := weightOf_pos roster w (fun x => signers x && vetoers x) (by omega)
  simp only [Bool.and_eq_true] at sx
  exact ⟨x, mem, sx.1, sx.2, wx⟩

end ChronologLedger
