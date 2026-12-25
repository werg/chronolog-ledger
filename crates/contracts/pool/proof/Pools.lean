/-! # One form behind all pools

A pool has so much of each asset, and so many shares are out. A **step** is anything at all: join, leave, trade, lend, pay back, a gift.
Somebody's rule proposes it, and nothing is known of that rule. The pool lets it through only if **one share isn't worth less afterwards**.
A kind of pool is nothing but the meaning of "worth less". -/
namespace Pools
abbrev Holds := Nat → Nat
def times (k : Nat) (h : Holds) : Holds := fun i => k * h i
/-- What "not worth less" may mean: more of everything is never less, and it doesn't depend on the size. -/
structure Kind where
  le : Holds → Holds → Prop
  up : ∀ {h h'}, (∀ i, h i ≤ h' i) → le h h'
  trans : ∀ {a b c}, le a b → le b c → le a c
  size : ∀ {k h h'}, 0 < k → (le (times k h) (times k h') ↔ le h h')
structure Pool where
  has : Holds
  shares : Nat
/-- **The one line.** Each share's part before, against each share's part after, without fractions. If nobody has a share, nobody can lose. -/
def Fair (K : Kind) (a b : Pool) : Prop := a.shares = 0 ∨ K.le (times b.shares a.has) (times a.shares b.has)

theorem times_times (j k h) : times j (times k h) = times (j * k) h := by funext i; simp [times, Nat.mul_assoc]
theorem fair_refl (K : Kind) (a) : Fair K a a := Or.inr (K.up fun _ => Nat.le_refl _)
/-- Fair steps add up, as long as somebody has a share in between. -/
theorem fair_trans {K : Kind} {a b c : Pool} (hb : 0 < b.shares) (x : Fair K a b) (y : Fair K b c) : Fair K a c := by
  rcases Nat.eq_zero_or_pos a.shares with z | ha
  · exact Or.inl z
  rcases Nat.eq_zero_or_pos c.shares with z | hc
  · right; apply K.up; intro i; simp [times, z]
  have x := x.resolve_left (by omega); have y := y.resolve_left (by omega)
  right
  have x := (K.size hc).mpr x
  have y := (K.size ha).mpr y
  rw [times_times, times_times] at x y
  rw [Nat.mul_comm a.shares c.shares] at y
  have := K.trans x y
  rw [Nat.mul_comm c.shares b.shares, ← times_times, Nat.mul_comm a.shares b.shares, ← times_times] at this
  exact (K.size hb).mp this

/-! ## What everybody can count on, whatever rule was submitted -/
/-- Any course of steps while `m` shares stay where they are. -/
inductive Course (K : Kind) (m : Nat) : Pool → Pool → Prop
  | none (a) : Course K m a a
  | step {a b c} : Course K m a b → m ≤ c.shares → Fair K b c → Course K m a c
/-- **Whoever keeps their share: it's never worth less, whatever others do and whatever the rule answers.** -/
theorem my_share_keeps {K : Kind} {m : Nat} (hm : 0 < m) {a b : Pool} (ha : m ≤ a.shares) (c : Course K m a b) : m ≤ b.shares ∧ Fair K a b := by
  induction c with
  | none => exact ⟨ha, fair_refl K a⟩
  | step _ h f ih => obtain ⟨i1, i2⟩ := ih; exact ⟨h, fair_trans (by omega) i2 f⟩
def part (a : Pool) (m i : Nat) : Nat := m * a.has i / a.shares
def leave (a : Pool) (m : Nat) : Pool := ⟨fun i => a.has i - part a m i, a.shares - m⟩
theorem part_le (a : Pool) {m : Nat} (h : m ≤ a.shares) (i) : part a m i ≤ a.has i := by
  rcases Nat.eq_zero_or_pos a.shares with z | p
  · simp [part, z]
  · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ h)
/-- **Taking out one's part of everything passes in every kind and every state.** So no rule is asked for it. -/
theorem can_leave (K : Kind) (a : Pool) (m : Nat) : Fair K a (leave a m) := by
  right; apply K.up; intro i
  have e : a.shares * part a m i ≤ m * a.has i := Nat.mul_div_le _ _
  simp only [times, leave, Nat.mul_sub, Nat.sub_mul]
  omega
/-- Joining with at least one's part of everything passes too. -/
theorem can_join (K : Kind) (a : Pool) (m : Nat) (d : Holds) (h : ∀ i, m * a.has i ≤ a.shares * d i) : Fair K a ⟨fun i => a.has i + d i, a.shares + m⟩ := by
  right; apply K.up; intro i
  have := h i
  simp only [times, Nat.add_mul, Nat.mul_add]; omega

/-! ## What counts in a market -/
/-- **A market maker** in assets 0 and 1: their product. -/
def product : Kind where
  le h h' := h 0 * h 1 ≤ h' 0 * h' 1
  up u := Nat.mul_le_mul (u 0) (u 1)
  trans := Nat.le_trans
  size {k h h'} hk := by
    have e : ∀ x : Holds, times k x 0 * times k x 1 = (k * k) * (x 0 * x 1) := fun x => by simp only [times]; exact Nat.mul_mul_mul_comm _ _ _ _
    rw [e, e]; exact Nat.mul_le_mul_left_iff (Nat.mul_pos hk hk)

/-! ## No share is paid twice -/
def leaves : Pool → List Nat → Pool × Holds
  | a, [] => (a, fun _ => 0)
  | a, m :: ms => let (b, out) := leaves (leave a m) ms; (b, fun i => part a m i + out i)
/-- **One after the other: the shares that are paid are gone, and all payments together are what the pool has less.** The kernel sees to it that nobody hands in
more shares than they have, since a share is a row like any other. -/
theorem paid_once : ∀ (ms : List Nat) (a : Pool), ms.sum ≤ a.shares →
    (leaves a ms).1.shares + ms.sum = a.shares ∧ ∀ i, (leaves a ms).1.has i + (leaves a ms).2 i = a.has i
  | [], a, _ => by simp [leaves]
  | m :: ms, a, h => by
    simp only [List.sum_cons] at h
    have hm : m ≤ a.shares := by omega
    obtain ⟨h1, h2⟩ := paid_once ms (leave a m) (by simp only [leave]; omega)
    have p := part_le a hm
    refine ⟨?_, fun i => ?_⟩
    · simp only [leaves, List.sum_cons]; simp only [leave] at h1 ⊢; omega
    · have := h2 i; have := p i
      simp only [leaves]; simp only [leave] at *; omega
/-- **The last one takes all that is left,** to the unit, in whatever assets it lies. -/
theorem last_takes_all (a : Pool) (h : 0 < a.shares) (i) : part a a.shares i = a.has i := by
  simp only [part]; exact Nat.mul_div_cancel_left _ h
end Pools
#print axioms Pools.my_share_keeps
#print axioms Pools.can_leave
#print axioms Pools.can_join
#print axioms Pools.paid_once
#print axioms Pools.last_takes_all
#print axioms Pools.product
