import Aeneas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Passage
/-!
Laws of `crates/contracts/passage`, about the Lean that Charon and Aeneas make of its Rust, so about what runs.

The last part speaks of two ledgers. Of the one far away it takes for granted only that it keeps its own rules in the states that its committee signs
(`Honest`), which its own replicas see to. Then a vault that is closed has exactly what it owes to all, whatever was paid before and from which states.
-/
open Aeneas Std Result WP passage
namespace PassageProof

theorem go {α β : Type} (x : α) (f : α → Result β) : (do let y ← ok x; f y) = f x := by simp
def isClosed (c : Clock) (wait now : Nat) : Prop := ∃ s, c.closing = some s ∧ s.val ≤ now ∧ wait ≤ now - s.val

theorem closed_says (c : Clock) (wait now : U64) : passage.is_closed c wait now ⦃ b => b = true ↔ isClosed c wait.val now.val ⦄ := by
  obtain ⟨latest, closing⟩ := c
  unfold passage.is_closed isClosed
  cases closing with
  | none => simp
  | some s =>
    simp only [Option.some.injEq, exists_eq_left']
    split
    · rename_i hs
      have h1 : s.val ≤ now.val := by scalar_tac
      step as ⟨d, hd⟩
      constructor
      · intro hw; have := of_decide_eq_true hw; exact ⟨h1, by scalar_tac⟩
      · intro hw; exact decide_eq_true (by have := hw.2; scalar_tac)
    · rename_i hs
      simp only [spec_ok, Bool.false_eq_true, false_iff, not_and]
      intro hw; exact absurd hw (by scalar_tac)

/-- What it goes by once it was shown a state through `t`. -/
structure Shown (c : Clock) (wait now t : Nat) (d : Clock) : Prop where
  inTime : ¬ isClosed c wait now
  past : t ≤ now
  /-- The latest it was ever shown. -/
  latest : ∃ l, d.latest = some l ∧ t ≤ l.val ∧ (∀ k, c.latest = some k → k.val ≤ l.val) ∧ (l.val = t ∨ c.latest = some l)
  /-- Open again, unless the state is from before closing began. -/
  closing : ∀ s, d.closing = some s ↔ c.closing = some s ∧ t < s.val
theorem show_says (c : Clock) (wait now t : U64) : passage.show c wait now t ⦃ r => ∀ d, r = some d → Shown c wait.val now.val t.val d ⦄ := by
  unfold passage.show
  split
  · simp
  rename_i ht
  have ht : t.val ≤ now.val := by scalar_tac
  apply WP.spec_bind (closed_says c wait now)
  intro b hb
  split
  · simp
  rename_i hf
  have inTime : ¬ isClosed c wait.val now.val := fun h => hf (hb.2 h)
  obtain ⟨latest, closing⟩ := c
  have first : ∀ (l : U64), t.val ≤ l.val → (∀ k, latest = some k → k.val ≤ l.val) → (l.val = t.val ∨ latest = some l) →
      (match closing with
        | none => ok (some { latest := some l, closing := none })
        | some since => if t < since then ok (some { latest := some l, closing := closing }) else ok (some { latest := some l, closing := none }))
      ⦃ r => ∀ d, r = some d → Shown ⟨latest, closing⟩ wait.val now.val t.val d ⦄ := by
    intro l h1 h2 h3
    cases closing with
    | none => simp only [spec_ok, Option.some.injEq]; rintro d rfl; exact ⟨inTime, ht, ⟨l, rfl, h1, h2, h3⟩, by simp⟩
    | some since =>
      simp only []
      split <;> rename_i hs <;> simp only [spec_ok, Option.some.injEq] <;> rintro d rfl
      · have hs : t.val < since.val := by scalar_tac
        exact ⟨inTime, ht, ⟨l, rfl, h1, h2, h3⟩, fun s => ⟨fun h => ⟨h, by cases h; exact hs⟩, fun h => h.1⟩⟩
      · have hs : ¬ t.val < since.val := by scalar_tac
        exact ⟨inTime, ht, ⟨l, rfl, h1, h2, h3⟩, fun s => ⟨(fun h => by cases h), fun h => by obtain ⟨h, k⟩ := h; cases h; exact absurd k hs⟩⟩
  cases latest with
  | none => rw [go]; exact first t (Nat.le_refl _) (fun _ h => by cases h) (.inl rfl)
  | some l =>
    simp only []
    split <;> rename_i hl <;> rw [go]
    · have hl : t.val < l.val := by scalar_tac
      exact first l (Nat.le_of_lt hl) (fun k h => by cases h; exact Nat.le_refl _) (.inr rfl)
    · have hl : l.val ≤ t.val := by scalar_tac
      exact first t (Nat.le_refl _) (fun k h => by cases h; exact hl) (.inl rfl)
theorem shown_of {c d : Clock} {wait now t : U64} (e : passage.show c wait now t = ok (some d)) : Shown c wait.val now.val t.val d := by
  have := show_says c wait now t; rw [e] at this; exact (spec_ok _).1 this d rfl

/-- Closed is for good: later it still is, and then no state counts any more. -/
theorem stays_closed {c : Clock} {wait now later : Nat} (h : isClosed c wait now) (l : now ≤ later) : isClosed c wait later := by
  obtain ⟨s, hs, h1, h2⟩ := h; exact ⟨s, hs, by omega, by omega⟩
theorem last_word {c d : Clock} {wait now later t : U64} (h : isClosed c wait.val now.val) (l : now.val ≤ later.val) : passage.show c wait later t ≠ ok (some d) := by
  exact fun e => (shown_of e).inTime (stays_closed h l)
/-- A vault closes only when nobody showed that the other ledger was alive once closing had begun. -/
theorem alive_opens {c d : Clock} {wait now t : U64} (h : passage.show c wait now t = ok (some d)) (a : ∀ s, c.closing = some s → s.val ≤ t.val) : d.closing = none := by
  have := (shown_of h).closing
  cases e : d.closing with
  | none => rfl
  | some s => have k := (this s).1 e; exact absurd k.2 (Nat.not_lt.2 (a s k.1))

/-- After a handover nothing counts that was signed as the old committee's word but the one state it named: `signed` is about the one believed now. -/
theorem counts_says (base : Option U64) (t : U64) (same signed : Bool) :
    passage.counts base t same signed ⦃ b => b = true ↔ (base = none ∧ signed = true) ∨ ∃ b, base = some b ∧ (same = true ∨ signed = true ∧ b.val < t.val) ⦄ := by
  unfold passage.counts
  cases base with
  | none => simp
  | some b =>
    cases same <;> cases signed <;> simp
theorem fits_says (limit has n : U128) : passage.fits limit has n ⦃ b => b = true ↔ 0 < n.val ∧ has.val + n.val ≤ limit.val ⦄ := by
  unfold passage.fits
  split <;> rename_i h1
  · have h1 : 0 < n.val := by scalar_tac
    split <;> rename_i h2
    · have h2 : has.val ≤ limit.val := by scalar_tac
      step as ⟨d, hd⟩
      constructor
      · intro h; have := of_decide_eq_true h; exact ⟨h1, by scalar_tac⟩
      · intro h; exact decide_eq_true (by have := h.2; scalar_tac)
    · simp only [spec_ok, Bool.false_eq_true, false_iff, not_and]; intro _; scalar_tac
  · simp only [spec_ok, Bool.false_eq_true, false_iff, not_and]; intro h; exact absurd h (by scalar_tac)

/-! ## Two ledgers -/
variable {ι : Type} [DecidableEq ι] (n m : ι → Nat)

/-- The other ledger by the times of its states: which deposits it let in, who left with how much (`m`), and how much of the claim is about. -/
structure Away (ι : Type) where
  entered : Nat → Finset ι
  left : Nat → Finset ι
  about : Nat → Nat
/-- It keeps its rules: nobody makes claims, and what happened stays so. -/
structure Honest (A : Away ι) : Prop where
  onlySo : ∀ t, A.about t + ∑ i ∈ A.left t, m i = ∑ i ∈ A.entered t, n i
  stays : ∀ {t u}, t ≤ u → A.left t ⊆ A.left u

/-- The vault: what was deposited, which exits it paid, and how much lies in it. -/
structure Vault (ι : Type) where
  deposits : Finset ι
  paid : Finset ι
  clock : Clock
  holds : Nat
/-- All that can happen to it before it is closed. That an exit is paid once, and only as far as something is there, the ledger sees to. -/
inductive Step (A : Away ι) (wait : U64) : Vault ι → Vault ι → Prop
  | deposit {v i} : i ∉ v.deposits → Step A wait v { v with deposits := insert i v.deposits, holds := v.holds + n i }
  | pay {v i now t d} : passage.show v.clock wait now t = ok (some d) → i ∈ A.left t.val → i ∉ v.paid → m i ≤ v.holds →
      Step A wait v { v with paid := insert i v.paid, clock := d, holds := v.holds - m i }
  | shown {v now t d} : passage.show v.clock wait now t = ok (some d) → Step A wait v { v with clock := d }
  | close {v now} : v.clock.closing = none → Step A wait v { v with clock := { v.clock with closing := some now } }
inductive Reached (A : Away ι) (wait : U64) : Vault ι → Prop
  | start : Reached A wait ⟨∅, ∅, ⟨none, none⟩, 0⟩
  | step {v w} : Reached A wait v → Step n m A wait v w → Reached A wait w

theorem as_much {A : Away ι} {wait : U64} {v : Vault ι} (r : Reached n m A wait v) : v.holds + ∑ i ∈ v.paid, m i = ∑ i ∈ v.deposits, n i := by
  induction r with
  | start => simp
  | step _ s ih => cases s with
    | deposit h => simp only [Finset.sum_insert h]; omega
    | pay _ _ h k => simp only [Finset.sum_insert h]; omega
    | shown _ => exact ih
    | close _ => exact ih
/-- Whatever it paid stands in the latest state it was shown, from whichever it was paid. -/
theorem paid_is_there {A : Away ι} (a : Honest n m A) {wait : U64} {v : Vault ι} (r : Reached n m A wait v) :
    ∀ i ∈ v.paid, ∃ l, v.clock.latest = some l ∧ i ∈ A.left l.val := by
  have on : ∀ {c d : Clock} {now t : U64}, passage.show c wait now t = ok (some d) → ∀ {i}, (∃ l, c.latest = some l ∧ i ∈ A.left l.val) → ∃ l, d.latest = some l ∧ i ∈ A.left l.val := by
    intro c d now t e i ⟨k, hk, hi⟩
    obtain ⟨l, h1, _, h3, _⟩ := (shown_of e).latest
    exact ⟨l, h1, a.stays (h3 k hk) hi⟩
  induction r with
  | start => simp
  | step _ s ih => cases s with
    | deposit _ => exact ih
    | pay e hi _ _ =>
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · obtain ⟨l, h1, h2, _⟩ := (shown_of e).latest
        exact ⟨l, h1, a.stays h2 hi⟩
      · exact on e (ih j hj)
    | shown e => exact fun j hj => on e (ih j hj)
    | close _ => exact ih
/-- What lies in the vault is what it owes by the latest state it was shown: the deposits that didn't arrive in it, all claims about there, and what somebody
left with there and wasn't paid. So once it is closed there is enough for everybody, and nothing is left over. -/
theorem enough_for_all {A : Away ι} (a : Honest n m A) {wait : U64} {v : Vault ι} (r : Reached n m A wait v) {l : U64} (last : v.clock.latest = some l)
    (known : A.entered l.val ⊆ v.deposits) :
    v.holds = ∑ i ∈ v.deposits \ A.entered l.val, n i + A.about l.val + ∑ i ∈ A.left l.val \ v.paid, m i := by
  have there : v.paid ⊆ A.left l.val := by
    intro i hi; obtain ⟨k, hk, h⟩ := paid_is_there n m a r i hi; rw [last] at hk; cases hk; exact h
  have h1 := as_much n m r
  have h2 := Finset.sum_sdiff (f := n) known
  have h3 := Finset.sum_sdiff (f := m) there
  have h4 := a.onlySo l.val
  omega
/-- The same when it was never shown any: then nothing was paid, and all deposits lie there. -/
theorem all_goes_back {A : Away ι} (a : Honest n m A) {wait : U64} {v : Vault ι} (r : Reached n m A wait v) (never : v.clock.latest = none) :
    v.paid = ∅ ∧ v.holds = ∑ i ∈ v.deposits, n i := by
  have none_ : v.paid = ∅ := by
    apply Finset.eq_empty_of_forall_notMem; intro i hi; obtain ⟨k, hk, _⟩ := paid_is_there n m a r i hi; rw [never] at hk; cases hk
  have := as_much n m r; rw [none_] at this; exact ⟨none_, by simpa using this⟩

#print axioms closed_says
#print axioms show_says
#print axioms stays_closed
#print axioms last_word
#print axioms alive_opens
#print axioms counts_says
#print axioms fits_says
#print axioms as_much
#print axioms paid_is_there
#print axioms enough_for_all
#print axioms all_goes_back
end PassageProof
