import Aeneas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Dispute
/-!
Laws of `crates/contracts/dispute`, about the Lean that Charon and Aeneas make of its Rust, so about what runs.

That an answer can only be given if the step is right, the ledger sees to: it runs the step itself. Here that is `true_`: a question which has no answer.
-/
open Aeneas Std Result WP dispute
namespace DisputeProof

def Passed (since ms now : Nat) : Prop := since ≤ now ∧ ms ≤ now - since
theorem passed_says (since ms now : U64) : dispute.passed since ms now ⦃ b => b = true ↔ Passed since.val ms.val now.val ⦄ := by
  unfold dispute.passed Passed
  split <;> rename_i h
  · have h : since.val ≤ now.val := by scalar_tac
    step as ⟨d, hd⟩
    constructor
    · intro k; have := of_decide_eq_true k; exact ⟨h, by scalar_tac⟩
    · intro k; exact decide_eq_true (by have := k.2; scalar_tac)
  · simp only [spec_ok, Bool.false_eq_true, false_iff, not_and]; intro k; exact absurd k (by scalar_tac)

theorem last (x : U64) (h : ¬ x.val < U64.max) : x = core.num.U64.MAX := by
  apply UScalar.eq_of_val_eq
  have := x.hBounds
  have e : (core.num.U64.MAX).val = 18446744073709551615 := by simp [core.num.U64.MAX, U64.rMax]
  rw [e]
  scalar_tac
/-- What a law says of a call, it says of what came of it. -/
theorem got {α} {x : Result α} {P : α → Prop} (h : x ⦃ P ⦄) : ∃ y, x = ok y ∧ P y := by
  cases x <;> simp_all
theorem ask_says (p : Post) (t : Times) (now : U64) :
    dispute.ask p t now ⦃ r => ∀ q, r = some q → ¬ Passed p.«at».val t.ask.val now.val ∧ q.open.val = p.open.val + 1 ∧ q.«at» = p.«at» ∧ q.shown = p.shown ⦄ := by
  unfold dispute.ask
  apply WP.spec_bind (passed_says p.«at» t.ask now)
  intro b hb
  split
  · simp
  rename_i h
  split
  · simp
  rename_i k
  have : p.open.val < U64.max := by
    by_contra h
    exact k (last _ h)
  step as ⟨o, ho⟩
  intro q e
  cases Option.some.inj e
  exact ⟨fun x => h (hb.2 x), ho, rfl, rfl⟩
theorem answer_says (p : Post) (t : Times) (asked now : U64) (all : Bool) :
    dispute.answer p t asked now all ⦃ r => ∀ q, r = some q → ¬ Passed asked.val t.answer.val now.val ∧ q.open.val + 1 = p.open.val ∧
      (if all then q.«at» = now else q.«at» = p.«at») ⦄ := by
  unfold dispute.answer
  apply WP.spec_bind (passed_says asked t.answer now)
  intro b hb
  split
  · simp
  rename_i h
  split
  · simp
  rename_i k
  have : 0 < p.open.val := by scalar_tac
  step as ⟨o, ho⟩
  have h' : ¬ Passed asked.val t.answer.val now.val := fun x => h (hb.2 x)
  split <;> rename_i a <;> simp only [spec_ok] <;> intro q e <;> cases Option.some.inj e <;> refine ⟨h', by scalar_tac, ?_⟩ <;> simp [a]
theorem stands_says (p : Post) (t : Times) (now : U64) :
    dispute.stands p t now ⦃ b => b = true ↔ p.open.val = 0 ∧ Passed p.«at».val t.ask.val now.val ⦄ := by
  unfold dispute.stands
  split <;> rename_i h
  · have h : p.open.val = 0 := by scalar_tac
    simpa [h] using passed_says p.«at» t.ask now
  · have h : ¬ p.open.val = 0 := by scalar_tac
    simp [h]

/-- What comes of a call that has a law. -/
theorem said {α} {x : Result α} {P : α → Prop} {y : α} (h : x ⦃ P ⦄) (e : x = ok y) : P y := by subst e; simpa using h

/-! ## What everybody gets -/
theorem shares_says (e : End) (bond fee : U128) (hb : 2 * bond.val + 2 * fee.val ≤ U128.max) :
    dispute.shares e bond fee ⦃ s => s.poster.val + s.asker.val + s.gone.val =
      (match e with | .Kept => 2 * bond.val | .Answered => 2 * fee.val | .Struck => 2 * bond.val + 2 * fee.val | .Over => 2 * fee.val) ∧
      (e = .Struck → s.asker.val = bond.val + 2 * fee.val ∧ s.gone.val = bond.val) ∧ (e = .Answered → s.gone.val = fee.val) ⦄ := by
  unfold dispute.shares
  cases e <;> simp only
  · step as ⟨i, hi⟩; simp; scalar_tac
  · simp; scalar_tac
  · step as ⟨i, hi⟩; step as ⟨j, hj⟩; simp; scalar_tac
  · step as ⟨i, hi⟩; simp; scalar_tac

/-! ## The life of a post -/
/-- A question: when it was asked, and whether there is an answer. There is none to one about a step that was not as they say. -/
structure Question where
  asked : U64
  answerable : Bool
/-- A post with the questions about it, and what the contract holds for them. `none`: it has been struck, or it stands. -/
structure Life where
  post : Option Post
  asked : List Question
  held : Nat
  stood : Bool
def total (s : Shares) : Nat := s.poster.val + s.asker.val + s.gone.val
inductive Step (t : Times) (bond fee : U128) (now : U64) : Life → Life → Prop
  | ask {p q asked held} (a : Bool) : dispute.ask p t now = ok (some q) → Step t bond fee now ⟨some p, asked, held, false⟩ ⟨some q, ⟨now, a⟩ :: asked, held + 2 * fee.val, false⟩
  | answer {p q l r held x all s} : x.answerable = true → dispute.answer p t x.asked now all = ok (some q) → dispute.shares .Answered bond fee = ok s →
      Step t bond fee now ⟨some p, l ++ x :: r, held, false⟩ ⟨some q, l ++ r, held - total s, false⟩
  | strike {p l r held x s} : dispute.passed x.asked t.answer now = ok true → dispute.shares .Struck bond fee = ok s →
      Step t bond fee now ⟨some p, l ++ x :: r, held, false⟩ ⟨none, l ++ r, held - total s, false⟩
  | over {l r held x s} : dispute.shares .Over bond fee = ok s → Step t bond fee now ⟨none, l ++ x :: r, held, false⟩ ⟨none, l ++ r, held - total s, false⟩
  | stand {p asked held s} : dispute.stands p t now = ok true → dispute.shares .Kept bond fee = ok s →
      Step t bond fee now ⟨some p, asked, held, false⟩ ⟨none, asked, held - total s, true⟩
  | withdraw {p held s} : p.open = 0#u64 → dispute.shares .Kept bond fee = ok s →
      Step t bond fee now ⟨some p, [], held, false⟩ ⟨none, [], held - total s, false⟩
/-- All that can come after a post was made. -/
inductive From (t : Times) (bond fee : U128) : Life → Life → Prop
  | here {a} : From t bond fee a a
  | next {a b c now} : From t bond fee a b → Step t bond fee now b c → From t bond fee a c

/-- The post counts its open questions, and exactly what was put up is there. -/
def Kept (bond fee : U128) (x : Life) : Prop :=
  (∀ p, x.post = some p → p.open.val = x.asked.length) ∧ x.held = (if x.post.isSome then 2 * bond.val else 0) + 2 * fee.val * x.asked.length
theorem step_kept {t bond fee now a b} (hb : 2 * bond.val + 2 * fee.val ≤ U128.max) (s : Step t bond fee now a b) (k : Kept bond fee a) : Kept bond fee b := by
  obtain ⟨k1, k2⟩ := k
  cases s with
  | ask a h =>
    have h := said (ask_says _ _ _) h _ rfl
    have := k1 _ rfl
    simp only at this
    exact ⟨by rintro _ ⟨⟩; simp only [List.length_cons]; omega, by simp only [List.length_cons, Nat.mul_add, Option.isSome_some, if_true] at *; omega⟩
  | answer _ h hs =>
    have h := said (answer_says _ _ _ _ _) h _ rfl
    have hs := (said (shares_says _ _ _ hb) hs).1
    have := k1 _ rfl
    simp only [List.length_append, List.length_cons, Option.isSome_some, if_true, Nat.mul_add] at *
    exact ⟨by rintro _ ⟨⟩; simp only [List.length_append]; omega, by simp only [total, List.length_append, Option.isSome_some, if_true, Nat.mul_add]; omega⟩
  | strike _ hs =>
    have hs := (said (shares_says _ _ _ hb) hs).1
    simp only [List.length_append, List.length_cons, Option.isSome_some, if_true, Nat.mul_add] at *
    exact ⟨by rintro _ ⟨⟩, by simp only [total, List.length_append, Nat.mul_add]; simp; omega⟩
  | over hs =>
    have hs := (said (shares_says _ _ _ hb) hs).1
    simp only [List.length_append, List.length_cons, Nat.mul_add] at *
    exact ⟨by rintro _ ⟨⟩, by simp only [total, List.length_append, Nat.mul_add]; simp at *; omega⟩
  | stand _ hs =>
    have hs := (said (shares_says _ _ _ hb) hs).1
    simp only [Option.isSome_some, if_true] at *
    exact ⟨by rintro _ ⟨⟩, by simp only [total]; simp; omega⟩
  | withdraw _ hs =>
    have hs := (said (shares_says _ _ _ hb) hs).1
    simp only [Option.isSome_some, if_true, List.length_nil] at *
    exact ⟨by rintro _ ⟨⟩, by simp only [total]; simp; omega⟩
/-- Whatever happens, there is as much as all open questions and the post are owed, and nothing beside it. -/
theorem always_kept {t bond fee a b} (hb : 2 * bond.val + 2 * fee.val ≤ U128.max) (f : From t bond fee a b) (k : Kept bond fee a) : Kept bond fee b := by
  induction f with
  | here => exact k
  | next _ s ih => exact step_kept hb s ih

/-- A question that has no answer stays until it strikes the post, or the post is gone without having stood. -/
theorem step_doubt {t bond fee now a b} (k : Kept bond fee a) (s : Step t bond fee now a b) (d : a.stood = false ∧ (a.post = none ∨ ∃ x ∈ a.asked, x.answerable = false)) :
    b.stood = false ∧ (b.post = none ∨ ∃ x ∈ b.asked, x.answerable = false) := by
  obtain ⟨k1, _⟩ := k
  cases s with
  | ask a h =>
    obtain ⟨_, h | ⟨x, hx, e⟩⟩ := d
    · cases h
    · exact ⟨rfl, .inr ⟨x, List.mem_cons_of_mem _ hx, e⟩⟩
  | answer y _ _ =>
    obtain ⟨_, h | ⟨x, hx, e⟩⟩ := d
    · cases h
    · refine ⟨rfl, .inr ⟨x, ?_, e⟩⟩
      simp only [List.mem_append, List.mem_cons] at *
      rcases hx with h | rfl | h
      · exact .inl h
      · rw [y] at e; cases e
      · exact .inr h
  | strike _ _ => exact ⟨rfl, .inl rfl⟩
  | over _ => exact ⟨rfl, .inl rfl⟩
  | stand h _ =>
    exfalso
    obtain ⟨_, h' | ⟨x, hx, _⟩⟩ := d
    · cases h'
    · have h := ((said (stands_says _ _ _) h).1 rfl).1
      have := k1 _ rfl
      have := List.length_pos_of_mem hx
      simp only at *
      omega
  | withdraw _ _ => exact ⟨rfl, .inl rfl⟩
/-- **One honest question is enough.** Once somebody asked for a step that cannot be shown, the post never stands. -/
theorem never_stands {t bond fee a b} (hb : 2 * bond.val + 2 * fee.val ≤ U128.max) (k : Kept bond fee a) (f : From t bond fee a b)
    (d : a.stood = false) (x : Question) (hx : x ∈ a.asked) (e : x.answerable = false) : b.stood = false := by
  suffices h : b.stood = false ∧ (b.post = none ∨ ∃ x ∈ b.asked, x.answerable = false) from h.1
  induction f with
  | here => exact ⟨d, .inr ⟨x, hx, e⟩⟩
  | next g s ih => exact step_doubt (always_kept hb g k) s ih

/-- Until a post may stand, a question about it is taken: all the time that the terms give, and again after all its steps were shown. -/
theorem time_to_ask (p : Post) (t : Times) (now : U64) (h : ¬ Passed p.«at».val t.ask.val now.val) (room : p.open.val < U64.max) :
    ∃ q, dispute.ask p t now = ok (some q) := by
  obtain ⟨b, e, hb⟩ := got (passed_says p.«at» t.ask now)
  have : b = false := by cases b; rfl; exact absurd (hb.1 rfl) h
  subst this
  have k : ¬ p.open = core.num.U64.MAX := by intro k; rw [k] at room; simp [core.num.U64.MAX, U64.rMax, U64.max_eq] at room
  obtain ⟨o, ho, _⟩ := got (UScalar.add_spec (x := p.open) (y := 1#u64) (by scalar_tac))
  exact ⟨{ p with «open» := o }, by unfold dispute.ask; simp [e, k, ho]⟩
/-- A question can be answered or it can strike, never both, and always one of them. -/
theorem answer_or_strike (p : Post) (t : Times) (asked now : U64) (all : Bool) (some_ : 0 < p.open.val) :
    (∃ q, dispute.answer p t asked now all = ok (some q)) ↔ dispute.passed asked t.answer now = ok false := by
  obtain ⟨b, e, _⟩ := got (passed_says asked t.answer now)
  have k : ¬ p.open = 0#u64 := by intro k; rw [k] at some_; simp at some_
  obtain ⟨o, ho, _⟩ := got (UScalar.sub_spec (x := p.open) (y := 1#u64) (by scalar_tac))
  unfold dispute.answer
  cases b <;> cases all <;> simp [e, k, ho]

#print axioms passed_says
#print axioms ask_says
#print axioms answer_says
#print axioms stands_says
#print axioms shares_says
#print axioms always_kept
#print axioms never_stands
#print axioms time_to_ask
#print axioms answer_or_strike
end DisputeProof
