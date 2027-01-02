import TasksBase
/-!
What paid standing tasks go by (Spec 32), proved about the Rust itself: `TasksBase` is made from `src/lib.rs`.

First the slots and beats. Then who is paid for a slot, and that each is billed and acts once. Then what comes of questions, and at last the money, over any order of steps. That a leaf stands in a
beat, who speaks, and which beats there are, the program sees to (`contracts/tasks`). How much may be paid by acts in a period and in all is `contracts/rights`, whose proof has `never_more` and
`never_more_in_a_period`. What goes over several parties who lie, sleep or agree is `formal/tla/StandingTasks.tla`.
-/
open Aeneas Aeneas.Std Result WP tasks_base
namespace TasksBaseProof

theorem okInj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h
theorem got {α} {x : Result α} {P : α → Prop} (h : x ⦃ P ⦄) : ∃ y, x = ok y ∧ P y := by
  cases x <;> simp_all
theorem said {α} {x : Result α} {P : α → Prop} {y : α} (h : x ⦃ P ⦄) (e : x = ok y) : P y := by subst e; simpa using h

/-! ## Slots and beats -/

def Passed (since ms now : Nat) : Prop := since ≤ now ∧ ms ≤ now - since
theorem passed_says (since ms now : U64) : tasks_base.passed since ms now ⦃ b => b = true ↔ Passed since.val ms.val now.val ⦄ := by
  unfold tasks_base.passed Passed
  split <;> rename_i h
  · have h : since.val ≤ now.val := by scalar_tac
    step as ⟨d, hd⟩
    constructor
    · intro k; have := of_decide_eq_true k; exact ⟨h, by scalar_tac⟩
    · intro k; exact decide_eq_true (by have := k.2; scalar_tac)
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]; intro k; exact absurd k (by scalar_tac)

/-- As anybody would write it down. -/
def time (w : Every) (n : Nat) : Nat := w.first_ms.val + n * w.every_ms.val
theorem due_says (w : Every) (n : U64) :
    tasks_base.due w n ⦃ r => match r with
      | some t => t.val = time w n.val ∧ t.val ≤ w.until_ms.val ∧ 0 < w.every_ms.val
      | none => w.every_ms.val = 0 ∨ w.until_ms.val < time w n.val ⦄ := by
  unfold tasks_base.due
  split
  · rename_i h
    simp only [WP.spec_ok]
    exact Or.inl (by simp [h])
  rename_i h
  have nz : w.every_ms.val ≠ 0 := fun k => h (by scalar_tac)
  have pos : 0 < w.every_ms.val := Nat.pos_of_ne_zero nz
  split
  · rename_i h1
    have h1 : w.until_ms.val < w.first_ms.val := by scalar_tac
    simp only [WP.spec_ok]
    exact Or.inr (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _))
  rename_i h1
  have h1 : w.first_ms.val ≤ w.until_ms.val := by scalar_tac
  step as ⟨d, hd⟩
  have hd : d.val = w.until_ms.val - w.first_ms.val := by scalar_tac
  step as ⟨q, hq⟩
  rw [hd] at hq
  split
  · rename_i h2
    have h2 : q.val < n.val := by scalar_tac
    rw [hq] at h2
    have := (Nat.div_lt_iff_lt_mul pos).1 h2
    simp only [WP.spec_ok]
    refine Or.inr ?_
    unfold time
    omega
  rename_i h2
  have h2 : n.val ≤ q.val := by scalar_tac
  rw [hq] at h2
  have le := (Nat.le_div_iff_mul_le pos).1 h2
  have top : w.until_ms.val ≤ U64.max := by scalar_tac
  have room : n.val * w.every_ms.val ≤ U64.max := by omega
  step as ⟨m, hm⟩
  have room2 : w.first_ms.val + m.val ≤ U64.max := by omega
  step as ⟨t, ht⟩
  have e : t.val = time w n.val := by unfold time; omega
  exact ⟨e, by omega, pos⟩

theorem most_ms : tasks_base.MOST_MS.val = 9007199254740992 := by simp [tasks_base.MOST_MS]
theorem top64 : 18446744073709551615 ≤ U64.max := by
  first
  | scalar_tac
  | simp [U64.max, U64.numBits]
theorem turn_from_says (due grace seat : U64) :
    tasks_base.turn_from due grace seat ⦃ r => match r with
      | some t => t.val = due.val + seat.val * grace.val ∧ seat.val ≤ 3
      | none => 9007199254740992 < due.val ∨ 9007199254740992 < grace.val ∨ 3 < seat.val ⦄ := by
  unfold tasks_base.turn_from
  have mm := most_ms
  split
  · rename_i h1
    have h1 : 9007199254740992 < due.val := by scalar_tac
    simp only [WP.spec_ok]
    exact Or.inl h1
  rename_i h1
  have h1 : due.val ≤ 9007199254740992 := by scalar_tac
  split
  · rename_i h2
    have h2 : 9007199254740992 < grace.val := by scalar_tac
    simp only [WP.spec_ok]
    exact Or.inr (Or.inl h2)
  rename_i h2
  have h2 : grace.val ≤ 9007199254740992 := by scalar_tac
  split
  · rename_i h3
    have h3 : 3 < seat.val := by scalar_tac
    simp only [WP.spec_ok]
    exact Or.inr (Or.inr h3)
  rename_i h3
  have h3 : seat.val ≤ 3 := by scalar_tac
  have top := top64
  have small : seat.val * grace.val ≤ 3 * 9007199254740992 := Nat.mul_le_mul h3 h2
  have room : seat.val * grace.val ≤ U64.max := by omega
  step as ⟨m, hm⟩
  have room2 : due.val + m.val ≤ U64.max := by omega
  step as ⟨t, ht⟩
  exact ⟨by rw [ht, hm], h3⟩

theorem period_says (now beat : U64) :
    tasks_base.period now beat ⦃ r => match r with
      | some p => p.val = now.val / beat.val ∧ 0 < beat.val
      | none => beat.val = 0 ⦄ := by
  unfold tasks_base.period
  split
  · rename_i h
    simp [h]
  rename_i h
  have nz : beat.val ≠ 0 := fun k => h (by scalar_tac)
  step as ⟨d, hd⟩
  exact ⟨hd, Nat.pos_of_ne_zero nz⟩

theorem in_beat_says (p beat now : U64) :
    tasks_base.in_beat p beat now ⦃ r => r = true ↔ 0 < beat.val ∧ now.val / beat.val = p.val + 1 ⦄ := by
  unfold tasks_base.in_beat
  split
  · rename_i h
    have h : beat.val = 0 := by simp [h]
    simp [h]
  rename_i h
  have nz : beat.val ≠ 0 := fun k => h (by scalar_tac)
  have pos : 0 < beat.val := Nat.pos_of_ne_zero nz
  step as ⟨d, hd⟩
  split
  · rename_i h1
    have h1 : d.val = 0 := by simp [h1]
    rw [hd] at h1
    simp only [WP.spec_ok]
    constructor
    · intro k
      exact absurd k (by decide)
    · rintro ⟨_, k⟩
      omega
  rename_i h1
  have h1 : d.val ≠ 0 := fun k => h1 (by scalar_tac)
  step as ⟨e, he⟩
  have he : e.val = d.val - 1 := by scalar_tac
  try simp only [decide_eq_true_eq]
  constructor
  · intro k
    have k : e.val = p.val := by simpa using congrArg UScalar.val (by simpa using k : e = p)
    exact ⟨pos, by omega⟩
  · rintro ⟨_, k⟩
    have k : e = p := UScalar.eq_of_val_eq (by omega)
    simp [k]

theorem closed_says (p beat now : U64) :
    tasks_base.closed p beat now ⦃ r => r = true ↔ 0 < beat.val ∧ p.val + 2 ≤ now.val / beat.val ⦄ := by
  unfold tasks_base.closed
  split
  · rename_i h
    have h : beat.val = 0 := by simp [h]
    simp [h]
  rename_i h
  have nz : beat.val ≠ 0 := fun k => h (by scalar_tac)
  have pos : 0 < beat.val := Nat.pos_of_ne_zero nz
  step as ⟨d, hd⟩
  split
  · rename_i h1
    have h1 : d.val < 2 := by scalar_tac
    rw [hd] at h1
    simp only [WP.spec_ok]
    exact ⟨fun k => absurd k (by decide), fun k => by have := k.2; exfalso; omega⟩
  rename_i h1
  have h1 : 2 ≤ d.val := by scalar_tac
  step as ⟨e, he⟩
  have he : e.val = d.val - 2 := by scalar_tac
  constructor
  · intro k
    have k := of_decide_eq_true k
    have k : p.val ≤ e.val := by scalar_tac
    exact ⟨pos, by omega⟩
  · rintro ⟨_, k⟩
    have k : p.val ≤ e.val := by omega
    exact decide_eq_true (by scalar_tac)

theorem kept_says (p beat keep now : U64) :
    tasks_base.kept p beat keep now ⦃ r => r = true ↔ 0 < beat.val ∧ now.val / beat.val ≤ p.val + keep.val ⦄ := by
  unfold tasks_base.kept
  split
  · rename_i h
    have h : beat.val = 0 := by simp [h]
    simp [h]
  rename_i h
  have nz : beat.val ≠ 0 := fun k => h (by scalar_tac)
  have pos : 0 < beat.val := Nat.pos_of_ne_zero nz
  step as ⟨d, hd⟩
  split
  · rename_i h1
    have h1 : d.val ≤ p.val := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨fun _ => ⟨pos, by omega⟩, fun _ => trivial⟩
  rename_i h1
  have h1 : p.val < d.val := by scalar_tac
  step as ⟨e, he⟩
  have he : e.val = d.val - p.val := by scalar_tac
  constructor
  · intro k
    have k := of_decide_eq_true k
    have k : e.val ≤ keep.val := by scalar_tac
    exact ⟨pos, by omega⟩
  · rintro ⟨_, k⟩
    have k : e.val ≤ keep.val := by omega
    exact decide_eq_true (by scalar_tac)

/-- **Nobody is paid for a slot to come:** where a beat may be written, the turn that stands in it had begun. So no `done` can be above what was due. -/
theorem beat_after_turn {due grace seat beat t p now : U64} (a : tasks_base.turn_from due grace seat = ok (some t)) (b : tasks_base.period t beat = ok (some p))
    (c : tasks_base.in_beat p beat now = ok true) : due.val + seat.val * grace.val < now.val := by
  have ht := (said (turn_from_says due grace seat) a).1
  obtain ⟨hp, pos⟩ := said (period_says t beat) b
  have hb := ((said (in_beat_says p beat now) c).1 rfl).2
  have one : t.val < (p.val + 1) * beat.val := (Nat.div_lt_iff_lt_mul pos).1 (by omega)
  have two : (p.val + 1) * beat.val ≤ now.val := by
    rw [← hb]
    exact Nat.div_mul_le_self _ _
  omega
/-- **What is missing stays missing:** once a beat is closed, it can't be written at any later time. So who is paid for a slot doesn't change after the first bill. -/
theorem closed_for_good {p beat now later : U64} (a : tasks_base.closed p beat now = ok true) (le : now.val ≤ later.val) : tasks_base.in_beat p beat later ≠ ok true := by
  intro b
  have a := ((said (closed_says p beat now) a).1 rfl).2
  have b := ((said (in_beat_says p beat later) b).1 rfl).2
  have up : now.val / beat.val ≤ later.val / beat.val := Nat.div_le_div_right le
  omega
/-- **Who has to answer finds the beat:** whatever takes its place, by its number modulo `keep`, is written after the time until which it was to be kept. -/
theorem there_to_answer {p q beat keep until_ when_ : U64} (a : tasks_base.kept p beat keep until_ = ok true) (b : tasks_base.in_beat q beat when_ = ok true)
    (before : when_.val ≤ until_.val) (same : q.val % keep.val = p.val % keep.val) (other : p.val < q.val) : False := by
  have a := ((said (kept_says p beat keep until_) a).1 rfl).2
  have b := ((said (in_beat_says q beat when_) b).1 rfl).2
  have up : when_.val / beat.val ≤ until_.val / beat.val := Nat.div_le_div_right before
  have hq := Nat.div_add_mod q.val keep.val
  have hp := Nat.div_add_mod p.val keep.val
  rw [same] at hq
  rcases Nat.lt_or_ge (p.val / keep.val) (q.val / keep.val) with l | l
  · have := Nat.mul_le_mul_left keep.val (show p.val / keep.val + 1 ≤ q.val / keep.val from l)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  · have := Nat.mul_le_mul_left keep.val l
    omega
/-- **No standby works in vain:** where the grace is two beats or more, every beat in which an earlier seat could have the slot is closed when the turn of a later one begins. -/
theorem turn_after_beats {due grace i j beat t p s now : U64} (lt : i.val < j.val) (long : 2 * beat.val ≤ grace.val)
    (a : tasks_base.turn_from due grace i = ok (some t)) (b : tasks_base.period t beat = ok (some p)) (c : tasks_base.turn_from due grace j = ok (some s))
    (begun : s.val ≤ now.val) : tasks_base.closed p beat now = ok true := by
  have ht := (said (turn_from_says due grace i) a).1
  have hs := (said (turn_from_says due grace j) c).1
  obtain ⟨hp, pos⟩ := said (period_says t beat) b
  obtain ⟨r, e, h⟩ := got (closed_says p beat now)
  suffices far : p.val + 2 ≤ now.val / beat.val by rw [e, h.2 ⟨pos, far⟩]
  rw [Nat.le_div_iff_mul_le pos, Nat.add_mul]
  have one : p.val * beat.val ≤ t.val := by rw [hp]; exact Nat.div_mul_le_self _ _
  have two : (i.val + 1) * grace.val ≤ j.val * grace.val := Nat.mul_le_mul_right _ lt
  rw [Nat.add_mul, Nat.one_mul] at two
  omega

/-! ## Who is paid for a slot -/

theorem serves_says (since until_ due : U64) : tasks_base.serves since until_ due ⦃ b => b = true ↔ since.val ≤ due.val ∧ due.val < until_.val ⦄ := by
  unfold tasks_base.serves
  split <;> rename_i h
  · have h : since.val ≤ due.val := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨fun k => ⟨h, by have := of_decide_eq_true k; scalar_tac⟩, fun k => decide_eq_true (by have := k.2; scalar_tac)⟩
  · simp only [WP.spec_ok]
    exact ⟨fun k => absurd k (by decide), fun k => absurd k.1 (by scalar_tac)⟩

/-- It serves the slot, and has a beat there. -/
def runs (s : Seen) : Bool := s.serves && s.beat
theorem ran_is (s : Seen) : tasks_base.ran s = ok (runs s) := by
  obtain ⟨a, b⟩ := s
  cases a <;> cases b <;> simp [tasks_base.ran, runs]
theorem payee_is (a b c d : Seen) :
    tasks_base.payee a b c d = ok (if runs a = true then some 0#u64 else if runs b = true then some 1#u64 else if runs c = true then some 2#u64 else if runs d = true then some 3#u64 else none) := by
  unfold tasks_base.payee
  simp only [ran_is, Aeneas.Std.bind_ok]
  cases runs a <;> cases runs b <;> cases runs c <;> cases runs d <;> simp
def seat (a b c d : Seen) : Nat → Seen
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d
/-- **The first in the order:** whoever is paid for a slot ran it, and none before them did. -/
theorem seat_order {a b c d : Seen} {j : U64} (h : tasks_base.payee a b c d = ok (some j)) :
    j.val ≤ 3 ∧ runs (seat a b c d j.val) = true ∧ ∀ i, i < j.val → runs (seat a b c d i) = false := by
  rw [payee_is] at h
  have h := okInj h
  split at h
  · rename_i ha
    cases Option.some.inj h
    exact ⟨by simp, by simpa [seat] using ha, fun i hi => by simp at hi⟩
  rename_i ha
  split at h
  · rename_i hb
    cases Option.some.inj h
    refine ⟨by simp, by simpa [seat] using hb, fun i hi => ?_⟩
    have hi : i < 1 := by simpa using hi
    have : i = 0 := by omega
    subst this
    simpa [seat] using ha
  rename_i hb
  split at h
  · rename_i hc
    cases Option.some.inj h
    refine ⟨by simp, by simpa [seat] using hc, fun i hi => ?_⟩
    have hi : i < 2 := by simpa using hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simpa [seat] using ha
    · simpa [seat] using hb
  rename_i hc
  split at h
  · rename_i hd
    cases Option.some.inj h
    refine ⟨by simp, by simpa [seat] using hd, fun i hi => ?_⟩
    have hi : i < 3 := by simpa using hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simpa [seat] using ha
    · simpa [seat] using hb
    · simpa [seat] using hc
  · cases h
/-- **One is paid for a slot, and the same for all:** two seats that the same log shows, each up to its own place, can't both be the one. -/
theorem paid_once {a b c d a' b' c' d' : Seen} {j k : U64} (h : tasks_base.payee a b c d = ok (some j)) (h' : tasks_base.payee a' b' c' d' = ok (some k))
    (same : ∀ i, i ≤ j.val → i ≤ k.val → seat a b c d i = seat a' b' c' d' i) : j = k := by
  obtain ⟨_, r, f⟩ := seat_order h
  obtain ⟨_, r', f'⟩ := seat_order h'
  apply UScalar.eq_of_val_eq
  rcases Nat.lt_trichotomy j.val k.val with l | l | l
  · have := f' _ l
    rw [← same _ (Nat.le_refl _) (Nat.le_of_lt l), r] at this
    cases this
  · exact l
  · have := f _ l
    rw [same _ (Nat.le_of_lt l) (Nat.le_refl _), r'] at this
    cases this

theorem bills_says (next first after_ most : U64) :
    tasks_base.bills next first after_ most ⦃ b => b = true ↔ next.val ≤ first.val ∧ first.val < after_.val ∧ after_.val ≤ first.val + most.val ⦄ := by
  unfold tasks_base.bills
  split
  · rename_i h
    have h : first.val < next.val := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨fun k => absurd k (by decide), fun k => by have := k.1; exfalso; omega⟩
  rename_i h
  have h : next.val ≤ first.val := by scalar_tac
  split
  · rename_i h1
    have h1 : after_.val ≤ first.val := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨fun k => absurd k (by decide), fun k => by have := k.2.1; exfalso; omega⟩
  rename_i h1
  have h1 : first.val < after_.val := by scalar_tac
  step as ⟨d, hd⟩
  have hd : d.val = after_.val - first.val := by scalar_tac
  constructor
  · intro k
    have k := of_decide_eq_true k
    have k : d.val ≤ most.val := by scalar_tac
    exact ⟨h, h1, by omega⟩
  · rintro ⟨_, _, k⟩
    have k : d.val ≤ most.val := by omega
    exact decide_eq_true (by scalar_tac)
/-- All that a seat ever bills of a task, each as the slots from one number up to another, and from where it may bill next. -/
inductive Billed : List (Nat × Nat) → U64 → Prop
  | begun (n) : Billed [] n
  | line {h next first after_ most} : Billed h next → tasks_base.bills next first after_ most = ok true → Billed (h ++ [(first.val, after_.val)]) after_
theorem billed_below {h next} (b : Billed h next) : ∀ x ∈ h, x.2 ≤ next.val := by
  induction b with
  | begun => simp
  | line _ e ih =>
    have e := (said (bills_says _ _ _ _) e).1 rfl
    intro x hx
    rcases List.mem_append.1 hx with h1 | h1
    · have := ih x h1; omega
    · have := List.mem_singleton.1 h1; subst this; exact Nat.le_refl _
/-- **No seat bills a slot twice:** the slots of a later line begin where those of every earlier one are over. -/
theorem billed_once {h next} (b : Billed h next) : h.Pairwise (fun x y => x.2 ≤ y.1) := by
  induction b with
  | begun => exact List.Pairwise.nil
  | line before e ih =>
    have e := (said (bills_says _ _ _ _) e).1 rfl
    rw [List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    have := billed_below before x hx
    have := List.mem_singleton.1 hy
    subst this
    simp only
    omega

theorem may_act_says (next n due late now : U64) :
    tasks_base.may_act next n due late now ⦃ b => b = true ↔ next.val ≤ n.val ∧ due.val ≤ now.val ∧ now.val < due.val + late.val ⦄ := by
  unfold tasks_base.may_act
  split
  · rename_i h
    have h : n.val < next.val := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨fun k => absurd k (by decide), fun k => by have := k.1; exfalso; omega⟩
  rename_i h
  have h : next.val ≤ n.val := by scalar_tac
  split
  · rename_i h1
    have h1 : now.val < due.val := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨fun k => absurd k (by decide), fun k => by have := k.2.1; exfalso; omega⟩
  rename_i h1
  have h1 : due.val ≤ now.val := by scalar_tac
  step as ⟨d, hd⟩
  have hd : d.val = now.val - due.val := by scalar_tac
  constructor
  · intro k
    have k := of_decide_eq_true k
    have k : d.val < late.val := by scalar_tac
    exact ⟨h, h1, by omega⟩
  · rintro ⟨_, _, k⟩
    have k : d.val < late.val := by omega
    exact decide_eq_true (by scalar_tac)
theorem max64 : (core.num.U64.MAX).val = U64.max := by simp [core.num.U64.MAX, U64.rMax, U64.max, U64.numBits]
theorem acted_says (n : U64) : tasks_base.acted n ⦃ r => match r with | some m => m.val = n.val + 1 | none => n.val = U64.max ⦄ := by
  unfold tasks_base.acted
  split
  · rename_i h
    simp only [WP.spec_ok]
    rw [h]
    exact max64
  rename_i h
  have h : n.val ≠ U64.max := fun k => h (UScalar.eq_of_val_eq (k.trans max64.symm))
  have top : n.val ≤ U64.max := by scalar_tac
  have room : n.val + 1 ≤ U64.max := by omega
  step as ⟨m, hm⟩
  exact hm
/-- The slots of a task that acted, in the order in which they did, and the first that still may. -/
inductive Acts : List Nat → U64 → Prop
  | begun (n) : Acts [] n
  | act {h next m} (n due late now : U64) : Acts h next → tasks_base.may_act next n due late now = ok true → tasks_base.acted n = ok (some m) → Acts (h ++ [n.val]) m
theorem acts_below {h next} (a : Acts h next) : ∀ x ∈ h, x < next.val := by
  induction a with
  | begun => simp
  | act n due late now _ e f ih =>
    have e := (said (may_act_says _ _ _ _ _) e).1 rfl
    have f := said (acted_says _) f
    simp only at f
    intro x hx
    rcases List.mem_append.1 hx with h1 | h1
    · have := ih x h1; omega
    · have := List.mem_singleton.1 h1; omega
/-- **A slot acts once,** whoever asks for it, and never after a later one. -/
theorem act_once {h next} (a : Acts h next) : h.Pairwise (· < ·) := by
  induction a with
  | begun => exact List.Pairwise.nil
  | act n due late now before e f ih =>
    have e := (said (may_act_says _ _ _ _ _) e).1 rfl
    rw [List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    have := acts_below before x hx
    have := List.mem_singleton.1 hy
    omega

/-! ## What comes of questions -/

def isLost : End → Bool
  | .Struck => true
  | .Refuted => true
  | _ => false
theorem lost_is (e : End) : tasks_base.lost e = ok (isLost e) := by cases e <;> simp [tasks_base.lost, isLost]
def worst : End → End → End
  | .Struck, _ => .Struck
  | .Refuted, _ => .Refuted
  | .Stands, b => b
  | .Waits, .Struck => .Struck
  | .Waits, .Refuted => .Refuted
  | .Waits, _ => .Waits
  | .Silent, .Stands => .Silent
  | .Silent, b => b
theorem join_is (a b : End) : tasks_base.join a b = ok (worst a b) := by
  cases a <;> cases b <;> simp [tasks_base.join, tasks_base.lost, worst]
/-- What an item comes to by all that was found: the program goes along the questions and joins them one by one. -/
def all (so_far : End) (next : List End) : End := next.foldl worst so_far

theorem worst_lost (a b) : isLost (worst a b) = (isLost a || isLost b) := by cases a <;> cases b <;> rfl
theorem all_lost (l : List End) : ∀ s, isLost (all s l) = (isLost s || l.any isLost) := by
  induction l with
  | nil => intro s; simp [all]
  | cons x l ih =>
    intro s
    have := ih (worst s x)
    simp only [all, List.foldl_cons, List.any_cons] at *
    rw [this, worst_lost, Bool.or_assoc]
theorem worst_waits (a b) (h : worst a b = .Waits) : a = .Waits ∨ b = .Waits := by cases a <;> cases b <;> simp_all [worst]
theorem all_waits (l : List End) : ∀ s, all s l = .Waits → s = .Waits ∨ End.Waits ∈ l := by
  induction l with
  | nil => intro s h; exact Or.inl h
  | cons x l ih =>
    intro s h
    rcases ih (worst s x) h with h1 | h1
    · rcases worst_waits s x h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (by rw [h2]; exact List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ h1)
theorem all_stands (l : List End) : ∀ s, (s = .Stands ∨ s = .Waits) → (∀ e ∈ l, e = .Stands ∨ e = .Waits) → (all s l = .Stands ∨ all s l = .Waits) := by
  induction l with
  | nil => intro s h _; exact h
  | cons x l ih =>
    intro s h k
    refine ih (worst s x) ?_ fun e he => k e (List.mem_cons_of_mem _ he)
    rcases h with rfl | rfl <;> rcases k x (List.mem_cons_self ..) with rfl | rfl <;> simp [worst]

theorem open_says (since : U64) (t : Times) (f : Found) (now : U64) :
    tasks_base.says .Open since t f now ⦃ e => (e = .Struck ∧ Passed since.val t.answer_ms.val now.val) ∨ (e = .Waits ∧ ¬ Passed since.val t.answer_ms.val now.val) ⦄ := by
  unfold tasks_base.says
  simp only
  step with passed_says as ⟨b, hb⟩
  cases b <;> simp at hb <;> simp [hb]
theorem answered_says (since : U64) (t : Times) (f : Found) (now : U64) :
    tasks_base.says .Answered since t f now ⦃ e => (e = .Stands ∧ Passed since.val t.window_ms.val now.val) ∨ (e = .Waits ∧ ¬ Passed since.val t.window_ms.val now.val) ⦄ := by
  unfold tasks_base.says
  simp only
  step with passed_says as ⟨b, hb⟩
  cases b <;> simp at hb <;> simp [hb]
theorem silent_says (since : U64) (t : Times) (now : U64) :
    tasks_base.says .Challenged since t .Nothing now ⦃ e => (e = .Silent ∧ Passed since.val t.verdict_ms.val now.val) ∨ (e = .Waits ∧ ¬ Passed since.val t.verdict_ms.val now.val) ⦄ := by
  unfold tasks_base.says
  simp only
  step with passed_says as ⟨b, hb⟩
  cases b <;> simp at hb <;> simp [hb]
theorem same_says (since : U64) (t : Times) (now : U64) : tasks_base.says .Challenged since t .Same now = ok .Stands := by simp [tasks_base.says]
theorem other_says (since : U64) (t : Times) (now : U64) : tasks_base.says .Challenged since t .Other now = ok .Refuted := by simp [tasks_base.says]
theorem unasked_says (since : U64) (t : Times) (now : U64) :
    tasks_base.unasked since t now ⦃ e => (e = .Stands ∧ Passed since.val t.window_ms.val now.val) ∨ (e = .Waits ∧ ¬ Passed since.val t.window_ms.val now.val) ⦄ := by
  unfold tasks_base.unasked
  step with passed_says as ⟨b, hb⟩
  cases b <;> simp at hb <;> simp [hb]

/-! ## Who gets what -/

theorem least_says (a b : U128) : tasks_base.least a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold tasks_base.least
  split <;> simp only [WP.spec_ok] <;> scalar_tac
/-- All of an item's pay and of its lock goes somewhere. It is paid only if it stands, and the lock is free only if nothing was found against it. -/
theorem share_says (how : End) (pay locked fee reward : U128) :
    tasks_base.share how pay locked fee reward ⦃ r => match r with
      | none => how = .Waits
      | some s => how ≠ .Waits ∧ s.payee.val + s.back.val = pay.val ∧ s.freed.val + s.owner.val + s.finder.val + s.judges.val = locked.val ∧
          (how = .Stands → s.payee.val = pay.val ∧ s.freed.val = locked.val) ∧ (how = .Silent → s.payee.val = 0 ∧ s.freed.val = locked.val) ∧
          (isLost how = true → s.payee.val = 0 ∧ s.freed.val = 0) ∧ (how = .Struck → s.judges.val = 0 ∧ s.finder.val = min reward.val locked.val) ∧
          (how = .Refuted → s.judges.val = min fee.val locked.val ∧ s.finder.val = min reward.val (locked.val - s.judges.val)) ⦄ := by
  unfold tasks_base.share
  cases how with
  | Waits => simp
  | Stands => simp [isLost]
  | Silent => simp [isLost]
  | Struck =>
    simp only
    step with least_says as ⟨f, hf⟩
    have le : f.val ≤ locked.val := by omega
    step as ⟨o, ho⟩
    have ho : o.val = locked.val - f.val := by scalar_tac
    simp [isLost] <;> omega
  | Refuted =>
    simp only
    step with least_says as ⟨j, hj⟩
    have le : j.val ≤ locked.val := by omega
    step as ⟨r, hr⟩
    have hr : r.val = locked.val - j.val := by scalar_tac
    step with least_says as ⟨f, hf⟩
    have le2 : f.val ≤ r.val := by omega
    step as ⟨o, ho⟩
    have ho : o.val = r.val - f.val := by scalar_tac
    simp [isLost] <;> omega

/-- **Silence doesn't pay.** An open question whose time is over takes the whole item, whatever else was asked and however much was billed: nothing is paid, and nothing of the lock is free. -/
theorem line_silent {since : U64} {t : Times} {f : Found} {now pay locked fee reward} {e s : End} {l : List End} {r : Shares}
    (asked : tasks_base.says .Open since t f now = ok e) (mine : e ∈ l) (gone : Passed since.val t.answer_ms.val now.val)
    (h : tasks_base.share (all s l) pay locked fee reward = ok (some r)) : r.payee.val = 0 ∧ r.freed.val = 0 := by
  have e1 : e = .Struck := by
    rcases said (open_says since t f now) asked with h | h
    · exact h.1
    · exact absurd gone h.2
  have : isLost (all s l) = true := by
    rw [all_lost, Bool.or_eq_true]
    exact Or.inr (List.any_eq_true.2 ⟨e, mine, by rw [e1]; rfl⟩)
  exact (said (share_says _ _ _ _ _) h).2.2.2.2.2.1 this
/-- So is a leaf that the judges found wrong. -/
theorem line_wrong {since : U64} {t : Times} {now pay locked fee reward} {e s : End} {l : List End} {r : Shares}
    (asked : tasks_base.says .Challenged since t .Other now = ok e) (mine : e ∈ l)
    (h : tasks_base.share (all s l) pay locked fee reward = ok (some r)) : r.payee.val = 0 ∧ r.freed.val = 0 := by
  rw [other_says] at asked
  have e1 : e = .Refuted := (okInj asked).symm
  have : isLost (all s l) = true := by
    rw [all_lost, Bool.or_eq_true]
    exact Or.inr (List.any_eq_true.2 ⟨e, mine, by rw [e1]; rfl⟩)
  exact (said (share_says _ _ _ _ _) h).2.2.2.2.2.1 this

/-- A question that an honest executor leaves: answered, and if somebody says that it is wrong, the judges found the same. -/
inductive Honest (t : Times) (now : U64) (e : End) : Prop
  | answered (since : U64) (f : Found) : tasks_base.says .Answered since t f now = ok e → Honest t now e
  | upheld (since : U64) : tasks_base.says .Challenged since t .Same now = ok e → Honest t now e
/-- **Whoever did the work is paid for it:** if every question was answered, and the judges found the same wherever they were asked, an item ends with all its pay and its lock free, whoever
    asked and however often. -/
theorem line_honest {since : U64} {t : Times} {now pay locked fee reward} {s : End} {l : List End} {r : Shares} (b : tasks_base.unasked since t now = ok s)
    (good : ∀ e ∈ l, Honest t now e) (h : tasks_base.share (all s l) pay locked fee reward = ok (some r)) : r.payee.val = pay.val ∧ r.freed.val = locked.val := by
  have hs : s = .Stands ∨ s = .Waits := by
    rcases said (unasked_says since t now) b with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hl : ∀ e ∈ l, e = .Stands ∨ e = .Waits := by
    intro e he
    cases good e he with
    | answered a f k =>
      rcases said (answered_says a t f now) k with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    | upheld a k =>
      rw [same_says] at k
      exact Or.inl (okInj k).symm
  have sh := said (share_says _ _ _ _ _) h
  simp only at sh
  rcases all_stands l s hs hl with e | e
  · exact sh.2.2.2.1 e
  · exact absurd e sh.1

/-- How long the longest wait is. -/
def longest (t : Times) : Nat := max t.window_ms.val (max t.answer_ms.val t.verdict_ms.val)
theorem says_ends (q : Asked) (since : U64) (t : Times) (f : Found) (now : U64) (late : since.val + longest t ≤ now.val) :
    ∃ e, tasks_base.says q since t f now = ok e ∧ e ≠ .Waits := by
  unfold longest at late
  have w : Passed since.val t.window_ms.val now.val := by unfold Passed; omega
  have a : Passed since.val t.answer_ms.val now.val := by unfold Passed; omega
  have v : Passed since.val t.verdict_ms.val now.val := by unfold Passed; omega
  cases q with
  | Open =>
    obtain ⟨e, h1, h2 | h2⟩ := got (open_says since t f now)
    · exact ⟨e, h1, by rw [h2.1]; simp⟩
    · exact absurd a h2.2
  | Answered =>
    obtain ⟨e, h1, h2 | h2⟩ := got (answered_says since t f now)
    · exact ⟨e, h1, by rw [h2.1]; simp⟩
    · exact absurd w h2.2
  | Challenged =>
    cases f with
    | Same => exact ⟨_, same_says since t now, by simp⟩
    | Other => exact ⟨_, other_says since t now, by simp⟩
    | Nothing =>
      obtain ⟨e, h1, h2 | h2⟩ := got (silent_says since t now)
      · exact ⟨e, h1, by rw [h2.1]; simp⟩
      · exact absurd v h2.2
/-- **No money is stuck:** once the longest wait is over since the last that was said about an item, it ends, whatever anybody did or left. -/
theorem ends_come {since : U64} {t : Times} {now pay locked fee reward} {s : End} {l : List End} (b : tasks_base.unasked since t now = ok s) (late : since.val + longest t ≤ now.val)
    (each : ∀ e ∈ l, ∃ q f, ∃ a : U64, a.val + longest t ≤ now.val ∧ tasks_base.says q a t f now = ok e) :
    ∃ r, tasks_base.share (all s l) pay locked fee reward = ok (some r) := by
  have done_ : all s l ≠ .Waits := by
    intro h
    rcases all_waits l s h with h | h
    · rcases said (unasked_says since t now) b with k | k
      · rw [k.1] at h; cases h
      · refine absurd ?_ k.2
        unfold longest at late
        unfold Passed
        omega
    · obtain ⟨q, f, a, la, e⟩ := each _ h
      obtain ⟨e', h1, h2⟩ := says_ends q a t f now la
      rw [e] at h1
      exact h2 (okInj h1).symm
  obtain ⟨r, e, p⟩ := got (share_says (all s l) pay locked fee reward)
  cases r with
  | none => exact absurd p done_
  | some r => exact ⟨r, e⟩

theorem returns_says (asked : Asked) (how : End) (over : Bool) (fee bond judge : U128) :
    tasks_base.returns asked how over fee bond judge ⦃ r => r.fee_back.val + r.fee_paid.val = fee.val ∧ r.bond_back.val + r.bond_paid.val + r.judges.val = bond.val ∧
      (asked = .Open → r.fee_back.val = fee.val) ∧ (asked ≠ .Open → r.fee_paid.val = fee.val) ∧ (asked = .Challenged → how = .Refuted → r.bond_back.val = bond.val) ⦄ := by
  unfold tasks_base.returns
  cases asked with
  | Open => simp
  | Answered => simp
  | Challenged =>
    cases how with
    | Stands =>
      simp only
      step with least_says as ⟨j, hj⟩
      have le : j.val ≤ bond.val := by omega
      step as ⟨p, hp⟩
      have hp : p.val = bond.val - j.val := by scalar_tac
      simp <;> omega
    | Silent => cases over <;> simp
    | Waits => simp
    | Struck => simp
    | Refuted => simp

/-! ## The money, over any order of steps -/

theorem take_says (pot bond locked pay need : U128) :
    tasks_base.take pot bond locked pay need ⦃ r => match r with
      | some o => o.pot.val + pay.val = pot.val ∧ o.locked.val = locked.val + need.val ∧ o.locked.val ≤ bond.val
      | none => tasks_base.MOST.val < pay.val ∨ tasks_base.MOST.val < need.val ∨ pot.val < pay.val ∨ bond.val < locked.val + need.val ⦄ := by
  unfold tasks_base.take
  split
  · rename_i h
    simp only [WP.spec_ok]
    exact Or.inl (by scalar_tac)
  split
  · rename_i h
    simp only [WP.spec_ok]
    exact Or.inr (Or.inl (by scalar_tac))
  split
  · rename_i h
    simp only [WP.spec_ok]
    exact Or.inr (Or.inr (Or.inl (by scalar_tac)))
  rename_i h1
  have h1 : pay.val ≤ pot.val := by scalar_tac
  split
  · rename_i h
    have h : bond.val < locked.val := by scalar_tac
    simp only [WP.spec_ok]
    exact Or.inr (Or.inr (Or.inr (by omega)))
  rename_i h2
  have h2 : locked.val ≤ bond.val := by scalar_tac
  have top : bond.val ≤ U128.max := by scalar_tac
  step as ⟨i, hi⟩
  have hi : i.val = bond.val - locked.val := by scalar_tac
  split
  · rename_i h
    have h : i.val < need.val := by scalar_tac
    simp only [WP.spec_ok]
    exact Or.inr (Or.inr (Or.inr (by omega)))
  rename_i h3
  have h3 : need.val ≤ i.val := by scalar_tac
  step as ⟨a, ha⟩
  have ha : a.val = pot.val - pay.val := by scalar_tac
  have room : locked.val + need.val ≤ U128.max := by omega
  step as ⟨b, hb⟩
  exact ⟨by omega, hb, by omega⟩
theorem release_says (bond locked of_ freed : U128) :
    tasks_base.release bond locked of_ freed ⦃ r => match r with
      | some b => b.bond.val + of_.val = bond.val + freed.val ∧ b.locked.val + of_.val = locked.val ∧ b.locked.val ≤ b.bond.val ∧ freed.val ≤ of_.val
      | none => of_.val < freed.val ∨ locked.val < of_.val ∨ bond.val < locked.val ⦄ := by
  unfold tasks_base.release
  split
  · simp only [WP.spec_ok]
    exact Or.inl (by scalar_tac)
  rename_i h1
  have h1 : freed.val ≤ of_.val := by scalar_tac
  split
  · simp only [WP.spec_ok]
    exact Or.inr (Or.inl (by scalar_tac))
  rename_i h2
  have h2 : of_.val ≤ locked.val := by scalar_tac
  split
  · simp only [WP.spec_ok]
    exact Or.inr (Or.inr (by scalar_tac))
  rename_i h3
  have h3 : locked.val ≤ bond.val := by scalar_tac
  step as ⟨i, hi⟩
  have hi : i.val = of_.val - freed.val := by scalar_tac
  have le : i.val ≤ bond.val := by omega
  step as ⟨a, ha⟩
  have ha : a.val = bond.val - i.val := by scalar_tac
  step as ⟨b, hb⟩
  have hb : b.val = locked.val - of_.val := by scalar_tac
  exact ⟨by omega, by omega, by omega, h1⟩

/-- One task and one executor, as the contract keeps them. What is paid out of one, no other task or executor has a part in. -/
structure World where
  escrow : U128
  aside : U128
  bond : U128
  locked : U128
  /-- The bills and acts that are open: what is still to pay, and what is locked. -/
  items : List (Nat × Nat)
  /-- What was put up for each question. -/
  asked : List Nat
  /-- All that ever came in, and all that went out. -/
  put : Nat
  paid : Nat
def pays (l : List (Nat × Nat)) : Nat := (l.map Prod.fst).sum
def locks (l : List (Nat × Nat)) : Nat := (l.map Prod.snd).sum

/-- All that any entry can do with money, in any order. -/
inductive Step : World → World → Prop
  | offer {w} (b : U128) (n : Nat) : b.val = w.bond.val + n → Step w { w with bond := b, put := w.put + n }
  | withdraw {w} (b : U128) (n : Nat) : b.val + n = w.bond.val → w.locked.val ≤ b.val → Step w { w with bond := b, paid := w.paid + n }
  | topUp {w} (e a : U128) (n m : Nat) : e.val = w.escrow.val + n → a.val = w.aside.val + m → Step w { w with escrow := e, aside := a, put := w.put + n + m }
  | bill {w pay need o} : tasks_base.take w.escrow w.bond w.locked pay need = ok (some o) →
      Step w { w with escrow := o.pot, locked := o.locked, items := (pay.val, need.val) :: w.items }
  | act {w pay need o} : tasks_base.take w.aside w.bond w.locked pay need = ok (some o) →
      Step w { w with aside := o.pot, locked := o.locked, items := (pay.val, need.val) :: w.items }
  /-- An act is carried out, at once or when it has waited. Its lock stays. -/
  | carry {w l r p k} : w.items = l ++ (p, k) :: r → Step w { w with items := l ++ (0, k) :: r, paid := w.paid + p }
  | question {w} (n : Nat) : Step w { w with asked := n :: w.asked, put := w.put + n }
  | challenge {w l r q} (n : Nat) : w.asked = l ++ q :: r → Step w { w with asked := l ++ (q + n) :: r, put := w.put + n }
  | ends {w l r how fee reward s b} {pay lock : U128} : w.items = l ++ (pay.val, lock.val) :: r → tasks_base.share how pay lock fee reward = ok (some s) →
      tasks_base.release w.bond w.locked lock s.freed = ok (some b) →
      Step w { w with bond := b.bond, locked := b.locked, items := l ++ r, paid := w.paid + s.payee.val + s.back.val + s.owner.val + s.finder.val + s.judges.val }
  | told {w l r q how over x} {fee bond judge : U128} : w.asked = l ++ (fee.val + bond.val) :: r → tasks_base.returns q how over fee bond judge = ok x →
      Step w { w with asked := l ++ r, paid := w.paid + x.fee_back.val + x.fee_paid.val + x.bond_back.val + x.bond_paid.val + x.judges.val }
  | finish {w} (e a : U128) (n m : Nat) : e.val + n = w.escrow.val → a.val + m = w.aside.val → Step w { w with escrow := e, aside := a, paid := w.paid + n + m }
inductive From : World → World → Prop
  | here {a} : From a a
  | next {a b c} : From a b → Step b c → From a c

/-- Nothing is made or lost, and of the bond just so much is locked as the open items say. -/
def Kept (w : World) : Prop :=
  w.put = w.paid + w.escrow.val + w.aside.val + w.bond.val + pays w.items + w.asked.sum ∧ w.locked.val = locks w.items ∧ w.locked.val ≤ w.bond.val
theorem pays_cons (x l) : pays (x :: l) = x.1 + pays l := by simp [pays]
theorem pays_add (l r) : pays (l ++ r) = pays l + pays r := by simp [pays]
theorem locks_cons (x l) : locks (x :: l) = x.2 + locks l := by simp [locks]
theorem locks_add (l r) : locks (l ++ r) = locks l + locks r := by simp [locks]
theorem step_kept {a b} (s : Step a b) (k : Kept a) : Kept b := by
  obtain ⟨k1, k2, k3⟩ := k
  cases s with
  | offer b n h => exact ⟨by simp only; omega, k2, by simp only; omega⟩
  | withdraw b n h g => exact ⟨by simp only; omega, k2, g⟩
  | topUp e a n m h g => exact ⟨by simp only; omega, k2, k3⟩
  | bill h =>
    have h := said (take_says _ _ _ _ _) h
    simp only at h
    exact ⟨by simp only [pays_cons]; omega, by simp only [locks_cons]; omega, h.2.2⟩
  | act h =>
    have h := said (take_says _ _ _ _ _) h
    simp only at h
    exact ⟨by simp only [pays_cons]; omega, by simp only [locks_cons]; omega, h.2.2⟩
  | carry h =>
    rw [h] at k1 k2
    simp only [pays_add, pays_cons, locks_add, locks_cons] at k1 k2
    exact ⟨by simp only [pays_add, pays_cons]; omega, by simp only [locks_add, locks_cons]; omega, k3⟩
  | question n => exact ⟨by simp only [List.sum_cons]; omega, k2, k3⟩
  | challenge n h =>
    rw [h] at k1
    simp only [List.sum_append, List.sum_cons] at k1
    exact ⟨by simp only [List.sum_append, List.sum_cons]; omega, k2, k3⟩
  | ends h e g =>
    have e := said (share_says _ _ _ _ _) e
    have g := said (release_says _ _ _ _) g
    simp only at e g
    obtain ⟨_, e1, e2, _⟩ := e
    obtain ⟨g1, g2, g3, _⟩ := g
    rw [h] at k1 k2
    simp only [pays_add, pays_cons, locks_add, locks_cons] at k1 k2
    exact ⟨by simp only [pays_add]; omega, by simp only [locks_add]; omega, g3⟩
  | told h e =>
    obtain ⟨e1, e2, _⟩ := said (returns_says _ _ _ _ _ _) e
    rw [h] at k1
    simp only [List.sum_append, List.sum_cons] at k1
    exact ⟨by simp only [List.sum_append]; omega, k2, k3⟩
  | finish e a n m h g => exact ⟨by simp only; omega, k2, k3⟩
/-- **It adds up:** after any steps in any order, what came in is what went out and what the rows say that there is, and every open item has a lock of its own within the bond. -/
theorem tasks_keep {a b} (f : From a b) (k : Kept a) : Kept b := by
  induction f with
  | here => exact k
  | next _ s ih => exact step_kept s ih
/-- It begins with nothing. -/
theorem nothing_kept : Kept ⟨0#u128, 0#u128, 0#u128, 0#u128, [], [], 0, 0⟩ := by simp [Kept, pays, locks]

#print axioms passed_says
#print axioms due_says
#print axioms turn_from_says
#print axioms period_says
#print axioms in_beat_says
#print axioms closed_says
#print axioms kept_says
#print axioms beat_after_turn
#print axioms closed_for_good
#print axioms there_to_answer
#print axioms turn_after_beats
#print axioms serves_says
#print axioms seat_order
#print axioms paid_once
#print axioms billed_once
#print axioms act_once
#print axioms line_silent
#print axioms line_wrong
#print axioms line_honest
#print axioms ends_come
#print axioms share_says
#print axioms returns_says
#print axioms take_says
#print axioms release_says
#print axioms tasks_keep
#print axioms nothing_kept
end TasksBaseProof
