import Leaving
/-! How everybody gets what is theirs out of a pool that lets go only so much a day, proved about the Rust itself: `Leaving` is made from `src/lib.rs`. -/
open Aeneas Aeneas.Std Result
namespace LeavingProof

/-- What stands at a place of a list, and 0 where there is nothing. -/
def at_ (l : List U64) (i : Nat) : Nat := (l[i]?.map (·.val)).getD 0
theorem top64 : (core.num.U64.MAX).val = U64.max := by simp [core.num.U64.MAX, U64.rMax, U64.max, U64.numBits]
theorem top128 : (core.num.U128.MAX).val = U128.max := by simp [core.num.U128.MAX, U128.rMax, U128.max, U128.numBits]
theorem most64 : U64.rMax = U64.max := by simp [U64.rMax, U64.max, U64.numBits]
theorem most128 : U128.rMax = U128.max := by simp [U128.rMax, U128.max, U128.numBits]
theorem at_lt {l : List U64} {i} (h : i < l.length) : at_ l i = l[i].val := by simp [at_, h]
theorem at_set (l : List U64) (i j : Nat) (x : U64) (h : i < l.length) : at_ (l.set i x) j = if j = i then x.val else at_ l j := by
  unfold at_; rw [List.getElem?_set]
  by_cases c : i = j
  · subst c; simp [h]
  · simp [c, Ne.symm c]

/-! ## What the Rust says -/
theorem part_says (n o : U64) (h : 0 < o.val) : leaving.part n o ⦃ r => n.val ≤ r.val * o.val ∧ r.val * o.val < n.val + o.val ⦄ := by
  have e := Nat.div_add_mod n.val o.val
  have l := Nat.mod_lt n.val h
  unfold leaving.part
  step as ⟨m, hm⟩
  split
  · rename_i z
    have z : n.val % o.val = 0 := by rw [← hm, z]; rfl
    step as ⟨r, hr⟩
    rw [hr, Nat.mul_comm]; omega
  · rename_i z
    have z : n.val % o.val ≠ 0 := by rw [← hm]; intro c; exact z (UScalar.eq_of_val_eq c)
    have two : 2 ≤ o.val := by
      rcases Nat.lt_or_ge o.val 2 with c | c
      · have : o.val = 1 := by omega
        rw [this, Nat.mod_one] at z; exact absurd rfl z
      · exact c
    have half : n.val / o.val ≤ n.val / 2 := Nat.div_le_div_left two (by decide)
    step as ⟨q, hq⟩
    step as ⟨r, hr⟩
    rw [hr, hq, Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
theorem highest_says (v : alloc.vec.Vec U64) :
    leaving.highest v ⦃ r => (∀ i < v.val.length, at_ v.val i ≤ r.val) ∧ ∀ B, (∀ i < v.val.length, at_ v.val i ≤ B) → r.val ≤ B ⦄ := by
  unfold leaving.highest leaving.highest_loop
  apply loop.spec_decr_nat (measure := fun (p : U64 × Usize) => v.val.length - p.2.val)
    (inv := fun (p : U64 × Usize) => p.2.val ≤ v.val.length ∧ (∀ i < p.2.val, at_ v.val i ≤ p.1.val) ∧ ∀ B, (∀ i < v.val.length, at_ v.val i ≤ B) → p.1.val ≤ B)
  · rintro ⟨t, i⟩ ⟨hi, low, up⟩
    simp only at hi low up
    simp only [leaving.highest_loop.body]
    split
    · rename_i g
      have g : i.val < v.val.length := by scalar_tac
      step as ⟨x, hx⟩
      have ex : at_ v.val i.val = x.val := by rw [at_lt g, hx]
      split
      · step as ⟨j, hj⟩
        refine ⟨by omega, fun k hk => ?_, fun B b => by rw [← ex]; exact b _ g, by omega⟩
        rcases Nat.lt_or_ge k i.val with c | c
        · have := low k c; scalar_tac
        · have : k = i.val := by omega
          rw [this, ex]
      · step as ⟨j, hj⟩
        refine ⟨by omega, fun k hk => ?_, up, by omega⟩
        rcases Nat.lt_or_ge k i.val with c | c
        · exact low k c
        · have : k = i.val := by omega
          rw [this, ex]; scalar_tac
    · rename_i g
      have g : i.val = v.val.length := by scalar_tac
      simp only [WP.spec_ok]; exact ⟨fun k hk => low k (g ▸ hk), up⟩
  · simp

/-- What always holds of a queue: a day has its own place among the last ones, nobody is through who hasn't come, and all that people wait for is in there. -/
structure Sound (q : leaving.Queue) : Prop where
  two : 2 ≤ q.most.val.length
  few : q.most.val.length ≤ 31
  through : q.through.val ≤ q.announced.val
  there : q.announced.val - q.through.val ≤ q.within.val
  seen : q.within.val ≤ at_ q.most.val (q.day.val % q.most.val.length)

theorem waits_says {q : leaving.Queue} (s : Sound q) : leaving.waits q ⦃ r => r.val = q.announced.val - q.through.val ⦄ := by
  have := s.through; have := s.there
  unfold leaving.waits
  step as ⟨x, hx⟩
  have : x.val ≤ U64.max := by scalar_tac
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]; exact hx

/-- How a queue goes on by a day: `p` of it are let out, one part of the most that was in there. -/
structure Next (q r : leaving.Queue) (p top : Nat) : Prop where
  day : r.day.val = q.day.val + 1
  announced : r.announced.val = q.announced.val
  len : r.most.val.length = q.most.val.length
  most : ∀ i, at_ r.most.val i = if i = r.day.val % q.most.val.length then q.within.val else at_ q.most.val i
  least : top ≤ p * (q.most.val.length - 1)
  part : p * (q.most.val.length - 1) < top + (q.most.val.length - 1)
  high : ∀ i < r.most.val.length, at_ r.most.val i ≤ top
  highest : ∀ B, (∀ i < r.most.val.length, at_ r.most.val i ≤ B) → top ≤ B
  through : r.through.val = min (q.through.val + p) q.announced.val
  within : r.within.val + (r.through.val - q.through.val) = q.within.val
  left : r.through.val + r.left.val = q.through.val + p
theorem next_says {q : leaving.Queue} (s : Sound q) (h : q.day.val < U64.max) : leaving.next_day q ⦃ r => Sound r ∧ ∃ p top, Next q r p top ⦄ := by
  obtain ⟨two, few, thr, there, seen⟩ := s
  unfold leaving.next_day
  step as ⟨day, hd⟩
  simp only [lift, bind_tc_ok]
  have el : (UScalar.cast .U64 (alloc.vec.Vec.len q.most)).val = q.most.val.length := by
    rw [UScalar.cast_val_eq]; simp only [alloc.vec.Vec.len_val]; apply Nat.mod_eq_of_lt; scalar_tac
  generalize UScalar.cast .U64 (alloc.vec.Vec.len q.most) = len at el ⊢
  step with waits_says ⟨two, few, thr, there, seen⟩ as ⟨w, hw⟩
  step as ⟨m, hm⟩
  have ml : m.val < q.most.val.length := by rw [hm, el]; exact Nat.mod_lt _ (by omega)
  have ei : (UScalar.cast .Usize m).val = m.val := by
    rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; have := Usize.max_def; scalar_tac
  generalize UScalar.cast .Usize m = i at ei ⊢
  step as ⟨x, back, hx, hb⟩
  subst hb
  have new : (q.most.set i q.within).val = q.most.val.set m.val q.within := by simp [ei]
  generalize q.most.set i q.within = v at new ⊢
  have vl : v.val.length = q.most.val.length := by rw [new, List.length_set]
  step with highest_says as ⟨t, low, up⟩
  step as ⟨d, hd'⟩
  have dv : d.val = q.most.val.length - 1 := by omega
  step with part_says as ⟨p, p1, p2⟩
  rw [dv] at p1 p2
  have most : ∀ j, at_ v.val j = if j = day.val % q.most.val.length then q.within.val else at_ q.most.val j := fun j => by
    rw [new, at_set _ _ _ _ ml, hm, el]
  have wt : q.within.val ≤ t.val := by
    have := low m.val (by omega); rw [most, hm, el, if_pos rfl] at this; exact this
  have g : ∀ goes : U64, goes.val = min w.val p.val → (do
      let i6 ← q.through + UScalar.cast UScalarTy.U128 goes
      let i7 ← q.within - goes
      let i8 ← p - goes
      ok ({ announced := q.announced, through := i6, within := i7, left := i8, day := day, most := v } : leaving.Queue)) ⦃ r => Sound r ∧ ∃ p top, Next q r p top ⦄ := by
    intro goes hg
    have cv : (UScalar.cast UScalarTy.U128 goes).val = goes.val := by simp
    generalize UScalar.cast UScalarTy.U128 goes = c at cv ⊢
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨l, hl⟩
    refine ⟨⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega, ?_⟩, p.val, t.val, ?_⟩
    · simp only; rw [vl, most, if_pos rfl]; omega
    · exact ⟨hd, rfl, vl, most, p1, p2, low, up, by simp only; omega, by simp only; omega, by simp only; omega⟩
  split
  · exact WP.spec_bind (Pₘ := fun r => r = w) (by simp) fun r e => e ▸ g w (by scalar_tac)
  · exact WP.spec_bind (Pₘ := fun r => r = p) (by simp) fun r e => e ▸ g p (by scalar_tac)
theorem quiet_says (len day n : U64) (c : U128) (l1 : 2 ≤ len.val) (l2 : len.val ≤ 31) : leaving.quiet len day n c ⦃ r => Sound r ∧ r.day = day ∧ r.announced = c ∧
    r.through = c ∧ r.within = n ∧ r.most.val.length = len.val ∧ (∀ i < len.val, at_ r.most.val i = n.val) ∧ r.left.val * (len.val - 1) < n.val + (len.val - 1) ⦄ := by
  unfold leaving.quiet leaving.quiet_loop
  apply WP.spec_bind (Pₘ := fun v : alloc.vec.Vec U64 => v.val = List.replicate len.val n)
  · apply loop.spec_decr_nat (measure := fun (p : alloc.vec.Vec U64 × U64) => len.val - p.2.val)
      (inv := fun (p : alloc.vec.Vec U64 × U64) => p.2.val ≤ len.val ∧ p.1.val = List.replicate p.2.val n)
    · rintro ⟨v, i⟩ ⟨hi, hv⟩
      simp only at hi hv
      simp only [leaving.quiet_loop.body]
      split
      · have lv : v.val.length = i.val := by rw [hv, List.length_replicate]
        have room : v.val.length < Usize.max := by have := Usize.max_def; scalar_tac
        step as ⟨w, hw⟩
        step as ⟨j, hj⟩
        exact ⟨by scalar_tac, by rw [hw, hv, hj, List.replicate_succ'], by scalar_tac⟩
      · rename_i g
        have g : i.val = len.val := by scalar_tac
        simp only [WP.spec_ok]; rw [hv, g]
    · simp
  · intro v hv
    step as ⟨d, hd⟩
    step with part_says as ⟨p, p1, p2⟩
    have lv : v.val.length = len.val := by rw [hv, List.length_replicate]
    have al : ∀ i < len.val, at_ v.val i = n.val := fun i h => by rw [at_lt (by omega)]; simp [hv]
    refine ⟨⟨by simp only; omega, by simp only; omega, by simp, by simp, ?_⟩, lv, al, by rw [← hd]; exact p2⟩
    simp only; rw [lv, al _ (Nat.mod_lt _ (by omega))]

/-- Days go by, one after the other. -/
inductive Days : leaving.Queue → leaving.Queue → Prop where
  | none (q) : Days q q
  | next {a b c p top} (h : Days a b) (n : Next b c p top) (s : Sound b) : Days a c
theorem forward_says {q : leaving.Queue} (s : Sound q) (day : U64) (h : q.day.val ≤ day.val) : leaving.forward q day ⦃ r => Sound r ∧ r.day = day ∧ Days q r ⦄ := by
  unfold leaving.forward leaving.forward_loop
  apply WP.spec_bind (Pₘ := fun r : U128 × U128 × U64 × U64 × U64 × alloc.vec.Vec U64 =>
    Sound ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2⟩ ∧ r.2.2.2.2.1 = day ∧ Days q ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2⟩)
  · apply loop.spec_decr_nat (measure := fun (r : leaving.Queue) => day.val - r.day.val) (inv := fun (r : leaving.Queue) => Sound r ∧ r.day.val ≤ day.val ∧ Days q r)
    · rintro r ⟨sr, hr, dr⟩
      simp only [leaving.forward_loop.body]
      split
      · have room : r.day.val < U64.max := by scalar_tac
        step with next_says sr room as ⟨t, st, p, top, n⟩
        have := n.day
        exact ⟨st, by scalar_tac, .next dr n sr, by scalar_tac⟩
      · simp only [WP.spec_ok]
        exact ⟨sr, UScalar.eq_of_val_eq (by scalar_tac), dr⟩
    · exact ⟨s, h, .none q⟩
  · rintro ⟨a, b, c, d, e, f⟩ h
    simpa using h
/-- What `on` gives: the same, or the days one after the other, or, after so many that everybody is through, a queue in which nobody waits. -/
def Later (q r : leaving.Queue) (day : U64) : Prop :=
  (day.val ≤ q.day.val ∧ r = q) ∨ (q.day.val < day.val ∧ r.day = day ∧ Days q r) ∨
  (q.day.val + q.most.val.length ≤ day.val ∧ r.day = day ∧ r.announced = q.announced ∧ r.through = q.announced ∧ r.within.val + (q.announced.val - q.through.val) = q.within.val ∧
    r.most.val.length = q.most.val.length ∧ (∀ i < r.most.val.length, at_ r.most.val i = r.within.val) ∧ r.left.val * (q.most.val.length - 1) < r.within.val + (q.most.val.length - 1))
theorem on_says {q : leaving.Queue} (s : Sound q) (day : U64) : leaving.on q day ⦃ r => Sound r ∧ Later q r day ⦄ := by
  unfold leaving.on
  have two := s.two; have few := s.few; have there := s.there
  have el : (UScalar.cast .U64 (alloc.vec.Vec.len q.most)).val = q.most.val.length := by
    rw [UScalar.cast_val_eq]; simp only [alloc.vec.Vec.len_val]; apply Nat.mod_eq_of_lt; scalar_tac
  step as ⟨len, hl⟩
  rw [← hl] at el
  split
  · simp only [WP.spec_ok]; exact ⟨s, .inl ⟨by scalar_tac, rfl⟩⟩
  · step as ⟨g, hg⟩
    rename_i late
    have hg : g.val = day.val - q.day.val := by scalar_tac
    split
    · step with waits_says s as ⟨w, hw⟩
      step as ⟨n, hn⟩
      step with quiet_says as ⟨r, sr, r1, r2, r3, r4, r5, r6, r7⟩
      refine ⟨sr, .inr (.inr ⟨by scalar_tac, r1, r2, r3, by rw [r4]; omega, by omega, fun i h => by rw [r6 i (by omega), r4], by rw [r4, ← el]; exact r7⟩)⟩
    · step with forward_says s as ⟨r, sr, r1, r2⟩
      exact ⟨sr, .inr (.inl ⟨by scalar_tac, r1, r2⟩)⟩
theorem told {α : Type} {x : Result α} {a : α} {p : α → Prop} (e : x = ok a) (s : WP.spec x p) : p a := by rw [e] at s; simpa using s
theorem bring_says {q : leaving.Queue} (s : Sound q) (n : U64) : leaving.bring q n ⦃ o => ∀ r, o = some r → Sound r ∧ r.announced = q.announced ∧ r.through = q.through ∧
    r.within.val = q.within.val + n.val ∧ r.left = q.left ∧ r.day = q.day ∧ r.most.val.length = q.most.val.length ∧
    ∀ i, at_ q.most.val i ≤ at_ r.most.val i ∧ at_ r.most.val i ≤ max (at_ q.most.val i) r.within.val ⦄ := by
  obtain ⟨two, few, thr, there, seen⟩ := s
  unfold leaving.bring
  step as ⟨room, hr⟩
  · rw [top64]; scalar_tac
  rw [most64] at hr
  split
  · simp
  · step as ⟨w, hw⟩
    have el : (UScalar.cast .U64 (alloc.vec.Vec.len q.most)).val = q.most.val.length := by
      rw [UScalar.cast_val_eq]; simp only [alloc.vec.Vec.len_val]; apply Nat.mod_eq_of_lt; scalar_tac
    simp only [lift, bind_tc_ok]
    generalize UScalar.cast .U64 (alloc.vec.Vec.len q.most) = len at el ⊢
    step as ⟨m, hm⟩
    have ml : m.val < q.most.val.length := by rw [hm, el]; exact Nat.mod_lt _ (by omega)
    have ei : (UScalar.cast .Usize m).val = m.val := by
      rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; have := Usize.max_def; scalar_tac
    generalize UScalar.cast .Usize m = i at ei ⊢
    step as ⟨x, hx⟩
    have ex : at_ q.most.val m.val = x.val := by rw [at_lt ml, hx]; simp [ei]
    split
    · step as ⟨y, back, hy, hb⟩
      subst hb
      have new : (q.most.set i w).val = q.most.val.set m.val w := by simp [ei]
      generalize q.most.set i w = v at new ⊢
      have vl : v.val.length = q.most.val.length := by rw [new, List.length_set]
      have most : ∀ j, at_ v.val j = if j = m.val then w.val else at_ q.most.val j := fun j => by rw [new, at_set _ _ _ _ ml]
      rintro r ⟨⟩
      refine ⟨⟨by simp only; omega, by simp only; omega, thr, by simp only; omega, ?_⟩, rfl, rfl, hw, rfl, rfl, vl, fun j => ?_⟩
      · simp only; rw [vl, ← el, ← hm, most, if_pos rfl]
      · simp only; rw [most]; split
        · rename_i e; rw [e, ex]; scalar_tac
        · exact ⟨Nat.le_refl _, Nat.le_max_left _ _⟩
    · simp only [WP.spec_ok]
      rintro r ⟨⟩
      refine ⟨⟨two, few, thr, by simp only; omega, ?_⟩, rfl, rfl, hw, rfl, rfl, rfl, fun j => ⟨Nat.le_refl _, Nat.le_max_left _ _⟩⟩
      simp only; rw [← el, ← hm, ex]; scalar_tac
theorem take_says {q : leaving.Queue} (s : Sound q) (n : U64) : leaving.take q n ⦃ o => ∀ r, o = some r → Sound r ∧
    n.val + (q.announced.val - q.through.val) ≤ q.within.val ∧ r.within.val = q.within.val - n.val ∧ r = { q with within := r.within } ⦄ := by
  have ⟨two, few, thr, there, seen⟩ := s
  unfold leaving.take
  step with waits_says s as ⟨w, hw⟩
  step as ⟨f, hf⟩
  split
  · simp
  · step as ⟨l, hl⟩
    have : n.val ≤ f.val := by scalar_tac
    rintro r ⟨⟩
    exact ⟨⟨two, few, thr, by simp only; omega, by simp only; omega⟩, by omega, hl, rfl⟩
theorem announce_says {q : leaving.Queue} (s : Sound q) (n : U64) : leaving.announce q n ⦃ o => ∀ r, o = some r → Sound r.1 ∧ r.2 = r.1.announced ∧
    r.1.announced.val = q.announced.val + n.val ∧ q.through.val ≤ r.1.through.val ∧ r.1.within.val ≤ q.within.val ∧
    r.1.through.val + r.1.left.val = q.through.val + q.left.val ∧ r.1.day = q.day ∧ r.1.most = q.most ∧ r.1.announced.val - q.through.val ≤ q.within.val ⦄ := by
  have ⟨two, few, thr, there, seen⟩ := s
  unfold leaving.announce
  step with waits_says s as ⟨w, hw⟩
  step as ⟨f, hf⟩
  split
  · simp
  · simp only [lift, bind_tc_ok]
    have cn : (UScalar.cast UScalarTy.U128 n).val = n.val := by simp
    generalize UScalar.cast UScalarTy.U128 n = N at cn ⊢
    step as ⟨room, hr⟩
    · rw [top128]; scalar_tac
    rw [most128] at hr
    split
    · simp
    · have g : ∀ goes : U64, goes.val = min n.val q.left.val → (do
          let place ← q.announced + N
          let i6 ← q.through + UScalar.cast UScalarTy.U128 goes
          let i7 ← q.within - goes
          let i8 ← q.left - goes
          ok (some (({ q with announced := place, through := i6, within := i7, left := i8 } : leaving.Queue), place))) ⦃ o => ∀ r, o = some r → Sound r.1 ∧ r.2 = r.1.announced ∧
            r.1.announced.val = q.announced.val + n.val ∧ q.through.val ≤ r.1.through.val ∧ r.1.within.val ≤ q.within.val ∧
            r.1.through.val + r.1.left.val = q.through.val + q.left.val ∧ r.1.day = q.day ∧ r.1.most = q.most ∧ r.1.announced.val - q.through.val ≤ q.within.val ⦄ := by
        intro goes hg
        have cv : (UScalar.cast UScalarTy.U128 goes).val = goes.val := by simp
        generalize UScalar.cast UScalarTy.U128 goes = c at cv ⊢
        have : n.val ≤ f.val := by scalar_tac
        step as ⟨p, hp⟩
        step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        step as ⟨l, hl⟩
        rintro r ⟨⟩
        exact ⟨⟨two, few, by simp only; omega, by simp only; omega, by simp only; omega⟩, rfl, by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega, rfl, rfl,
          by simp only; omega⟩
      split
      · exact WP.spec_bind (Pₘ := fun r => r = n) (by simp) fun r e => e ▸ g n (by scalar_tac)
      · exact WP.spec_bind (Pₘ := fun r => r = q.left) (by simp) fun r e => e ▸ g q.left (by scalar_tac)

/-! ## The laws -/
/-- What can happen to it, by anybody: days go by, somebody puts something in, some goes out by another way, somebody wants to leave. -/
inductive Step (a b : leaving.Queue) : Prop where
  | day (d : U64) (h : leaving.on a d = ok b)
  | bring (n : U64) (h : leaving.bring a n = ok (some b))
  | take (n : U64) (h : leaving.take a n = ok (some b))
  | announce (n : U64) (place : U128) (h : leaving.announce a n = ok (some (b, place)))
/-- Any number of such steps, while there was never more than `B` in it. -/
inductive Course (B : Nat) (a : leaving.Queue) : leaving.Queue → Prop where
  | none (w : a.within.val ≤ B) : Course B a a
  | step {b c} (h : Course B a b) (s : Step b c) (w : c.within.val ≤ B) : Course B a c

theorem places {x y L : Nat} (h : x < y) (l : y < x + L) : x % L ≠ y % L := by
  intro e
  have := Nat.sub_mod_eq_zero_of_mod_eq e.symm
  rw [Nat.mod_eq_of_lt (by omega)] at this; omega
/-- How far somebody's place is on the way, who stood in the queue on day `D` when `M` was in there at the most. -/
def Due (e D M L : Nat) (q : leaving.Queue) : Prop :=
  q.most.val.length = L ∧ D ≤ q.day.val ∧ e ≤ q.announced.val ∧
  (e ≤ q.through.val ∨ (q.day.val ≤ D + (L - 1) ∧ M ≤ at_ q.most.val (D % L) ∧ (e - q.through.val) * (L - 1) + (q.day.val - D) * M ≤ M * (L - 1)))
theorem due_done {e D M L q} (h : Due e D M L q) (l : 2 ≤ L) (t : D + (L - 1) ≤ q.day.val) : e ≤ q.through.val := by
  obtain ⟨_, _, _, h | ⟨a, _, c⟩⟩ := h
  · exact h
  · have g : q.day.val - D = L - 1 := by omega
    rw [g, Nat.mul_comm M] at c
    have z : (e - q.through.val) * (L - 1) = 0 := by omega
    rcases Nat.mul_eq_zero.1 z with z | z <;> omega
theorem due_next {e D M L b c p top} (l : 2 ≤ L) (h : Due e D M L b) (n : Next b c p top) : Due e D M L c := by
  have d := n.day; have an := n.announced; have th := n.through
  have len := n.len
  by_cases t : D + (L - 1) ≤ b.day.val
  · have := due_done h l t
    exact ⟨by rw [len, h.1], by have := h.2.1; omega, by have := h.2.2.1; omega, .inl (by have := h.2.2.1; omega)⟩
  obtain ⟨bl, since, ea, h | ⟨_, slot, far⟩⟩ := h
  · exact ⟨by rw [len, bl], by omega, by omega, .inl (by omega)⟩
  · refine ⟨by rw [len, bl], by omega, by omega, ?_⟩
    have keeps : at_ c.most.val (D % L) = at_ b.most.val (D % L) := by
      rw [n.most, if_neg]; rw [bl]; exact places (by omega) (by omega)
    have m1 : M ≤ top := by
      have := n.high (D % L) (by rw [len, bl]; exact Nat.mod_lt _ (by omega)); omega
    have m2 := n.least; rw [bl] at m2
    by_cases f : e ≤ c.through.val
    · exact .inl f
    · refine .inr ⟨by omega, by omega, ?_⟩
      have g : c.day.val - D = (b.day.val - D) + 1 := by omega
      have w : e - b.through.val = (e - c.through.val) + p := by omega
      rw [w, Nat.add_mul] at far
      rw [g, Nat.add_mul, Nat.one_mul]; omega
theorem days_due {e D M L a b} (l : 2 ≤ L) (h : Days a b) (u : Due e D M L a) : Due e D M L b := by
  induction h with
  | none => exact u
  | next _ n _ ih => exact due_next l ih n
theorem step_due {a b} (s : Sound a) (h : Step a b) : Sound b ∧ ∀ {e D M L}, Due e D M L a → Due e D M L b := by
  cases h with
  | day d h =>
    obtain ⟨sb, l⟩ := told h (on_says s d)
    refine ⟨sb, fun {e D M L} u => ?_⟩
    rcases l with ⟨_, l⟩ | ⟨_, _, l⟩ | ⟨g, r1, r2, r3, _, r5, _, _⟩
    · exact l ▸ u
    · exact days_due (u.1 ▸ s.two) l u
    · have := u.2.1; have := u.2.2.1
      exact ⟨by rw [r5, u.1], by rw [r1]; omega, by rw [r2]; omega, .inl (by rw [r3]; omega)⟩
  | bring n h =>
    obtain ⟨sb, r1, r2, _, _, r5, r6, r7⟩ := told h (bring_says s n) b rfl
    refine ⟨sb, fun {e D M L} u => ⟨by rw [r6, u.1], by rw [r5]; exact u.2.1, by rw [r1]; exact u.2.2.1, ?_⟩⟩
    rw [r2, r5]; exact u.2.2.2.imp id fun ⟨x, y, z⟩ => ⟨x, Nat.le_trans y (r7 _).1, z⟩
  | take n h =>
    obtain ⟨sb, _, _, r⟩ := told h (take_says s n) b rfl
    refine ⟨sb, fun {e D M L} u => ?_⟩
    rw [r]; exact u
  | announce n p h =>
    obtain ⟨sb, _, r2, r3, _, _, r6, r7, _⟩ := told h (announce_says s n) (b, p) rfl
    simp only at r2 r3 r6 r7
    refine ⟨sb, fun {e D M L} u => ⟨by rw [r7, u.1], by rw [r6]; exact u.2.1, by have := u.2.2.1; omega, ?_⟩⟩
    rw [r6, r7]
    refine u.2.2.2.imp (by omega) fun ⟨x, y, z⟩ => ⟨x, y, Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _) z⟩
theorem course_due {B a b} (s : Sound a) (h : Course B a b) : Sound b ∧ ∀ {e D M L}, Due e D M L a → Due e D M L b := by
  induction h with
  | none => exact ⟨s, fun h => h⟩
  | step _ t _ ih => have x := step_due ih.1 t; exact ⟨x.1, fun u => x.2 (ih.2 u)⟩

/-- It begins sound, and whoever leaves waits so many days at the most as its makers said. -/
theorem begins {days day within : U64} {q} (h : leaving.begin days day within = ok (some q)) : Sound q ∧ q.most.val.length = days.val + 1 ∧ q.announced.val = 0 := by
  have x : leaving.begin days day within ⦃ o => ∀ q, o = some q → Sound q ∧ q.most.val.length = days.val + 1 ∧ q.announced.val = 0 ⦄ := by
    unfold leaving.begin
    split
    · simp
    · rename_i z
      have z : days.val ≠ 0 := fun c => z (UScalar.eq_of_val_eq c)
      split
      · simp
      · rename_i g
        have g : days.val ≤ 30 := by have : leaving.MAX_DAYS.val = 30 := by simp [leaving.MAX_DAYS]
                                     scalar_tac
        step as ⟨l, hl⟩
        step with quiet_says as ⟨r, sr, _, r2, _, _, r5, _, _⟩
        rintro q ⟨⟩
        exact ⟨sr, by omega, by rw [r2]; rfl⟩
  exact told h x q rfl
/-- **Everybody is through in time.** Whoever stood in the queue is through once as many days went by as were said when it began, whatever anybody did since. -/
theorem everybody_is_through {B : Nat} {a b c : leaving.Queue} {n : U64} {place : U128} (s : Sound a) (h : leaving.announce a n = ok (some (b, place)))
    (r : Course B b c) (t : b.day.val + (b.most.val.length - 1) ≤ c.day.val) : place.val ≤ c.through.val := by
  obtain ⟨sb, r1, r2, r3, _, _, r6, r7, r8⟩ := told h (announce_says s n) (b, place) rfl
  simp only at r1 r2 r3 r6 r7 r8
  have seen := s.seen
  have two := sb.two
  have u : Due place.val b.day.val a.within.val b.most.val.length b := by
    refine ⟨rfl, Nat.le_refl _, by rw [r1], .inr ⟨by omega, by rw [r6, r7]; exact seen, ?_⟩⟩
    rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero, r1]
    exact Nat.mul_le_mul_right _ (by omega)
  exact due_done ((course_due sb r).2 u) two t
/-- **What people wait for stays there.** Nothing that anybody does takes it away. -/
theorem what_is_waited_for_is_there {B : Nat} {a b : leaving.Queue} (s : Sound a) (r : Course B a b) : b.announced.val - b.through.val ≤ b.within.val :=
  (course_due s r).1.there

theorem at_most {p x d : Nat} (h : x * d < p * d + d) : x ≤ p := by
  have : x * d < (p + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; exact h
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right this)
/-- What bounds how much is through, where a day lets out `p` at the most. -/
def Slow (B p S D L : Nat) (q : leaving.Queue) : Prop :=
  q.most.val.length = L ∧ D ≤ q.day.val ∧ q.within.val ≤ B ∧ (∀ i < L, at_ q.most.val i ≤ B) ∧ q.through.val + q.left.val ≤ S + (q.day.val - D) * p
theorem slow_next {B p S D L b c x top} (e : B ≤ p * (L - 1)) (h : Slow B p S D L b) (n : Next b c x top) : Slow B p S D L c := by
  obtain ⟨bl, since, w, all, so⟩ := h
  have d := n.day; have len := n.len; have wi := n.within; have le := n.left
  have all' : ∀ i < L, at_ c.most.val i ≤ B := fun i h => by rw [n.most]; split; exact w; exact all i h
  have t := n.highest B (by rw [len, bl]; exact all')
  have p2 := n.part; rw [bl] at p2
  have := at_most (p := p) (x := x) (d := L - 1) (by omega)
  refine ⟨by rw [len, bl], by omega, by omega, all', ?_⟩
  have g : c.day.val - D = (b.day.val - D) + 1 := by omega
  rw [g, Nat.add_mul, Nat.one_mul]; omega
theorem slow_days {B p S D L a b} (e : B ≤ p * (L - 1)) (h : Slow B p S D L a) (r : Days a b) : Slow B p S D L b := by
  induction r with
  | none => exact h
  | next _ n _ ih => exact slow_next e ih n
theorem slow_step {B p S D L a b} (s : Sound a) (e : B ≤ p * (L - 1)) (h : Slow B p S D L a) (r : Step a b) (w : b.within.val ≤ B) : Slow B p S D L b := by
  have ⟨al, since, _, all, so⟩ := h
  cases r with
  | day d r =>
    obtain ⟨_, l⟩ := told r (on_says s d)
    rcases l with ⟨_, l⟩ | ⟨_, _, l⟩ | ⟨g, r1, r2, r3, r4, r5, r6, r7⟩
    · exact l ▸ h
    · exact slow_days e h l
    · have there := s.there; have thr := s.through; have two := s.two
      rw [al] at r7 g two
      have := at_most (p := p) (x := b.left.val) (d := L - 1) (by omega)
      refine ⟨by rw [r5, al], by rw [r1]; omega, w, fun i hi => by rw [r6 i (by omega)]; exact w, ?_⟩
      obtain ⟨k, hk⟩ : ∃ k, d.val - D = (a.day.val - D) + (L - 1) + 1 + k := ⟨d.val - D - ((a.day.val - D) + (L - 1) + 1), by omega⟩
      rw [r1, hk, r3, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm (L - 1)]; omega
  | bring n r =>
    obtain ⟨_, _, r2, _, r4, r5, r6, r7⟩ := told r (bring_says s n) b rfl
    exact ⟨by rw [r6, al], by rw [r5]; exact since, w, fun i hi => by have := (r7 i).2; have := all i hi; omega, by rw [r2, r4, r5]; exact so⟩
  | take n r =>
    obtain ⟨_, _, _, r⟩ := told r (take_says s n) b rfl
    rw [r]; exact ⟨al, since, w, all, so⟩
  | announce n p r =>
    obtain ⟨_, _, _, _, _, r5, r6, r7, _⟩ := told r (announce_says s n) (b, p) rfl
    simp only at r5 r6 r7
    exact ⟨by rw [r7, al], by rw [r6]; exact since, w, by rw [r7]; exact all, by rw [r5, r6]; exact so⟩
/-- **Only so much a day.** If there was never more than `B` in it, and `p` is one part in `days` of that or more, then no more than `p` got through for each day that went by, and
what was left of the first day's part. That holds whoever asks, and however they came by what they ask with. -/
theorem only_so_much_a_day {B p : Nat} {a b : leaving.Queue} (s : Sound a) (all : ∀ i < a.most.val.length, at_ a.most.val i ≤ B) (e : B ≤ p * (a.most.val.length - 1))
    (r : Course B a b) : b.through.val ≤ a.through.val + a.left.val + (b.day.val - a.day.val) * p := by
  have x : Slow B p (a.through.val + a.left.val) a.day.val a.most.val.length b := by
    induction r with
    | none w => exact ⟨rfl, Nat.le_refl _, w, all, by omega⟩
    | step h t w ih => exact slow_step (course_due s h).1 e ih t w
  have := x.2.2.2.2; omega

/-- How many shares these are together, of the first `n`. -/
def sum (l : List leaving.Kept) (n : Nat) : Nat := ((l.take n).map (·.amount.val)).sum
theorem sum_next {l : List leaving.Kept} {n : Nat} (h : n < l.length) : sum l (n + 1) = sum l n + l[n].amount.val := by
  unfold sum; rw [List.take_succ_eq_append_getElem h, List.map_append, List.sum_append]; simp
theorem sum_le (l : List leaving.Kept) (n : Nat) : sum l n ≤ n * U64.max := by
  unfold sum
  have : ∀ l : List leaving.Kept, (l.map (·.amount.val)).sum ≤ l.length * U64.max := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => have : a.amount.val ≤ U64.max := by scalar_tac
                     simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  exact Nat.le_trans (this _) (Nat.mul_le_mul_right _ (by simp))
/-- **Who may stop it.** Each of these shares counted by then, and together they are at least one part in so many of all there are. -/
theorem who_may_stop_it {kept : Slice leaving.Kept} {now shares one_in : U64} (h : leaving.may_stop kept now shares one_in = ok true) :
    (∀ k ∈ kept.val, k.from.val ≤ now.val) ∧ 0 < sum kept.val kept.val.length ∧ shares.val ≤ sum kept.val kept.val.length * one_in.val := by
  have x : leaving.may_stop kept now shares one_in ⦃ r => r = true → (∀ k ∈ kept.val, k.from.val ≤ now.val) ∧ 0 < sum kept.val kept.val.length ∧
      shares.val ≤ sum kept.val kept.val.length * one_in.val ⦄ := by
    unfold leaving.may_stop leaving.may_stop_loop
    apply loop.spec_decr_nat (measure := fun (p : U128 × Usize) => kept.val.length - p.2.val)
      (inv := fun (p : U128 × Usize) => p.2.val ≤ kept.val.length ∧ p.1.val = sum kept.val p.2.val ∧ ∀ i, (l : i < kept.val.length) → i < p.2.val → kept.val[i].from.val ≤ now.val)
    · rintro ⟨t, i⟩ ⟨hi, ht, hf⟩
      simp only at hi ht hf
      simp only [leaving.may_stop_loop.body]
      split
      · rename_i g
        have g : i.val < kept.val.length := by scalar_tac
        step as ⟨k, hk⟩
        split
        · simp
        · have cv : (UScalar.cast UScalarTy.U128 k.amount).val = k.amount.val := by simp
          simp only [lift, bind_tc_ok]
          generalize UScalar.cast UScalarTy.U128 k.amount = c at cv ⊢
          have ek : kept.val[i.val].amount.val = k.amount.val := by rw [hk]
          have long : kept.val.length ≤ U64.max := by have : kept.val.length ≤ Usize.max := by scalar_tac
                                                      have := Usize.max_def
                                                      have b : Usize.numBits ≤ 64 := by rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, UScalarTy.numBits, e]
                                                      have : 2 ^ Usize.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) b
                                                      simp [U64.max, U64.numBits]; omega
          have few : t.val + c.val ≤ U128.max := by
            have := sum_le kept.val (i.val + 1)
            rw [sum_next g, ek] at this
            have : (i.val + 1) * U64.max ≤ (U64.max + 1) * U64.max := Nat.mul_le_mul_right _ (by omega)
            have : (U64.max + 1) * U64.max ≤ U128.max := by simp [U64.max, U128.max, U64.numBits, U128.numBits]
            omega
          step as ⟨t', ht'⟩
          step as ⟨j, hj⟩
          refine ⟨by omega, by rw [hj, sum_next g, ← hk]; omega, fun n l m => ?_, by omega⟩
          rcases Nat.lt_or_ge n i.val with c | c
          · exact hf n l c
          · have : n = i.val := by omega
            subst this; rw [← hk]; scalar_tac
      · rename_i g
        have g : i.val = kept.val.length := by scalar_tac
        split
        · split
          · step with part_says as ⟨p, p1, p2⟩
            step as ⟨w, hw⟩
            have cv : w.val = p.val := by rw [hw]; simp
            simp only [WP.spec_ok, decide_eq_true_eq]
            intro c
            have c : p.val ≤ t.val := by scalar_tac
            rw [g] at ht hf
            refine ⟨fun k m => ?_, ?_, ?_⟩
            · obtain ⟨n, l, e⟩ := List.getElem_of_mem m; rw [← e]; exact hf n l l
            · rcases Nat.eq_zero_or_pos p.val with z | z
              · rw [z] at p1; scalar_tac
              · omega
            · rw [← ht]; exact Nat.le_trans p1 (Nat.mul_le_mul_right _ c)
          · simp
        · simp
    · simp [sum]
  exact told h x rfl

/-- **It always answers.** No queue that began as it should can get stuck, whatever is asked. -/
theorem it_always_answers {a : leaving.Queue} (s : Sound a) (n : U64) :
    (∃ q, leaving.on a n = ok q) ∧ (∃ q, leaving.bring a n = ok q) ∧ (∃ q, leaving.take a n = ok q) ∧ ∃ q, leaving.announce a n = ok q := by
  have ends : ∀ {α : Type} {x : Result α} {p : α → Prop}, WP.spec x p → ∃ y, x = ok y := fun {α x p} h => by cases x <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]
  exact ⟨ends (on_says s n), ends (bring_says s n), ends (take_says s n), ends (announce_says s n)⟩

#print axioms everybody_is_through
#print axioms only_so_much_a_day
#print axioms what_is_waited_for_is_there
#print axioms who_may_stop_it
#print axioms begins
#print axioms it_always_answers
end LeavingProof
