import Mandate
import Mandates
/-! The base of every pool keeps its one promise, as Rust, **for any terms that anybody submits**: nothing is assumed about them. -/
open Aeneas Aeneas.Std Result
namespace PoolProof
open Pools (Fair worth one part)
theorem returns {α : Type} {x : Result α} {p : α → Prop} (h : WP.spec x p) : ∃ y, x = ok y ∧ p y := by
  cases x <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]
theorem told {α : Type} {x : Result α} {a : α} {p : α → Prop} (e : x = ok a) (s : WP.spec x p) : p a := by
  rw [e] at s; simpa using s
/-- If a chain of steps ended well, the first step did. -/
theorem first {α β : Type} {x : Result α} {f : α → Result β} {y : β} (h : (do let a ← x; f a) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis _ _ => simp at h
  | div => simp at h
theorem ok_inj {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h
theorem mul_ok {x y z : U128} (e : x * y = ok z) : z.val = x.val * y.val := by
  have := UScalar.mul_equiv x y
  have e' : UScalar.mul x y = ok z := e
  first | (rw [e] at this; exact this.2.1) | (rw [e'] at this; exact this.2.1) | (simp_all; done) | (rw [e] at this; simp at this; omega)
theorem add_ok {x y z : U64} (e : x + y = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  have e' : UScalar.add x y = ok z := e
  first | (rw [e] at this; exact this.2.1) | (rw [e'] at this; exact this.2.1) | (simp_all; done) | (rw [e] at this; simp at this; omega)
theorem go {α β : Type} {x : Result α} {a : α} (e : x = ok a) (f : α → Result β) : (do let b ← x; f b) = f a := by rw [e]; simp
theorem add_ok128 {x y z : U128} (e : x + y = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  have e' : UScalar.add x y = ok z := e
  first | (rw [e] at this; exact this.2.1) | (rw [e'] at this; exact this.2.1) | (simp_all; done) | (rw [e] at this; simp at this; omega)
theorem deref_val (v : alloc.vec.Vec U64) : (alloc.vec.Vec.deref v).val = v.val := by
  first | rfl | simp [alloc.vec.Vec.deref] | (simp [alloc.vec.Vec.deref, Slice.val, alloc.vec.Vec.val])
/-- How much of asset `i`. -/
def at_ (l : List U64) (i : Nat) : Nat := match l[i]? with | some x => x.val | none => 0
theorem at_lt {l : List U64} {i} (h : i < l.length) : at_ l i = l[i].val := by simp [at_, List.getElem?_eq_getElem h]
theorem at_ge {l : List U64} {i} (h : l.length ≤ i) : at_ l i = 0 := by simp [at_, List.getElem?_eq_none h]
theorem at_push (l : List U64) (x : U64) (i) : at_ (l ++ [x]) i = if i < l.length then at_ l i else if i = l.length then x.val else 0 := by
  unfold at_; rcases Nat.lt_trichotomy i l.length with h | h | h
  · simp [List.getElem?_append_left h, h]
  · subst h; simp
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [show ¬ i < l.length by omega, show ¬ i = l.length by omega]
def say (p : mandate.Pool) : Pools.Pool := ⟨at_ p.has.val, p.shares.val⟩
/-- What "not worth less" means. A mandate has its own law, `strategy_costs`. -/
def means : mandate.Kind → Pools.Kind
  | .Each => Pools.each
  | .List l => Pools.listed (at_ l.val) l.val.length
  | .Product => Pools.product
  | .Mandate _ _ => Pools.silent
def Trades (l : alloc.vec.Vec U64) (risk : U64) (p q : mandate.Pool) : Prop :=
  Pools.Trade (at_ l.val) l.val.length risk.val (say p) p.lost.val (say q) q.lost.val
theorem top128 : (core.num.U128.MAX).val = U128.max := by simp [core.num.U128.MAX, U128.rMax, U128.max, U128.numBits]
theorem top64 : (core.num.U64.MAX).val = U64.max := by simp [core.num.U64.MAX, U64.rMax, U64.max, U64.numBits]
theorem rmax128 : U128.rMax = U128.max := by simp [U128.rMax, U128.max, U128.numBits]
theorem square : U64.max * U64.max ≤ U128.max := by simp [U64.max, U128.max, U64.numBits, U128.numBits]
theorem mul_fits (x y : U64) : x.val * y.val ≤ U128.max := Nat.le_trans (Nat.mul_le_mul (by scalar_tac) (by scalar_tac)) square

/-! ## Arithmetic -/
theorem half_says : mandate.HALF ⦃ h => h.val = 2 ^ 64 ⦄ := by
  unfold mandate.HALF
  step as ⟨h, h1, h2⟩
  simp [h1, U128.size, U128.numBits]
theorem wide_says (a : U128) (m : U64) : mandate.wide a m ⦃ h l => h.val * 2 ^ 64 + l.val = a.val * m.val ∧ l.val < 2 ^ 64 ⦄ := by
  have am : a.val < 2 ^ 128 := by have := a.hBounds; simpa [U128.numBits] using this
  have mm : m.val < 2 ^ 64 := by have := m.hBounds; simpa [U64.numBits] using this
  have big : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]
  unfold mandate.wide
  step with half_says as ⟨h, hh⟩
  step as ⟨r, hr⟩
  step as ⟨m1, hm1⟩
  have hm1 : m1.val = m.val := by rw [hm1]; simp
  have rl : r.val < 2 ^ 64 := by rw [hr, hh]; exact Nat.mod_lt _ (by decide)
  have p1 : r.val * m.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨low, hlow⟩
  step as ⟨q, hq⟩
  have ql : q.val < 2 ^ 64 := by rw [hq, hh]; exact Nat.div_lt_of_lt_mul (by omega)
  have p2 : q.val * m.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨m2, hm2⟩
  have hm2 : m2.val = m.val := by rw [hm2]; simp
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  have vl : v.val ≤ low.val := by rw [hv]; exact Nat.div_le_self _ _
  have vl2 : v.val < 2 ^ 64 := by
    rw [hv, hh]; apply Nat.div_lt_of_lt_mul; rw [hlow, hm1]; omega
  step as ⟨up, hup⟩
  step as ⟨lo, hlo⟩
  rw [hup, hu, hv, hlo, hh, hlow, hm1, hm2]
  refine ⟨?_, Nat.mod_lt _ (by decide)⟩
  have d := Nat.div_add_mod (r.val * m.val) (2 ^ 64)
  have e := Nat.div_add_mod a.val (2 ^ 64)
  rw [hq, hr, hh] at *
  generalize a.val / 2 ^ 64 = x at *
  generalize a.val % 2 ^ 64 = y at *
  rw [← e, Nat.add_mul, Nat.add_mul, Nat.mul_assoc (2 ^ 64) x]
  omega
theorem at_most_says (a : U128) (m : U64) (b : U128) (n : U64) : mandate.at_most a m b n ⦃ v => v = true ↔ a.val * m.val ≤ b.val * n.val ⦄ := by
  unfold mandate.at_most
  step with wide_says as ⟨u, e1, l1⟩
  step with wide_says as ⟨v, e2, l2⟩
  obtain ⟨h, l⟩ := u
  obtain ⟨h', l'⟩ := v
  simp only at e1 l1 e2 l2
  rw [← e1, ← e2]
  show (if h < h' then ok true else if h = h' then ok (decide (l ≤ l')) else ok false) ⦃ _ ⦄
  split
  · simp only [WP.spec_ok, true_iff]; scalar_tac
  · split
    · simp only [WP.spec_ok, decide_eq_true_eq]; rename_i e; subst e; scalar_tac
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      rename_i n1 n2
      have : h.val ≠ h'.val := fun x => n2 (UScalar.eq_of_val_eq x)
      scalar_tac

/-! ## The loops -/
theorem worth_says (list has : Slice U64) : mandate.worth list has ⦃ o => ∀ w, o = some w → list.val.length = has.val.length ∧ w.val = worth (at_ list.val) (at_ has.val) list.val.length ⦄ := by
  unfold mandate.worth
  simp only
  split
  · simp
  rename_i same
  have same : list.val.length = has.val.length := by scalar_tac
  unfold mandate.worth_loop
  apply loop.spec_decr_nat (measure := fun (s : U128 × Usize) => has.val.length - s.2.val)
    (inv := fun (s : U128 × Usize) => s.2.val ≤ has.val.length ∧ s.1.val = worth (at_ list.val) (at_ has.val) s.2.val)
  · rintro ⟨sum, i⟩ ⟨hi, hs⟩
    simp only at hi hs
    simp only [mandate.worth_loop.body]
    split
    · rename_i hlt
      have hl : i.val < has.val.length := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨x', hx'⟩
      step as ⟨y, hy⟩
      step as ⟨y', hy'⟩
      have ex : x'.val = x.val := by rw [hx']; simp
      have ey : y'.val = y.val := by rw [hy']; simp
      have := mul_fits x y
      step as ⟨one, h1⟩
      have s0 : sum.val ≤ (core.num.U128.MAX).val := by rw [top128]; scalar_tac
      step as ⟨room, hr⟩
      have hr : room.val = U128.max - sum.val := by rw [hr]; simp only [rmax128, top128]
      split
      · simp
      · step as ⟨s1, hs1⟩
        step as ⟨j, hj⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hj, worth, ← hs, hs1, h1, ex, ey, at_lt (by omega), at_lt hl, hx, hy]
    · have e : i.val = has.val.length := by scalar_tac
      simp only [WP.spec_ok, Option.some.injEq]
      rintro w rfl
      exact ⟨same, by rw [hs, e, same]⟩
  · simp [worth]
theorem all_parts_says (a b : mandate.Pool) : mandate.all_parts a b ⦃ v => v = true → ∀ i, b.shares.val * at_ a.has.val i ≤ a.shares.val * at_ b.has.val i ⦄ := by
  unfold mandate.all_parts
  simp only
  split
  · simp
  rename_i same
  have same : a.has.val.length = b.has.val.length := by scalar_tac
  unfold mandate.all_parts_loop
  apply loop.spec_decr_nat (measure := fun (s : Usize) => a.has.val.length - s.val)
    (inv := fun (s : Usize) => s.val ≤ a.has.val.length ∧ ∀ i < s.val, b.shares.val * at_ a.has.val i ≤ a.shares.val * at_ b.has.val i)
  · rintro i ⟨hi, h⟩
    simp only [mandate.all_parts_loop.body]
    split
    · rename_i hlt
      have hl : i.val < a.has.val.length := by scalar_tac
      step as ⟨s, hs⟩
      step as ⟨x, hx⟩
      step as ⟨x', hx'⟩
      have es : s.val = b.shares.val := by rw [hs]; simp
      have ex : x'.val = x.val := by rw [hx']; simp
      have := mul_fits b.shares x
      step as ⟨l, hl1⟩
      step as ⟨t, ht⟩
      step as ⟨y, hy⟩
      step as ⟨y', hy'⟩
      have et : t.val = a.shares.val := by rw [ht]; simp
      have ey : y'.val = y.val := by rw [hy']; simp
      have := mul_fits a.shares y
      step as ⟨r, hr⟩
      split
      · simp
      · rename_i le
        have le : l.val ≤ r.val := by scalar_tac
        step as ⟨j, hj⟩
        refine ⟨by omega, fun k hk => ?_, by omega⟩
        by_cases e : k = i.val
        · subst e; rw [at_lt hl, at_lt (by omega), ← hx, ← hy]; rw [hl1, hr, es, ex, et, ey] at le; exact le
        · exact h k (by omega)
    · have e : i.val = a.has.val.length := by scalar_tac
      simp only [WP.spec_ok, forall_const]
      intro k
      by_cases hk : k < i.val
      · exact h k hk
      · rw [at_ge (by omega)]; simp
  · simp
theorem after_says (has puts gets keeper : Slice U64) : mandate.after has puts gets keeper ⦃ o => ∀ out, o = some out →
    ∀ i, at_ out.val i + at_ gets.val i + at_ keeper.val i = at_ has.val i + at_ puts.val i ⦄ := by
  unfold mandate.after
  simp only
  split; · simp
  split; · simp
  split; · simp
  rename_i s1 s2 s3
  have s1 : puts.val.length = has.val.length := by scalar_tac
  have s2 : gets.val.length = has.val.length := by scalar_tac
  have s3 : keeper.val.length = has.val.length := by scalar_tac
  unfold mandate.after_loop
  apply loop.spec_decr_nat (measure := fun (s : alloc.vec.Vec U64 × Usize) => has.val.length - s.2.val)
    (inv := fun (s : alloc.vec.Vec U64 × Usize) => s.2.val ≤ has.val.length ∧ s.1.val.length = s.2.val ∧
      ∀ i < s.2.val, at_ s.1.val i + at_ gets.val i + at_ keeper.val i = at_ has.val i + at_ puts.val i)
  · rintro ⟨out, i⟩ ⟨hi, len, h⟩
    simp only at hi len h
    simp only [mandate.after_loop.body]
    have fits := has.property
    split
    · rename_i hlt
      have hl : i.val < has.val.length := by scalar_tac
      step as ⟨a, ha⟩
      step as ⟨a', ha'⟩
      step as ⟨b, hb⟩
      step as ⟨b', hb'⟩
      have ea : a'.val = a.val := by rw [ha']; simp
      have eb : b'.val = b.val := by rw [hb']; simp
      step as ⟨more, hm⟩
      step as ⟨c, hc⟩
      step as ⟨c', hc'⟩
      step as ⟨d, hd⟩
      step as ⟨d', hd'⟩
      have ec : c'.val = c.val := by rw [hc']; simp
      have ed : d'.val = d.val := by rw [hd']; simp
      step as ⟨less, hless⟩
      split
      · simp
      · rename_i le
        have le : less.val ≤ more.val := by scalar_tac
        step as ⟨x, hx⟩
        step as ⟨top, htop⟩
        have etop : top.val = U64.max := by rw [htop, U64.cast_U128_val_eq, top64]
        split
        · simp
        · rename_i le2
          have le2 : x.val ≤ U64.max := by scalar_tac
          step as ⟨y, hy⟩
          have ey : y.val = x.val := by rw [hy]; simp; scalar_tac
          step as ⟨o, ho⟩
          step as ⟨j, hj⟩
          refine ⟨by omega, by rw [ho, List.length_append, len, hj]; rfl, fun k hk => ?_, by omega⟩
          rw [ho, at_push]
          by_cases e : k = i.val
          · subst e
            rw [at_lt (l := gets.val) (by omega), at_lt (l := keeper.val) (by omega), at_lt hl, at_lt (l := puts.val) (by omega), ← ha, ← hb, ← hc, ← hd]
            simp only [len, Nat.lt_irrefl, ite_true, ite_false]
            omega
          · rw [len]; simp only [show k < i.val by omega, ite_true]; exact h k (by omega)
    · have e : i.val = has.val.length := by scalar_tac
      simp only [WP.spec_ok, Option.some.injEq]
      rintro w rfl k
      by_cases hk : k < i.val
      · exact h k hk
      · rw [at_ge (by omega), at_ge (by omega), at_ge (by omega), at_ge (by omega), at_ge (by omega)]
  · simp

/-! ## The one line -/
theorem fair_says (k : mandate.Kind) (a b : mandate.Pool) : mandate.fair k a b ⦃ v => v = true → Fair (means k) (say a) (say b) ⦄ := by
  unfold mandate.fair
  split
  · rename_i z; simp only [WP.spec_ok, forall_const]; exact Or.inl (by simp [say, z])
  step with all_parts_says as ⟨v, hv⟩
  split
  · rename_i t; simp only [WP.spec_ok, forall_const]
    exact Or.inr ((means k).up fun i => hv t i)
  cases k with
  | Each => simp
  | Mandate l x => simp
  | List l =>
    simp only
    step with worth_says as ⟨o, ho⟩
    split
    · simp
    · rename_i x
      obtain ⟨n1, w1⟩ := ho x rfl
      step with worth_says as ⟨o2, ho2⟩
      split
      · simp
      · rename_i y
        obtain ⟨n2, w2⟩ := ho2 y rfl
        apply WP.spec_mono (at_most_says x b.shares y a.shares)
        intro r hr ht
        have := hr.mp ht
        right; show worth _ _ _ ≤ worth _ _ _
        rw [Pools.worth_times, Pools.worth_times]
        rw [w1, w2] at this
        simp only [deref_val] at this
        rw [Nat.mul_comm, Nat.mul_comm (worth _ (at_ b.has.val) _)] at this
        exact this
  | Product =>
    simp only
    split
    · rename_i es
      split
      · rename_i l1
        split
        · rename_i l2
          have l1 : a.has.val.length = 2 := by scalar_tac
          have l2 : b.has.val.length = 2 := by scalar_tac
          step as ⟨x, hx⟩
          step as ⟨x', hx'⟩
          step as ⟨y, hy⟩
          step as ⟨y', hy'⟩
          have := mul_fits x y
          step as ⟨p, hp⟩
          step as ⟨z, hz⟩
          step as ⟨z', hz'⟩
          step as ⟨u, hu⟩
          step as ⟨u', hu'⟩
          have := mul_fits z u
          step as ⟨q, hq⟩
          intro le
          have le : p.val ≤ q.val := by scalar_tac
          right
          have e : (say a).shares = (say b).shares := by simp [say, es]
          rw [e]
          rcases Nat.eq_zero_or_pos (say b).shares with s0 | s0
          · show _ * _ ≤ _ * _; simp [Pools.times, s0]
          apply (Pools.product.size s0).mpr
          show at_ a.has.val 0 * at_ a.has.val 1 ≤ at_ b.has.val 0 * at_ b.has.val 1
          rw [at_lt (by omega), at_lt (by omega), at_lt (by omega), at_lt (by omega)]
          simp_all
        · simp
      · simp
    · simp

/-- What a mandate lets through: nothing worth less but what's written down as lost, and never more than may be lost. -/
theorem traded_says {l : alloc.vec.Vec U64} {risk : U64} {a b c : mandate.Pool} (h : mandate.traded (alloc.vec.Vec.deref l) risk a b = ok (some c)) (e : b.lost = a.lost) :
    c.has = b.has ∧ c.shares = b.shares ∧ Trades l risk a c := by
  unfold mandate.traded at h
  split at h
  · simp at h
  rename_i same
  have same : a.shares = b.shares := UScalar.eq_of_val_eq (by simpa using same)
  try simp only at h
  obtain ⟨o, eo, h⟩ := first h
  have ho := told eo (worth_says _ _)
  cases o with
  | none => simp at h
  | some x =>
  obtain ⟨_, hx⟩ := ho x rfl
  try simp only at h
  obtain ⟨o, eo, h⟩ := first h
  have ho := told eo (worth_says _ _)
  cases o with
  | none => simp at h
  | some y =>
  obtain ⟨_, hy⟩ := ho y rfl
  simp only [deref_val] at hx hy h
  obtain ⟨i, e1, h⟩ := first h
  have h1 : i.val = b.lost.val := by have := ok_inj e1; rw [← this]; simp
  obtain ⟨_, _, h⟩ := first h
  split at h; · simp at h
  obtain ⟨i2, e2, h⟩ := first h
  have h2 : i2.val = b.lost.val := by have := ok_inj e2; rw [← this]; simp
  obtain ⟨most, e3, h⟩ := first h
  have h3 := add_ok128 e3
  obtain ⟨lost, e4, h⟩ := first h
  have h4 : lost.val = most.val - y.val := by
    split at e4
    · rename_i gt
      exact (told e4 (U128.sub_spec (x := most) (y := y) (by scalar_tac))).1
    · rename_i le
      have := ok_inj e4; rw [← this]; simp; scalar_tac
  obtain ⟨top, e5, h⟩ := first h
  have h5 : top.val = U64.max := by have := ok_inj e5; rw [← this, U64.cast_U128_val_eq, top64]
  split at h; · simp at h
  rename_i c1
  have c1 : lost.val ≤ U64.max := by scalar_tac
  obtain ⟨i4, e6, h⟩ := first h
  have h6 : i4.val = risk.val := by have := ok_inj e6; rw [← this]; simp
  obtain ⟨i5, e7, h⟩ := first h
  have h7 : i5.val = b.shares.val := by have := ok_inj e7; rw [← this]; simp
  obtain ⟨i6, e8, h⟩ := first h
  have h8 : i6.val = risk.val * b.shares.val := by rw [← h6, ← h7]; exact mul_ok e8
  split at h; · simp at h
  rename_i c2
  have c2 : lost.val ≤ i6.val := by scalar_tac
  obtain ⟨i7, e9, h⟩ := first h
  have h9 : i7.val = lost.val := by have := ok_inj e9; rw [← this]; simp; scalar_tac
  have h := ok_inj h
  simp only [Option.some.injEq] at h; subst h
  refine ⟨rfl, rfl, by simp only [say, same], ?_, ?_⟩
  · simp only [say]; rw [← hx, ← hy, h9, h4, h3, h2, e]; omega
  · simp only [say]; rw [h9, same, ← h8]; exact c2

/-- **Whatever terms somebody submitted: if a step is carried out, no share is worth less, and what moved is exactly what was answered.** -/
theorem step_says {T : Type} (inst : mandate.Terms T) (terms : T) {k u day p ask q ans} (h : mandate.step inst k u day terms p ask = ok (some (q, ans))) :
    day.val < u.val ∧ Fair (means k) (say p) (say q) ∧ (∀ l risk, k = .Mandate l risk → Trades l risk p q) ∧ q.shares.val + ask.burns.val = p.shares.val + ans.shares.val ∧
    (∀ i, at_ q.has.val i + at_ ans.gets.val i + at_ ans.keeper.val i = at_ p.has.val i + at_ ask.puts.val i) ∧ mandate.covered k ask = ok true := by
  unfold mandate.step at h
  split at h
  · simp at h
  rename_i early
  have early : day.val < u.val := by scalar_tac
  obtain ⟨b, c, h⟩ := first h
  cases b with
  | false => simp at h
  | true =>
  simp only [ite_true] at h
  obtain ⟨o, _, h⟩ := first h
  cases o with
  | none => simp at h
  | some a =>
  try simp only at h
  split at h
  · simp at h
  rename_i b1
  have b1 : ask.burns.val ≤ p.shares.val := by scalar_tac
  obtain ⟨i, ei, h⟩ := first h
  have hi := (told ei (U64.sub_spec (x := p.shares) (y := ask.burns) b1)).1
  obtain ⟨j, _, h⟩ := first h
  split at h
  · simp at h
  obtain ⟨s, es, h⟩ := first h
  have hs := add_ok es
  try simp only at h
  obtain ⟨o, eo, h⟩ := first h
  have ho := told eo (after_says _ _ _ _)
  cases o with
  | none => simp at h
  | some has =>
  try simp only at h
  have usual : (do let v ← mandate.fair k p { p with has := has, shares := s }; if v then ok (some (({ p with has := has, shares := s } : mandate.Pool), a)) else ok none) = ok (some (q, ans)) →
      (∀ l risk, k ≠ .Mandate l risk) → day.val < u.val ∧ Fair (means k) (say p) (say q) ∧ (∀ l risk, k = .Mandate l risk → Trades l risk p q) ∧
      q.shares.val + ask.burns.val = p.shares.val + ans.shares.val ∧
      (∀ i, at_ q.has.val i + at_ ans.gets.val i + at_ ans.keeper.val i = at_ p.has.val i + at_ ask.puts.val i) ∧ mandate.covered k ask = ok true := by
    intro h no
    obtain ⟨v, ev, h⟩ := first h
    have hv := told ev (fair_says _ _ _)
    cases v with
    | false => simp at h
    | true =>
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨early, hv rfl, fun l x z => absurd z (no l x), by simp only; omega, fun i => ?_, c⟩
    have := ho has rfl i
    simpa [deref_val] using this
  cases k with
  | Each => exact usual h (by simp)
  | List l => exact usual h (by simp)
  | Product => exact usual h (by simp)
  | Mandate l risk =>
    try simp only at h
    obtain ⟨o, eo, h⟩ := first h
    cases o with
    | none => simp at h
    | some n =>
    have ht := traded_says eo rfl
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨early, Or.inr trivial, fun l' x z => ?_, by rw [ht.2.1]; simp only; omega, fun i => ?_, c⟩
    · cases z; exact ht.2.2
    · have := ho has rfl i
      rw [ht.1]; simpa [deref_val] using this

/-! ## The ways out: no terms are asked -/
/-- **The part of everything, always.** It answers in every state, for everybody with that many shares, and gives the exact part, rounded down. -/
theorem leave_says (p : mandate.Pool) (m : U64) (h : m.val ≤ p.shares.val) (h0 : 0 < p.shares.val) :
    ∃ q out, mandate.leave p m = ok (some (q, out)) ∧ say q = Pools.leave (say p) m.val ∧ (∀ i, at_ out.val i = part (say p) m.val i) ∧
      q.lost.val = p.lost.val - m.val * p.lost.val / p.shares.val := by
  have key : mandate.leave_loop p.has p.shares m (alloc.vec.Vec.new U64) (alloc.vec.Vec.new U64) 0#usize ⦃ left out =>
      ∀ i, at_ out.val i = part (say p) m.val i ∧ at_ left.val i = at_ p.has.val i - part (say p) m.val i ⦄ := by
    unfold mandate.leave_loop
    apply loop.spec_decr_nat (measure := fun (s : alloc.vec.Vec U64 × alloc.vec.Vec U64 × Usize) => p.has.val.length - s.2.2.val)
      (inv := fun (s : alloc.vec.Vec U64 × alloc.vec.Vec U64 × Usize) => s.2.2.val ≤ p.has.val.length ∧ s.1.val.length = s.2.2.val ∧ s.2.1.val.length = s.2.2.val ∧
        ∀ i < s.2.2.val, at_ s.2.1.val i = part (say p) m.val i ∧ at_ s.1.val i = at_ p.has.val i - part (say p) m.val i)
    · rintro ⟨left, out, i⟩ ⟨hi, len1, len2, inv⟩
      simp only at hi len1 len2 inv
      simp only [mandate.leave_loop.body]
      have fits := p.has.property
      split
      · rename_i hlt
        have hl : i.val < p.has.val.length := by scalar_tac
        step as ⟨a, ha⟩
        step as ⟨x, hx⟩
        step as ⟨b, hb⟩
        have ea : a.val = m.val := by rw [ha]; simp
        have eb : b.val = x.val := by rw [hb]; simp
        have := mul_fits m x
        step as ⟨c, hc⟩
        step as ⟨d, hd⟩
        have ed : d.val = p.shares.val := by rw [hd]; simp
        step as ⟨e, he⟩
        have ee : e.val = m.val * x.val / p.shares.val := by rw [he, hc, ea, eb, ed]
        have le : e.val ≤ x.val := by rw [ee]; exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ h)
        step as ⟨f, hf⟩
        have ef : f.val = e.val := by rw [hf]; simp; scalar_tac
        step as ⟨g, hg⟩
        step as ⟨l1, hl1⟩
        step as ⟨o1, ho1⟩
        step as ⟨j, hj⟩
        have pe : part (say p) m.val i.val = f.val := by rw [ef, ee]; simp only [part, say]; rw [at_lt hl, ← hx]
        refine ⟨by omega, by rw [hl1, List.length_append, len1, hj]; rfl, by rw [ho1, List.length_append, len2, hj]; rfl, fun k hk => ?_, by omega⟩
        rw [ho1, hl1, at_push, at_push]
        by_cases z : k = i.val
        · subst z; rw [pe, at_lt hl, ← hx]; simp only [len1, len2, Nat.lt_irrefl, ite_true, ite_false]; exact ⟨trivial, by omega⟩
        · rw [len1, len2]; simp only [show k < i.val by omega, ite_true]; exact inv k (by omega)
      · have e : i.val = p.has.val.length := by scalar_tac
        simp only [WP.spec_ok]
        intro k
        by_cases hk : k < i.val
        · exact inv k hk
        · rw [at_ge (by omega), at_ge (by omega), at_ge (by omega)]
          simp [part, say, at_ge (show p.has.val.length ≤ k by omega)]
    · simp
  obtain ⟨⟨left, out⟩, e, hk⟩ := returns key
  try simp only at hk
  obtain ⟨s, es, hs, _⟩ := returns (U64.sub_spec (x := p.shares) (y := m) h)
  have rest : (do
      let i ← lift (UScalar.cast .U128 m)
      let i1 ← lift (UScalar.cast .U128 p.lost)
      let i2 ← i * i1
      let i3 ← lift (UScalar.cast .U128 p.shares)
      let i4 ← i2 / i3
      let gone ← lift (UScalar.cast .U64 i4)
      let i5 ← p.shares - m
      let i6 ← p.lost - gone
      ok (some (({ has := left, shares := i5, lost := i6 } : mandate.Pool), out))) ⦃ o => ∃ t, o = some (({ has := left, shares := s, lost := t } : mandate.Pool), out) ∧
        t.val = p.lost.val - m.val * p.lost.val / p.shares.val ⦄ := by
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ea : a.val = m.val := by rw [ha]; simp
    have eb : b.val = p.lost.val := by rw [hb]; simp
    have := mul_fits m p.lost
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    have ed : d.val = p.shares.val := by rw [hd]; simp
    step as ⟨e, he⟩
    have ee : e.val = m.val * p.lost.val / p.shares.val := by rw [he, hc, ea, eb, ed]
    have le : e.val ≤ p.lost.val := by rw [ee]; exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ h)
    step as ⟨f, hf⟩
    have ef : f.val = e.val := by rw [hf]; simp; scalar_tac
    rw [es]
    try simp only [bind_tc_ok]
    step as ⟨t, ht⟩
    exact ⟨t, rfl, by rw [ht, ef, ee]⟩
  obtain ⟨o, eo, t, rfl, et⟩ := returns rest
  refine ⟨⟨left, s, t⟩, out, ?_, ?_, fun i => (hk i).1, et⟩
  · unfold mandate.leave
    have c1 : ¬ m > p.shares := by scalar_tac
    have c2 : ¬ p.shares = 0#u64 := by intro z; simp [z] at h0
    simp only [c1, c2, ite_false]; rw [go e]
    exact eo
  · simp only [say, Pools.leave, hs, Pools.Pool.mk.injEq, and_true]
    funext i; exact (hk i).2

/-- **With money alone,** for a price list: never more than one's part (nobody else's share is worth less), and less than one coin short of it. -/
theorem leave_with_cash_says {l : alloc.vec.Vec U64} {p : mandate.Pool} {m : U64} {q c} (h : mandate.leave_with_cash (.List l) p m = ok (some (q, c))) :
    m.val ≤ p.shares.val ∧ say q = ⟨fun i => at_ p.has.val i - one 0 c.val i, p.shares.val - m.val⟩ ∧ Fair (means (.List l)) (say p) (say q) ∧
    m.val * worth (at_ l.val) (at_ p.has.val) l.val.length < p.shares.val * (at_ l.val 0 * (c.val + 1)) := by
  unfold mandate.leave_with_cash at h
  split at h; · simp at h
  rename_i m0
  split at h; · simp at h
  rename_i m1
  have m0 : 0 < m.val := by have : m.val ≠ 0 := fun z => m0 (UScalar.eq_of_val_eq (by simpa using z)); omega
  have m1 : m.val ≤ p.shares.val := by scalar_tac
  try simp only at h
  split at h; · simp at h
  rename_i n0
  have n0 : 0 < p.has.val.length := by
    have : (alloc.vec.Vec.len p.has).val ≠ 0 := fun z => n0 (UScalar.eq_of_val_eq (by simpa using z))
    scalar_tac
  obtain ⟨o, eo, h⟩ := first h
  have ho := told eo (worth_says _ _)
  cases o with
  | none => simp at h
  | some w =>
  obtain ⟨n1, hw⟩ := ho w rfl
  simp only [deref_val] at n1 hw h
  obtain ⟨w0, e0, h⟩ := first h
  have h0 := told e0 (alloc.vec.Vec.index_usize_spec l 0#usize (by scalar_tac))
  have h0 : w0.val = at_ l.val 0 := by rw [at_lt (by omega)]; simpa using congrArg UScalar.val h0
  split at h; · simp at h
  rename_i wz
  have wz : 0 < w0.val := by have : w0.val ≠ 0 := fun z => wz (UScalar.eq_of_val_eq (by simpa using z)); omega
  obtain ⟨m2, e2, h⟩ := first h
  have h2 : m2.val = m.val := by have := ok_inj e2; rw [← this]; simp
  obtain ⟨top, e3, h⟩ := first h
  have h3 := told e3 (U128.div_spec core.num.U128.MAX (by omega))
  split at h; · simp at h
  obtain ⟨m3, e4, h⟩ := first h
  have h4 : m3.val = m.val := by have := ok_inj e4; rw [← this]; simp
  obtain ⟨a, ea, h⟩ := first h
  have ha : a.val = m.val * w.val := by rw [← h4]; exact mul_ok ea
  obtain ⟨s, es, h⟩ := first h
  have hs : s.val = p.shares.val := by have := ok_inj es; rw [← this]; simp
  obtain ⟨w1, e1, h⟩ := first h
  have h1 : w1.val = w0.val := by have := ok_inj e1; rw [← this]; simp
  obtain ⟨b, eb, h⟩ := first h
  have hb : b.val = p.shares.val * w0.val := by rw [← hs, ← h1]; exact mul_ok eb
  have bz : 0 < b.val := by rw [hb]; exact Nat.mul_pos (by omega) wz
  obtain ⟨d, ed, h⟩ := first h
  have hd := told ed (U128.div_spec a (by omega))
  obtain ⟨x, ex, h⟩ := first h
  have hx := told ex (alloc.vec.Vec.index_usize_spec p.has 0#usize (by scalar_tac))
  have hx : x.val = at_ p.has.val 0 := by rw [at_lt (by omega)]; simpa using congrArg UScalar.val hx
  obtain ⟨x1, e5, h⟩ := first h
  have h5 : x1.val = x.val := by have := ok_inj e5; rw [← this]; simp
  split at h; · simp at h
  rename_i le
  have le : d.val ≤ x.val := by scalar_tac
  obtain ⟨d1, e6, h⟩ := first h
  have h6 : d1.val = d.val := by have := ok_inj e6; rw [← this]; simp; scalar_tac
  obtain ⟨⟨y, back⟩, e7, h⟩ := first h
  have same : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U64) p.has 0#usize = alloc.vec.Vec.index_mut_usize p.has 0#usize := by
    first | rfl | simp
  rw [same] at e7
  have h7 := told e7 (alloc.vec.Vec.index_mut_usize_spec p.has 0#usize (by scalar_tac))
  try simp only at h7
  try simp only at h
  have h7a : y.val = at_ p.has.val 0 := by rw [at_lt (by omega)]; simpa using congrArg UScalar.val h7.1
  obtain ⟨z, e8, h⟩ := first h
  have h8 := (told e8 (U64.sub_spec (x := y) (y := d1) (by omega))).1
  obtain ⟨t, e9, h⟩ := first h
  have h9 := (told e9 (U64.sub_spec (x := p.shares) (y := m) m1)).1
  obtain ⟨d2, e10, h⟩ := first h
  have h10 : d2.val = d.val := by have := ok_inj e10; rw [← this]; simp; scalar_tac
  have h := ok_inj h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have v : say { p with has := back z, shares := t } = ⟨fun i => at_ p.has.val i - one 0 d2.val i, p.shares.val - m.val⟩ := by
    simp only [say, h9, Pools.Pool.mk.injEq, and_true]
    funext i
    rw [h7.2]
    simp only [at_, one, alloc.vec.Vec.set_val_eq, List.getElem?_set]
    by_cases i0 : i = 0
    · subst i0; simp [show 0 < p.has.val.length by omega]; rw [h8, h7a, h6, h10]; simp [at_, List.getElem?_eq_getElem n0]
    · simp [i0, Ne.symm i0]
  have lt := Nat.div_add_mod a.val b.val
  have lm := Nat.mod_lt a.val bz
  rw [← hd] at lt
  rw [ha, hw, hb] at lt lm
  rw [← h10] at lt
  rw [h0] at lt lm
  obtain ⟨n, hn⟩ : ∃ n, l.val.length = n + 1 := ⟨l.val.length - 1, by omega⟩
  refine ⟨m1, v, ?_, ?_⟩
  · rw [v]; simp only [means]; rw [hn] at lt ⊢
    refine Pools.leave_with_cash (say p) (m := m.val) ?_ ?_
    · show d2.val ≤ at_ p.has.val 0; omega
    · show p.shares.val * (at_ l.val 0 * d2.val) ≤ m.val * worth (at_ l.val) (at_ p.has.val) (n + 1)
      rw [← Nat.mul_assoc]; omega
  · have e : p.shares.val * (at_ l.val 0 * (d2.val + 1)) = p.shares.val * at_ l.val 0 * d2.val + p.shares.val * at_ l.val 0 := by
      rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
    rw [e]; omega

/-! ## Pledges, the end of a mandate, and losing by plan -/
/-- Every pledge that a step let in counts by the list exactly what it's bought back for. -/
theorem covered_says {k : mandate.Kind} {ask : mandate.Ask} (h : mandate.covered k ask = ok true) (d : ask.days.val ≠ 0) :
    ∃ l, k = .List l ∧ ask.pledge.val ≠ 0 ∧ ask.pledge.val < l.val.length ∧ at_ l.val ask.pledge.val * at_ ask.puts.val ask.pledge.val = at_ l.val 0 * ask.back.val := by
  unfold mandate.covered at h
  split at h
  · rename_i z; simp [z] at d
  cases k with
  | Product => simp at h
  | Each => simp at h
  | Mandate _ _ => simp at h
  | List l =>
  simp only at h
  split at h
  · rename_i nz
    have nz : ask.pledge.val ≠ 0 := by simpa using nz
    split at h
    · rename_i lt
      have lt : ask.pledge.val < ask.puts.val.length := by scalar_tac
      split at h
      · rename_i lt2
        have lt2 : ask.pledge.val < l.val.length := by scalar_tac
        obtain ⟨a, ea, h⟩ := first h
        have ha := told ea (alloc.vec.Vec.index_usize_spec l ask.pledge (by scalar_tac))
        have ha : a.val = at_ l.val ask.pledge.val := by rw [at_lt lt2]; simpa using congrArg UScalar.val ha
        obtain ⟨a', ea', h⟩ := first h
        have ha' : a'.val = a.val := by have := ok_inj ea'; rw [← this]; simp
        obtain ⟨b, eb, h⟩ := first h
        have hb := told eb (alloc.vec.Vec.index_usize_spec ask.puts ask.pledge (by scalar_tac))
        have hb : b.val = at_ ask.puts.val ask.pledge.val := by rw [at_lt lt]; simpa using congrArg UScalar.val hb
        obtain ⟨b', eb', h⟩ := first h
        have hb' : b'.val = b.val := by have := ok_inj eb'; rw [← this]; simp
        obtain ⟨x, ex, h⟩ := first h
        have hx := mul_ok ex
        obtain ⟨c, ec, h⟩ := first h
        have hc := told ec (alloc.vec.Vec.index_usize_spec l 0#usize (by scalar_tac))
        have hc : c.val = at_ l.val 0 := by rw [at_lt (by omega)]; simpa using congrArg UScalar.val hc
        obtain ⟨c', ec', h⟩ := first h
        have hc' : c'.val = c.val := by have := ok_inj ec'; rw [← this]; simp
        obtain ⟨d', ed', h⟩ := first h
        have hd' : d'.val = ask.back.val := by have := ok_inj ed'; rw [← this]; simp
        obtain ⟨y, ey, h⟩ := first h
        have hy := mul_ok ey
        have h : x = y := by simpa using ok_inj h
        have h := congrArg UScalar.val h
        exact ⟨l, rfl, nz, lt2, by rw [hx, hy, ha', hb', hc', hd', ha, hb, hc] at h; exact h⟩
      · simp at h
    · simp at h
  · simp at h
/-- **Telling the pool that a pledge went home:** the pledge goes out and the money comes in, and no share is worth less. If it was paid what it counts, no share is worth more either:
then it makes no difference when the pool is told, or by whom. -/
theorem settle_says {k : mandate.Kind} {p q : mandate.Pool} {g : Usize} {n m : U64} (h : mandate.settle k p g n m = ok (some q)) :
    ∃ l, k = .List l ∧ say q = Pools.swapped (say p) g.val 0 n.val m.val ∧ q.lost = p.lost ∧ Fair (means k) (say p) (say q) ∧
      (at_ l.val g.val * n.val = at_ l.val 0 * m.val → Fair (means k) (say q) (say p)) := by
  unfold mandate.settle at h
  split at h; · simp at h
  rename_i g0
  have g0 : g.val ≠ 0 := fun z => g0 (UScalar.eq_of_val_eq (by simpa using z))
  try simp only at h
  split at h; · simp at h
  rename_i g1
  have g1 : g.val < p.has.val.length := by scalar_tac
  obtain ⟨x, ex, h⟩ := first h
  have hx := told ex (alloc.vec.Vec.index_usize_spec p.has g (by scalar_tac))
  have hx : x.val = at_ p.has.val g.val := by rw [at_lt g1]; simpa using congrArg UScalar.val hx
  split at h; · simp at h
  rename_i c1
  have c1 : n.val ≤ x.val := by scalar_tac
  obtain ⟨y, ey, h⟩ := first h
  have hy := told ey (alloc.vec.Vec.index_usize_spec p.has 0#usize (by scalar_tac))
  have hy : y.val = at_ p.has.val 0 := by rw [at_lt (by omega)]; simpa using congrArg UScalar.val hy
  obtain ⟨_, _, h⟩ := first h
  split at h; · simp at h
  cases k with
  | Product => simp at h
  | Each => simp at h
  | Mandate _ _ => simp at h
  | List l =>
  simp only at h
  split at h; · simp at h
  rename_i g2
  have g2 : g.val < l.val.length := by scalar_tac
  obtain ⟨a, ea, h⟩ := first h
  have ha := told ea (alloc.vec.Vec.index_usize_spec l g (by scalar_tac))
  have ha : a.val = at_ l.val g.val := by rw [at_lt g2]; simpa using congrArg UScalar.val ha
  obtain ⟨a', ea', h⟩ := first h
  have ha' : a'.val = a.val := by have := ok_inj ea'; rw [← this]; simp
  obtain ⟨b, eb, h⟩ := first h
  have hb : b.val = n.val := by have := ok_inj eb; rw [← this]; simp
  obtain ⟨u, eu, h⟩ := first h
  have hu := mul_ok eu
  obtain ⟨c, ec, h⟩ := first h
  have hc := told ec (alloc.vec.Vec.index_usize_spec l 0#usize (by scalar_tac))
  have hc : c.val = at_ l.val 0 := by rw [at_lt (by omega)]; simpa using congrArg UScalar.val hc
  obtain ⟨c', ec', h⟩ := first h
  have hc' : c'.val = c.val := by have := ok_inj ec'; rw [← this]; simp
  obtain ⟨d, ed, h⟩ := first h
  have hd : d.val = m.val := by have := ok_inj ed; rw [← this]; simp
  obtain ⟨v, ev, h⟩ := first h
  have hv := mul_ok ev
  split at h; · simp at h
  rename_i c2
  have c2 : u.val ≤ v.val := by scalar_tac
  have go1 : ∀ (v : alloc.vec.Vec U64) (j : Usize), alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U64) v j = alloc.vec.Vec.index_mut_usize v j := fun v j => by
    first | rfl | simp
  obtain ⟨⟨e, back⟩, e1, h⟩ := first h
  rw [go1] at e1
  have h1 := told e1 (alloc.vec.Vec.index_mut_usize_spec p.has g (by scalar_tac))
  try simp only at h1
  try simp only at h
  have he : e.val = at_ p.has.val g.val := by rw [at_lt g1]; simpa using congrArg UScalar.val h1.1
  obtain ⟨e', e2, h⟩ := first h
  have he' := (told e2 (U64.sub_spec (x := e) (y := n) (by omega))).1
  obtain ⟨⟨f, back1⟩, e3, h⟩ := first h
  rw [go1, h1.2] at e3
  have h3 := told e3 (alloc.vec.Vec.index_mut_usize_spec (p.has.set g e') 0#usize (by simp; omega))
  try simp only at h3
  try simp only at h
  have hf : f.val = at_ p.has.val 0 := by
    rw [at_lt (by omega)]; have := congrArg UScalar.val h3.1
    simpa [g0] using this
  obtain ⟨f', e4, h⟩ := first h
  have hf' := add_ok e4
  have h := Option.some.inj (ok_inj h)
  subst h
  have sw : say { p with has := back1 f' } = Pools.swapped (say p) g.val 0 n.val m.val := by
    simp only [say, Pools.swapped, Pools.Pool.mk.injEq, and_true]
    funext i
    rw [h3.2]
    simp only [at_, one, alloc.vec.Vec.set_val_eq, List.getElem?_set]
    by_cases i0 : i = 0
    · subst i0
      simp [Ne.symm g0, show 0 < p.has.val.length by omega]
      simp only [at_, List.getElem?_eq_getElem (show 0 < p.has.val.length by omega)] at hf; omega
    · by_cases ig : i = g.val
      · subst ig; simp [i0, Ne.symm i0, g1]
        simp only [at_, List.getElem?_eq_getElem g1] at he; omega
      · simp [i0, ig, Ne.symm i0, Ne.symm ig]
  have there : n.val ≤ (say p).has g.val := by show _ ≤ at_ p.has.val g.val; omega
  refine ⟨l, rfl, sw, rfl, ?_, fun e => ?_⟩
  · rw [sw]; exact Pools.swap_passes _ g2 (by omega) there (by rw [← ha, ← hc, ← ha', ← hc', ← hb, ← hd, ← hu, ← hv]; exact c2)
  · rw [sw]; exact (Pools.no_matter_when _ g2 (by omega) there e).2
theorem add_says (a b : Slice U64) : mandate.add a b ⦃ o => ∀ out, o = some out → ∀ i, at_ out.val i = at_ a.val i + at_ b.val i ⦄ := by
  unfold mandate.add
  simp only
  split; · simp
  rename_i s1
  have s1 : b.val.length ≤ a.val.length := by scalar_tac
  unfold mandate.add_loop
  apply loop.spec_decr_nat (measure := fun (s : alloc.vec.Vec U64 × Usize) => a.val.length - s.2.val)
    (inv := fun (s : alloc.vec.Vec U64 × Usize) => s.2.val ≤ a.val.length ∧ s.1.val.length = s.2.val ∧ ∀ i < s.2.val, at_ s.1.val i = at_ a.val i + at_ b.val i)
  · rintro ⟨out, i⟩ ⟨hi, len, h⟩
    simp only at hi len h
    simp only [mandate.add_loop.body]
    have fits := a.property
    split
    · rename_i hlt
      have hl : i.val < a.val.length := by scalar_tac
      have more : (if i < Slice.len b then Slice.index_usize b i else ok 0#u64) ⦃ x => x.val = at_ b.val i.val ⦄ := by
        split
        · rename_i c
          have c : i.val < b.val.length := by scalar_tac
          step as ⟨x, hx⟩
          rw [at_lt c, ← hx]
        · rename_i c
          rw [at_ge (by scalar_tac)]; simp
      step with more as ⟨x, hx⟩
      step as ⟨y, hy⟩
      have yb : y.val ≤ (core.num.U64.MAX).val := by rw [top64]; scalar_tac
      step as ⟨t, ht⟩
      split
      · simp
      · rename_i le
        have le : x.val ≤ t.val := by scalar_tac
        have := top64
        step as ⟨z, hz⟩
        step as ⟨o, ho⟩
        step as ⟨j, hj⟩
        refine ⟨by omega, by rw [ho, List.length_append, len, hj]; rfl, fun k hk => ?_, by omega⟩
        rw [ho, at_push]
        by_cases e : k = i.val
        · subst e; rw [at_lt hl, ← hy, ← hx]; simp only [len, Nat.lt_irrefl, ite_true, ite_false]; omega
        · rw [len]; simp only [show k < i.val by omega, ite_true]; exact h k (by omega)
    · have e : i.val = a.val.length := by scalar_tac
      simp only [WP.spec_ok, Option.some.injEq]
      rintro w rfl k
      by_cases hk : k < i.val
      · exact h k hk
      · rw [at_ge (by omega), at_ge (by omega), at_ge (by omega)]
  · simp
/-- **The end of a mandate** is what `Pools.closed` says, so of every asset the fund has what it stood for. -/
theorem close_says {f m f' m' : mandate.Pool} {k : Usize} (h : mandate.close f m k = ok (some (f', m'))) (h0 : 0 < m.shares.val) :
    say f' = Pools.closed (say f) (say m) k.val ∧ say m' = Pools.leave (say m) (at_ f.has.val k.val) ∧ at_ f.has.val k.val ≤ m.shares.val := by
  unfold mandate.close at h
  try simp only at h
  split at h; · simp at h
  rename_i c1
  have c1 : k.val < f.has.val.length := by scalar_tac
  obtain ⟨n, en, h⟩ := first h
  have hn := told en (alloc.vec.Vec.index_usize_spec f.has k (by scalar_tac))
  have hn : n.val = at_ f.has.val k.val := by rw [at_lt c1]; simpa using congrArg UScalar.val hn
  obtain ⟨⟨x, back⟩, e1, h⟩ := first h
  rw [show alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U64) f.has k = alloc.vec.Vec.index_mut_usize f.has k by first | rfl | simp] at e1
  have h1 := told e1 (alloc.vec.Vec.index_mut_usize_spec f.has k (by scalar_tac))
  try simp only at h1
  try simp only at h
  obtain ⟨o, eo, h⟩ := first h
  have le : n.val ≤ m.shares.val := by
    apply Decidable.byContradiction; intro c
    have c : n > m.shares := by scalar_tac
    unfold mandate.leave at eo; simp only [c, ite_true] at eo
    have := ok_inj eo; subst this; simp at h
  obtain ⟨q, out, e2, s1, s2, _⟩ := leave_says m n le h0
  have := ok_inj (eo.symm.trans e2); subst this
  try simp only at h
  obtain ⟨o, e3, h⟩ := first h
  have ho := told e3 (add_says _ _)
  cases o with
  | none => simp at h
  | some has =>
  have h := ok_inj h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨?_, by rw [s1, hn], by omega⟩
  simp only [say, Pools.closed, Pools.Pool.mk.injEq, and_true]
  funext i
  have := ho has rfl i
  simp only [deref_val] at this
  rw [this, s2 i, hn, h1.2]
  congr 1
  simp only [at_, alloc.vec.Vec.set_val_eq, List.getElem?_set]
  by_cases ik : i = k.val
  · subst ik; simp [c1]
  · simp [ik, Ne.symm ik]
/-- **Money goes out by plan only as the settings say:** so many days after it was announced, and with more than so many percent of the shares for it; and what comes in for it is in the plan too. -/
theorem spend_says {r : mandate.Rules} {day yes : U64} {p : mandate.Pool} {plan : mandate.Plan} {q} (h : mandate.spend r day yes p plan = ok (some q)) :
    plan.since.val + r.notice.val ≤ day.val ∧ p.shares.val * r.percent.val < 100 * yes.val ∧ q.shares = p.shares ∧
    ∀ i, at_ q.has.val i + at_ plan.out.val i = at_ p.has.val i + at_ plan.into.val i := by
  unfold mandate.spend at h
  split at h; · simp at h
  rename_i c1
  have c1 : plan.since.val ≤ day.val := by scalar_tac
  obtain ⟨d, ed, h⟩ := first h
  have hd := (told ed (U64.sub_spec (x := day) (y := plan.since) c1)).1
  split at h; · simp at h
  rename_i c2
  have c2 : r.notice.val ≤ d.val := by scalar_tac
  obtain ⟨a, ea, h⟩ := first h
  have ha : a.val = p.shares.val := by have := ok_inj ea; rw [← this]; simp
  obtain ⟨b, eb, h⟩ := first h
  have hb : b.val = r.percent.val := by have := ok_inj eb; rw [← this]; simp
  obtain ⟨c, ec, h⟩ := first h
  have hc : c.val = a.val * b.val := mul_ok ec
  obtain ⟨y, ey, h⟩ := first h
  have hy : y.val = yes.val := by have := ok_inj ey; rw [← this]; simp
  obtain ⟨e, ee, h⟩ := first h
  have he : e.val = 100 * y.val := by simpa using mul_ok ee
  split at h; · simp at h
  rename_i c3
  have c3 : c.val < e.val := by scalar_tac
  try simp only at h
  split at h; · simp at h
  rename_i same
  have same : plan.out.val.length = p.has.val.length := by scalar_tac
  have h1 : plan.since.val + r.notice.val ≤ day.val := by omega
  have h2 : p.shares.val * r.percent.val < 100 * yes.val := by rw [← hy]; rw [hc, ha, hb, he] at c3; exact c3
  have key : mandate.spend_loop p.has p.shares p.lost plan.out plan.into (alloc.vec.Vec.new U64) 0#usize ⦃ o => ∀ q, o = some q → q.shares = p.shares ∧
      ∀ i, at_ q.has.val i + at_ plan.out.val i = at_ p.has.val i + at_ plan.into.val i ⦄ := by
    unfold mandate.spend_loop
    apply loop.spec_decr_nat (measure := fun (s : alloc.vec.Vec U64 × Usize) => p.has.val.length - s.2.val)
      (inv := fun (s : alloc.vec.Vec U64 × Usize) => s.2.val ≤ p.has.val.length ∧ s.1.val.length = s.2.val ∧
        ∀ i < s.2.val, at_ plan.out.val i ≤ at_ p.has.val i ∧ at_ s.1.val i = at_ p.has.val i - at_ plan.out.val i)
    · rintro ⟨left, i⟩ ⟨hi, len, inv⟩
      simp only at hi len inv
      simp only [mandate.spend_loop.body]
      have fits := p.has.property
      split
      · rename_i hlt
        have hl : i.val < p.has.val.length := by scalar_tac
        step as ⟨x, hx⟩
        step as ⟨y, hy⟩
        split
        · simp
        · rename_i le
          have le : x.val ≤ y.val := by scalar_tac
          step as ⟨z, hz⟩
          step as ⟨l1, hl1⟩
          step as ⟨j, hj⟩
          refine ⟨by omega, by rw [hl1, List.length_append, len, hj]; rfl, fun k hk => ?_, by omega⟩
          rw [hl1, at_push]
          by_cases e : k = i.val
          · subst e; rw [at_lt hl, at_lt (l := plan.out.val) (by omega), ← hx, ← hy]
            simp only [len, Nat.lt_irrefl, ite_true, ite_false]; exact ⟨le, by omega⟩
          · rw [len]; simp only [show k < i.val by omega, ite_true]; exact inv k (by omega)
      · have e : i.val = p.has.val.length := by scalar_tac
        obtain ⟨o, eo, ho⟩ := returns (add_says (alloc.vec.Vec.deref left) (alloc.vec.Vec.deref plan.into))
        try simp only
        rw [go eo]
        cases o with
        | none => simp
        | some has =>
        simp only [WP.spec_ok, Option.some.injEq]
        rintro w rfl
        refine ⟨rfl, fun k => ?_⟩
        have a := ho has rfl k
        simp only [deref_val] at a
        simp only; rw [a]
        by_cases hk : k < i.val
        · have := inv k hk; omega
        · rw [at_ge (l := left.val) (by omega), at_ge (l := plan.out.val) (by omega), at_ge (l := p.has.val) (by omega)]; omega
    · simp
  obtain ⟨k1, k2⟩ := told h key q rfl
  exact ⟨h1, h2, k1, k2⟩

/-! ## What a strategy can cost -/
/-- A mandate opens with what the fund brings, and a share for each ku. -/
theorem open_says {puts : alloc.vec.Vec U64} {a : mandate.Pool} (h : mandate.open puts = ok (some a)) : a.has = puts ∧ a.shares.val = at_ puts.val 0 ∧ a.lost.val = 0 ∧ 0 < a.shares.val := by
  unfold mandate.open at h
  try simp only at h
  split at h; · simp at h
  rename_i n0
  have n0 : 0 < puts.val.length := by
    have : (alloc.vec.Vec.len puts).val ≠ 0 := fun z => n0 (UScalar.eq_of_val_eq (by simpa using z))
    scalar_tac
  obtain ⟨x, ex, h⟩ := first h
  have hx := told ex (alloc.vec.Vec.index_usize_spec puts 0#usize (by scalar_tac))
  have hx : x.val = at_ puts.val 0 := by rw [at_lt n0]; simpa using congrArg UScalar.val hx
  split at h; · simp at h
  rename_i z
  have z : x.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq (by simpa using e))
  have h := Option.some.inj (ok_inj h); subst h
  exact ⟨rfl, hx, rfl, by simp only; omega⟩
/-- All that can happen to a mandate once it's open: the strategy trades, whatever its program is and whoever it trades with; somebody takes out their part; a gift comes. -/
inductive Life {T : Type} (inst : mandate.Terms T) (terms : T) (l : alloc.vec.Vec U64) (risk u : U64) : mandate.Pool → mandate.Pool → Prop
  | open (a) : Life inst terms l risk u a a
  | trade {a p day ask q ans} : Life inst terms l risk u a p → mandate.step inst (.Mandate l risk) u day terms p ask = ok (some (q, ans)) → Life inst terms l risk u a q
  | leave {a p m q out} : Life inst terms l risk u a p → 0 < p.shares.val → m.val ≤ p.shares.val → mandate.leave p m = ok (some (q, out)) → Life inst terms l risk u a q
  | gift {a p q} : Life inst terms l risk u a p → q.shares = p.shares → q.lost = p.lost → (∀ i, at_ p.has.val i ≤ at_ q.has.val i) → Life inst terms l risk u a q
theorem life_says {T : Type} (inst : mandate.Terms T) (terms : T) {l : alloc.vec.Vec U64} {risk u : U64} {a q : mandate.Pool} (h0 : a.lost.val ≤ risk.val * a.shares.val) (h : Life inst terms l risk u a q) :
    Pools.Within (at_ l.val) l.val.length risk.val a.shares.val (worth (at_ l.val) (at_ a.has.val) l.val.length) (say q) q.lost.val := by
  induction h with
  | «open» => exact ⟨Nat.mul_le_mul_left _ (Nat.le_add_right _ _), h0⟩
  | trade _ s ih => exact Pools.within_trade ih ((step_says inst terms s).2.2.1 _ _ rfl)
  | leave _ pos le s ih =>
    obtain ⟨q', out', e, v, _, w⟩ := leave_says _ _ le pos
    have := ok_inj (s.symm.trans e)
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [v, w]; exact Pools.within_leave ih pos le
  | gift _ e1 e2 up ih =>
    exact ⟨by simp only [say, e1, e2]; exact Nat.le_trans ih.1 (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Pools.worth_up _ up _) _)), by simp only [say, e1, e2]; exact ih.2⟩
/-- **No strategy, whatever its program, can bring a share of its mandate more than `risk` below what it was worth at any time before,** by the mandate's own list. `a` is any moment of
its life, the opening or a later one. That holds for those who stay as for those who leave. -/
theorem strategy_costs {T : Type} (inst : mandate.Terms T) (terms : T) {l : alloc.vec.Vec U64} {risk u : U64} {a q : mandate.Pool} (h0 : a.lost.val ≤ risk.val * a.shares.val) (h : Life inst terms l risk u a q) :
    q.shares.val * worth (at_ l.val) (at_ a.has.val) l.val.length ≤ a.shares.val * (worth (at_ l.val) (at_ q.has.val) l.val.length + risk.val * q.shares.val) := by
  refine Pools.within_says (a := say q) (l := q.lost.val) (life_says inst terms h0 h)
/-- **When its time is over, a strategy can do nothing more.** Leaving and `close` ask no terms, so they go on. -/
theorem time_is_up {T : Type} (inst : mandate.Terms T) (terms : T) {k u day p ask} (h : u.val ≤ day.val) : mandate.step inst k u day terms p ask = ok none := by
  unfold mandate.step
  have : day ≥ u := by scalar_tac
  simp [this]

/-! ## What everybody is promised, in one theorem -/
/-- All that can happen to a pool on a day, with whatever terms. -/
inductive Step {T : Type} (inst : mandate.Terms T) (terms : T) (k : mandate.Kind) (u : U64) (r : mandate.Rules) (day : Nat) : Pools.State → Pools.State → Prop
  /-- What somebody asked for and the terms proposed. -/
  | step {p q now ask ans plan} : mandate.step inst k u now terms p ask = ok (some (q, ans)) → Step inst terms k u r day ⟨say p, plan⟩ ⟨say q, plan⟩
  | leave {p m q out plan} : m.val ≤ p.shares.val → 0 < p.shares.val → mandate.leave p m = ok (some (q, out)) → Step inst terms k u r day ⟨say p, plan⟩ ⟨say q, plan⟩
  | with_cash {l p m q c plan} : k = .List l → mandate.leave_with_cash k p m = ok (some (q, c)) → Step inst terms k u r day ⟨say p, plan⟩ ⟨say q, plan⟩
  | settle {p g n m q plan} : mandate.settle k p g n m = ok (some q) → Step inst terms k u r day ⟨say p, plan⟩ ⟨say q, plan⟩
  | gift {a : Pools.Pool} {d : Pools.Holds} {plan} : Step inst terms k u r day ⟨a, plan⟩ ⟨⟨fun i => a.has i + d i, a.shares⟩, plan⟩
  | announce {s out} : Step inst terms k u r day s ⟨s.pool, some (day, out)⟩
  | spend {p q now yes plan} : now.val = day → mandate.spend r now yes p plan = ok (some q) → Step inst terms k u r day ⟨say p, some (plan.since.val, at_ plan.out.val)⟩ ⟨say q, none⟩
theorem step_is {T : Type} {inst : mandate.Terms T} {terms : T} {k u r day s s'} (h : Step inst terms k u r day s s') : Pools.Step (means k) ⟨r.notice.val, r.percent.val⟩ day s s' := by
  cases h with
  | step h => exact .fair (step_says inst terms h).2.1
  | leave h1 h2 h =>
    obtain ⟨q', out', e, v, _⟩ := leave_says _ _ h1 h2
    have := ok_inj (h.symm.trans e)
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [v]; exact .fair (Pools.can_leave _ _ _)
  | with_cash e h => subst e; exact .fair (leave_with_cash_says h).2.2.1
  | settle h => obtain ⟨_, _, _, _, f, _⟩ := settle_says h; exact .fair f
  | gift => exact .fair (Or.inr ((means k).up fun i => Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
  | announce => exact .announce
  | @spend p q now yes plan e h =>
    obtain ⟨h1, h2, h3, h4⟩ := spend_says h
    refine .lose (used := at_ plan.out.val) (yes := yes.val) rfl (by simp only; omega) h2 (by simp [say, h3]) ((means k).up fun i => ?_) (fun _ => Nat.le_refl _) (fun x hx => by simp at hx)
    have := h4 i
    show at_ p.has.val i ≤ at_ q.has.val i + at_ plan.out.val i; omega
/-- Any course of days while `m` shares stay where they are. -/
inductive Days {T : Type} (inst : mandate.Terms T) (terms : T) (k : mandate.Kind) (u : U64) (r : mandate.Rules) (m : Nat) : Nat → Pools.State → Nat → Pools.State → Prop
  | none (d s) : Days inst terms k u r m d s d s
  | step {d s d1 s1 d2 s2} : Days inst terms k u r m d s d1 s1 → d1 ≤ d2 → m ≤ s2.pool.shares → Step inst terms k u r d2 s1 s2 → Days inst terms k u r m d s d2 s2
/-- **The promise, for any terms that anybody submits.** Within the days of notice no share is worth less, whatever others do; and who leaves then gets their exact part of everything.
(Without a plan that is always so, since a plan is needed to lose anything.) -/
theorem everybody {T : Type} (inst : mandate.Terms T) (terms : T) {k : mandate.Kind} {u : U64} {r : mandate.Rules} {m : U64} {d s d' p' plan'} (h0 : 0 < m.val) (h1 : m.val ≤ s.pool.shares)
    (fresh : ∀ x, s.plan = some x → d ≤ x.1) (c : Days inst terms k u r m.val d s d' ⟨say p', plan'⟩) (soon : d' < d + r.notice.val) :
    Fair (means k) s.pool (say p') ∧ ∃ q out, mandate.leave p' m = ok (some (q, out)) ∧ ∀ i, at_ out.val i = part (say p') m.val i := by
  have c' : ∀ {d s d' s'}, Days inst terms k u r m.val d s d' s' → Pools.Days (means k) ⟨r.notice.val, r.percent.val⟩ m.val d s d' s' := by
    intro d s d' s' c
    induction c with
    | none => exact .none _ _
    | step _ a b st ih => exact .step ih a b (step_is st)
  obtain ⟨a, b, _, _⟩ := Pools.time_to_leave h0 h1 fresh (c' c) soon
  have a : m.val ≤ p'.shares.val := a
  obtain ⟨q, out, e, _, v, _⟩ := leave_says p' m a (by omega)
  exact ⟨b, q, out, e, v⟩
/-- **Others join and leave the fund, on any day, also in the middle of a round: one share stands for no less, of any asset,** its part of the mandate `M` included. The mandate counts each trade itself. -/
theorem others_come_and_go {T : Type} (inst : mandate.Terms T) (terms : T) {u day p q ask ans} (M : Pools.Pool) (at' : Nat)
    (h : mandate.step inst .Each u day terms p ask = ok (some (q, ans)) ∨ ∃ m out, m.val ≤ p.shares.val ∧ mandate.leave p m = ok (some (q, out))) (some_ : 0 < p.shares.val) :
    ∀ i, q.shares.val * Pools.through (say p) M at' i ≤ p.shares.val * Pools.through (say q) M at' i := by
  have f : Fair Pools.each (say p) (say q) := by
    rcases h with h | ⟨m, out, le, h⟩
    · exact (step_says inst terms h).2.1
    · obtain ⟨q', out', e, v, _⟩ := leave_says p m le some_
      have := ok_inj (h.symm.trans e)
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rw [v]; exact Pools.can_leave _ _ _
  exact fun i => Pools.others_come_and_go f some_ i
end PoolProof
#print axioms PoolProof.step_says
#print axioms PoolProof.leave_says
#print axioms PoolProof.leave_with_cash_says
#print axioms PoolProof.covered_says
#print axioms PoolProof.settle_says
#print axioms PoolProof.close_says
#print axioms PoolProof.spend_says
#print axioms PoolProof.open_says
#print axioms PoolProof.strategy_costs
#print axioms PoolProof.time_is_up
#print axioms PoolProof.others_come_and_go
#print axioms PoolProof.everybody
