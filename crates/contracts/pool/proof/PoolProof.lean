import Pool
import Pools
/-! The base of the market keeps its one promise, as Rust, **for any terms that anybody submits**: nothing is assumed about them. -/
open Aeneas Aeneas.Std Result
namespace PoolProof
open Pools (Fair part)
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
def say (p : pool.Pool) : Pools.Pool := ⟨at_ p.has.val, p.shares.val⟩
theorem top64 : (core.num.U64.MAX).val = U64.max := by simp [core.num.U64.MAX, U64.rMax, U64.max, U64.numBits]
theorem rmax128 : U128.rMax = U128.max := by simp [U128.rMax, U128.max, U128.numBits]
theorem square : U64.max * U64.max ≤ U128.max := by simp [U64.max, U128.max, U64.numBits, U128.numBits]
theorem mul_fits (x y : U64) : x.val * y.val ≤ U128.max := Nat.le_trans (Nat.mul_le_mul (by scalar_tac) (by scalar_tac)) square


/-! ## What is there after a trade -/
theorem after_says (has puts gets : Slice U64) : pool.after has puts gets ⦃ o => ∀ out, o = some out →
    ∀ i, at_ out.val i + at_ gets.val i = at_ has.val i + at_ puts.val i ⦄ := by
  unfold pool.after
  simp only
  split; · simp
  split; · simp
  rename_i s1 s2
  have s1 : puts.val.length = has.val.length := by scalar_tac
  have s2 : gets.val.length = has.val.length := by scalar_tac
  unfold pool.after_loop
  apply loop.spec_decr_nat (measure := fun (s : alloc.vec.Vec U64 × Usize) => has.val.length - s.2.val)
    (inv := fun (s : alloc.vec.Vec U64 × Usize) => s.2.val ≤ has.val.length ∧ s.1.val.length = s.2.val ∧
      ∀ i < s.2.val, at_ s.1.val i + at_ gets.val i = at_ has.val i + at_ puts.val i)
  · rintro ⟨out, i⟩ ⟨hi, len, h⟩
    simp only at hi len h
    simp only [pool.after_loop.body]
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
      have ec : c'.val = c.val := by rw [hc']; simp
      split
      · simp
      · rename_i le
        have le : c'.val ≤ more.val := by scalar_tac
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
            rw [at_lt (l := gets.val) (by omega), at_lt hl, at_lt (l := puts.val) (by omega), ← ha, ← hb, ← hc]
            simp only [len, Nat.lt_irrefl, ite_true, ite_false]
            omega
          · rw [len]; simp only [show k < i.val by omega, ite_true]; exact h k (by omega)
    · have e : i.val = has.val.length := by scalar_tac
      simp only [WP.spec_ok, Option.some.injEq]
      rintro w rfl k
      by_cases hk : k < i.val
      · exact h k hk
      · rw [at_ge (by omega), at_ge (by omega), at_ge (by omega), at_ge (by omega)]
  · simp

/-! ## The one line -/
theorem fair_says (a b : Slice U64) : pool.fair a b ⦃ v => v = true → at_ a.val 0 * at_ a.val 1 ≤ at_ b.val 0 * at_ b.val 1 ⦄ := by
  unfold pool.fair
  simp only
  split
  · rename_i l1
    split
    · rename_i l2
      have l1 : a.val.length = 2 := by scalar_tac
      have l2 : b.val.length = 2 := by scalar_tac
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
      rw [at_lt (by omega), at_lt (by omega), at_lt (by omega), at_lt (by omega)]
      simp_all
    · simp
  · simp
/-- **Whatever terms somebody submitted: if a trade is carried out, no share is worth less, and what moved is exactly what was answered.** -/
theorem trade_says {T : Type} (inst : pool.Terms T) (terms : T) {p puts q gets} (h : pool.trade inst terms p puts = ok (some (q, gets))) :
    Fair Pools.product (say p) (say q) ∧ q.shares = p.shares ∧ ∀ i, at_ q.has.val i + at_ gets.val i = at_ p.has.val i + at_ puts.val i := by
  unfold pool.trade at h
  obtain ⟨o, _, h⟩ := first h
  cases o with
  | none => simp at h
  | some g =>
  try simp only at h
  obtain ⟨o, eo, h⟩ := first h
  have ho := told eo (after_says _ _ _)
  cases o with
  | none => simp at h
  | some has =>
  try simp only at h
  obtain ⟨v, ev, h⟩ := first h
  have hv := told ev (fair_says _ _)
  cases v with
  | false => simp at h
  | true =>
  simp at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨?_, rfl, fun i => ?_⟩
  · have := hv rfl
    simp only [deref_val] at this
    rcases Nat.eq_zero_or_pos p.shares.val with s0 | s0
    · exact Or.inl s0
    · exact Or.inr ((Pools.product.size s0).mpr this)
  · have := ho has rfl i
    simpa [deref_val] using this

/-! ## The way out: no terms are asked -/
/-- **The part of everything, always.** It answers in every state, for everybody with that many shares, and gives the exact part, rounded down. -/
theorem leave_says (p : pool.Pool) (m : U64) (h : m.val ≤ p.shares.val) (h0 : 0 < p.shares.val) :
    ∃ q out, pool.leave p m = ok (some (q, out)) ∧ say q = Pools.leave (say p) m.val ∧ (∀ i, at_ out.val i = part (say p) m.val i) := by
  have key : pool.leave_loop p.has p.shares m (alloc.vec.Vec.new U64) (alloc.vec.Vec.new U64) 0#usize ⦃ left out =>
      ∀ i, at_ out.val i = part (say p) m.val i ∧ at_ left.val i = at_ p.has.val i - part (say p) m.val i ⦄ := by
    unfold pool.leave_loop
    apply loop.spec_decr_nat (measure := fun (s : alloc.vec.Vec U64 × alloc.vec.Vec U64 × Usize) => p.has.val.length - s.2.2.val)
      (inv := fun (s : alloc.vec.Vec U64 × alloc.vec.Vec U64 × Usize) => s.2.2.val ≤ p.has.val.length ∧ s.1.val.length = s.2.2.val ∧ s.2.1.val.length = s.2.2.val ∧
        ∀ i < s.2.2.val, at_ s.2.1.val i = part (say p) m.val i ∧ at_ s.1.val i = at_ p.has.val i - part (say p) m.val i)
    · rintro ⟨left, out, i⟩ ⟨hi, len1, len2, inv⟩
      simp only at hi len1 len2 inv
      simp only [pool.leave_loop.body]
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
  refine ⟨⟨left, s⟩, out, ?_, ?_, fun i => (hk i).1⟩
  · unfold pool.leave
    have c1 : ¬ m > p.shares := by scalar_tac
    have c2 : ¬ p.shares = 0#u64 := by intro z; simp [z] at h0
    simp only [c1, c2, ite_false]; rw [go e]
    exact go es _
  · simp only [say, Pools.leave, hs, Pools.Pool.mk.injEq, and_true]
    funext i; exact (hk i).2

/-! ## What everybody is promised, in one theorem -/
/-- It opens with what its first owner brings, and a share for each of the first asset. -/
theorem open_says {puts : alloc.vec.Vec U64} {a : pool.Pool} (h : pool.open puts = ok (some a)) : a.has = puts ∧ a.shares.val = at_ puts.val 0 ∧ 0 < a.shares.val := by
  unfold pool.open at h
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
  exact ⟨rfl, hx, by simp only; omega⟩
/-- All that can happen to a pool, with whatever terms. -/
inductive Step {T : Type} (inst : pool.Terms T) (terms : T) : Pools.Pool → Pools.Pool → Prop
  | trade {p puts q gets} : pool.trade inst terms p puts = ok (some (q, gets)) → Step inst terms (say p) (say q)
  | leave {p m q out} : m.val ≤ p.shares.val → 0 < p.shares.val → pool.leave p m = ok (some (q, out)) → Step inst terms (say p) (say q)
theorem step_is {T : Type} {inst : pool.Terms T} {terms : T} {a b} (h : Step inst terms a b) : Fair Pools.product a b := by
  cases h with
  | trade h => exact (trade_says inst terms h).1
  | leave h1 h2 h =>
    obtain ⟨q', out', e, v, _⟩ := leave_says _ _ h1 h2
    have := ok_inj (h.symm.trans e)
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [v]; exact Pools.can_leave _ _ _
/-- Any course of them while `m` shares stay where they are. -/
inductive Course {T : Type} (inst : pool.Terms T) (terms : T) (m : Nat) : Pools.Pool → Pools.Pool → Prop
  | none (a) : Course inst terms m a a
  | step {a b c} : Course inst terms m a b → m ≤ c.shares → Step inst terms b c → Course inst terms m a c
/-- **The promise, for any terms that anybody submits.** No share is ever worth less, whatever others do; and who leaves then gets their exact part of everything. -/
theorem everybody {T : Type} (inst : pool.Terms T) (terms : T) {m : U64} {a p} (h0 : 0 < m.val) (h1 : m.val ≤ a.shares) (c : Course inst terms m.val a (say p)) :
    Fair Pools.product a (say p) ∧ ∃ q out, pool.leave p m = ok (some (q, out)) ∧ ∀ i, at_ out.val i = part (say p) m.val i := by
  have c' : ∀ {a b}, Course inst terms m.val a b → Pools.Course Pools.product m.val a b := by
    intro a b c
    induction c with
    | none => exact .none _
    | step _ le st ih => exact .step ih le (step_is st)
  obtain ⟨le, f⟩ := Pools.my_share_keeps h0 h1 (c' c)
  have le : m.val ≤ p.shares.val := le
  obtain ⟨q, out, e, _, v⟩ := leave_says p m le (by omega)
  exact ⟨f, q, out, e, v⟩
end PoolProof
#print axioms PoolProof.trade_says
#print axioms PoolProof.leave_says
#print axioms PoolProof.open_says
#print axioms PoolProof.everybody
