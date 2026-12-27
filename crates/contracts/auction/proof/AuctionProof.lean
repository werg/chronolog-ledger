import Auction
/-! What a round of bids comes to, proved about the Rust itself: `Auction` is made from `src/lib.rs`. -/
open Aeneas Aeneas.Std Result
namespace AuctionProof

/-! ## Who is served before whom -/
theorem differ {ty} {x y : UScalar ty} (h : (x != y) = true) : x.val ≠ y.val := fun e => bne_iff_ne.1 h (UScalar.eq_of_val_eq e)
theorem alike {ty} {x y : UScalar ty} (h : ¬ (x != y) = true) : x.val = y.val := by
  have : x = y := Decidable.byContradiction fun c => h (bne_iff_ne.2 c)
  rw [this]

/-- One id is smaller than another: at the first byte in which they differ. -/
def less : List U8 → List U8 → Prop
  | x :: xs, y :: ys => x.val < y.val ∨ x.val = y.val ∧ less xs ys
  | _, _ => False
theorem less_not : ∀ {a b}, less a b → ¬ less b a
  | [], _, h => by simp [less] at h
  | _ :: _, [], h => by simp [less] at h
  | x :: xs, y :: ys, h => by
    simp only [less] at h ⊢
    rintro (k | ⟨k, l⟩)
    · rcases h with h | ⟨h, _⟩ <;> omega
    · rcases h with h | ⟨_, h⟩
      · omega
      · exact less_not h l
theorem less_self (a) : ¬ less a a := fun h => less_not h h
theorem less_trans : ∀ {a b c}, less a b → less b c → less a c
  | [], _, _, h, _ => by simp [less] at h
  | _ :: _, [], _, h, _ => by simp [less] at h
  | _ :: _, _ :: _, [], _, h => by simp [less] at h
  | x :: xs, y :: ys, z :: zs, h, k => by
    simp only [less] at h k ⊢
    rcases h with h | ⟨h, h'⟩ <;> rcases k with k | ⟨k, k'⟩
    · left; omega
    · left; omega
    · left; omega
    · right; exact ⟨by omega, less_trans h' k'⟩
theorem less_all : ∀ {a b}, a.length = b.length → ¬ less a b → ¬ less b a → a = b
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | x :: xs, y :: ys, h, k, l => by
    simp only [less, not_or, not_and] at k l
    have e : x.val = y.val := by omega
    have e' : x = y := by scalar_tac
    rw [e', less_all (by simpa using h) (k.2 e) (l.2 e.symm)]

/-- `a` is served before `b`. -/
def first (a b : auction.Bid) : Prop :=
  b.max_price_num.val < a.max_price_num.val ∨ a.max_price_num.val = b.max_price_num.val ∧
    (less a.bidder_id.val b.bidder_id.val ∨ a.bidder_id.val = b.bidder_id.val ∧
      (b.quantity.val < a.quantity.val ∨ a.quantity.val = b.quantity.val ∧ b.deposit.val < a.deposit.val))
theorem first_not {a b} (h : first a b) : ¬ first b a := by
  unfold first at *
  rintro (k | ⟨k, k' | ⟨k', k''⟩⟩)
  · omega
  · rcases h with h | ⟨_, h | ⟨h, _⟩⟩
    · omega
    · exact less_not h k'
    · rw [h] at k'; exact less_not k' k'
  · rcases h with h | ⟨_, h | ⟨_, h⟩⟩
    · omega
    · rw [k'] at h; exact less_not h h
    · omega
theorem first_trans {a b c} (h : first a b) (k : first b c) : first a c := by
  unfold first at *
  rcases h with h | ⟨h, h'⟩
  · left; omega
  rcases k with k | ⟨k, k'⟩
  · left; omega
  right; refine ⟨by omega, ?_⟩
  rcases h' with h' | ⟨h', h''⟩
  · left; rcases k' with k' | ⟨k', _⟩
    · exact less_trans h' k'
    · rwa [← k']
  · rcases k' with k' | ⟨k', k''⟩
    · left; rwa [h']
    · right; exact ⟨h'.trans k', by omega⟩
/-- Of any two bids one is served first, unless they are the same. -/
theorem first_all {a b : auction.Bid} (h : ¬ first a b) (k : ¬ first b a) : a = b := by
  have ids : a.bidder_id.val.length = b.bidder_id.val.length := by simp
  unfold first at h k
  simp only [not_or, not_and] at h k
  have p : a.max_price_num.val = b.max_price_num.val := by omega
  have i := less_all ids (h.2 p).1 (k.2 p.symm).1
  have q : a.quantity.val = b.quantity.val := by have := ((h.2 p).2 i).1; have := ((k.2 p.symm).2 i.symm).1; omega
  have d : a.deposit.val = b.deposit.val := by have := ((h.2 p).2 i).2 q; have := ((k.2 p.symm).2 i.symm).2 q.symm; omega
  cases a; cases b
  simp only [auction.Bid.mk.injEq] at *
  exact ⟨(Aeneas.Std.Array.eq_iff _ _).2 i, by scalar_tac, by scalar_tac, by scalar_tac⟩
/-- `b` isn't served before `a`. -/
def fine (a b : auction.Bid) : Prop := ¬ first b a
theorem fine_trans {a b c} (h : fine a b) (k : fine b c) : fine a c := by
  intro l
  by_cases e : first c b
  · exact k e
  by_cases e' : first b c
  · exact h (first_trans e' l)
  · exact h (first_all e e' ▸ l)

theorem id_less_says (a b : Array U8 32#usize) : auction.id_less a b ⦃ r => r = true ↔ less a.val b.val ⦄ := by
  unfold auction.id_less auction.id_less_loop
  have la : a.val.length = 32 := by simp
  have lb : b.val.length = 32 := by simp
  apply loop.spec_decr_nat (measure := fun (i : Usize) => 32 - i.val)
    (inv := fun (i : Usize) => less a.val b.val ↔ less (a.val.drop i.val) (b.val.drop i.val))
  · intro i h
    simp only [auction.id_less_loop.body]
    split
    · rename_i g
      have g : i.val < 32 := by scalar_tac
      rw [List.drop_eq_getElem_cons (by omega : i.val < a.val.length), List.drop_eq_getElem_cons (by omega : i.val < b.val.length), less] at h
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      have ex : a.val[i.val] = x := by rw [hx]
      have ey : b.val[i.val] = y := by rw [hy]
      rw [ex, ey] at h
      split
      · rename_i n
        have n : x.val ≠ y.val := differ n
        simp only [WP.spec_ok, decide_eq_true_eq, h, n, false_and, or_false]
        scalar_tac
      · rename_i n
        have n : x.val = y.val := alike n
        step as ⟨j, hj⟩
        refine ⟨?_, by omega⟩
        rw [h, hj]; simp [n]
    · rename_i g
      have g : 32 ≤ i.val := by scalar_tac
      rw [List.drop_eq_nil_of_le (by omega : a.val.length ≤ i.val)] at h
      simp only [WP.spec_ok, h, less]; simp
  · simp

theorem precedes_says (a b : auction.Bid) : auction.precedes a b ⦃ r => r = true ↔ first a b ⦄ := by
  unfold auction.precedes
  split
  · rename_i n
    have n : a.max_price_num.val ≠ b.max_price_num.val := differ n
    simp only [WP.spec_ok, decide_eq_true_eq, first, n, false_and, or_false]; scalar_tac
  rename_i n
  have n : a.max_price_num.val = b.max_price_num.val := alike n
  step with id_less_says as ⟨x, hx⟩
  split
  · rename_i y; simp only [WP.spec_ok, first]; simp [n, hx.1 y]
  rename_i y
  have y : ¬ less a.bidder_id.val b.bidder_id.val := fun z => y (hx.2 z)
  step with id_less_says as ⟨x', hx'⟩
  split
  · rename_i z
    have z := hx'.1 z
    have : ¬ a.bidder_id.val = b.bidder_id.val := fun e => by rw [e] at z; exact less_not z z
    simp only [WP.spec_ok, first]; simp [n, y, this]
  rename_i z
  have z : ¬ less b.bidder_id.val a.bidder_id.val := fun w => z (hx'.2 w)
  have i := less_all (by simp) y z
  split
  · rename_i q
    have q : a.quantity.val ≠ b.quantity.val := differ q
    simp only [WP.spec_ok, decide_eq_true_eq, first, n, i, q, less_self]; simp
  · rename_i q
    have q : a.quantity.val = b.quantity.val := alike q
    simp only [WP.spec_ok, decide_eq_true_eq, first, n, i, q, less_self]; simp

/-! ## The order in which they are served -/
theorem put_says (out : alloc.vec.Vec auction.Bid) (j : Usize) (l : List auction.Bid) (x : auction.Bid)
    (e : out.val = l ++ [x]) (hj : j.val = l.length) (so : l.Pairwise fine) :
    auction.sorted_loop0_loop0 out j ⦃ r => r.val.Perm out.val ∧ r.val.Pairwise fine ⦄ := by
  unfold auction.sorted_loop0_loop0
  apply loop.spec_decr_nat (measure := fun (s : alloc.vec.Vec auction.Bid × Usize) => s.2.val)
    (inv := fun (s : alloc.vec.Vec auction.Bid × Usize) => s.1.val.Perm out.val ∧ ∃ a b, s.1.val = a ++ x :: b ∧ s.2.val = a.length ∧
      (a ++ b).Pairwise fine ∧ ∀ y ∈ b, first x y)
  · rintro ⟨v, i⟩ ⟨pe, a, b, ev, hi, sab, xb⟩
    simp only at pe ev hi
    simp only [auction.sorted_loop0_loop0.body]
    have whole : (∀ z ∈ a, fine z x) → v.val.Pairwise fine := by
      intro za
      rw [ev, List.pairwise_append, List.pairwise_cons]
      rw [List.pairwise_append] at sab
      refine ⟨sab.1, ⟨fun y hy => first_not (xb y hy), sab.2.1⟩, fun z hz w hw => ?_⟩
      rcases List.mem_cons.1 hw with h | h
      · rw [h]; exact za z hz
      · exact sab.2.2 z hz w h
    split
    · rename_i g
      have g : 0 < i.val := by scalar_tac
      obtain ⟨a', y, ea⟩ : ∃ a' y, a = a' ++ [y] := ⟨a.dropLast, a.getLast (by rintro rfl; have : i.val = 0 := hi; omega), (List.dropLast_append_getLast _).symm⟩
      subst ea
      simp only [List.length_append, List.length_cons, List.length_nil] at hi
      have lv : v.val.length = a'.length + 2 + b.length := by rw [ev]; simp; omega
      step as ⟨p, hp⟩
      step as ⟨k, hk⟩
      have hk : k.val = a'.length := by omega
      step as ⟨q, hq⟩
      have ep : p = x := by rw [hp]; simp [ev, hi]
      have eq : q = y := by rw [hq]; simp [ev, hk]
      subst ep eq
      step with precedes_says as ⟨r, hr⟩
      split
      · rename_i t
        have t := hr.1 t
        have swap : (v.val.set k.val p).set i.val q = a' ++ p :: q :: b := by
          rw [ev, hk, show i.val = a'.length + 1 by omega]; simp [List.set_append]
        step as ⟨w, hw⟩
        have ew : w = q := by rw [hw, hq]
        step as ⟨m1, back, h1, h2⟩
        have len2 : i.val < (back p).val.length := by rw [h2, alloc.vec.Vec.set_val_eq, List.length_set]; omega
        step as ⟨m2, back2, h3, h4⟩
        have en : (back2 w).val = a' ++ p :: q :: b := by
          rw [h4, h2, ew]; simp only [alloc.vec.Vec.set_val_eq]; exact swap
        refine ⟨?_, ⟨a', q :: b, en, hk, by simpa using sab, fun y hy => ?_⟩, by omega⟩
        · refine List.Perm.trans ?_ pe
          rw [en, ev, List.append_assoc]
          exact List.Perm.append_left a' (List.Perm.swap q p b)
        · rcases List.mem_cons.1 hy with h | h
          · rw [h]; exact t
          · exact xb y h
      · rename_i t
        have t : ¬ first p q := fun z => t (hr.2 z)
        simp only [WP.spec_ok]
        refine ⟨pe, whole fun z hz => ?_⟩
        rcases List.mem_append.1 hz with h | h
        · rw [List.pairwise_append] at sab
          have := (List.pairwise_append.1 sab.1).2.2 z h q (by simp)
          exact fine_trans this t
        · simp at h; rw [h]; exact t
    · rename_i g
      have g : i.val = 0 := by scalar_tac
      have : a = [] := List.length_eq_zero_iff.1 (by omega)
      simp only [WP.spec_ok]
      exact ⟨pe, whole (by simp [this])⟩
  · exact ⟨List.Perm.refl _, l, [], by simpa using e, hj, by simpa using so, by simp⟩
/-- Every bid that came is there once, and each before all that are served after it. -/
theorem sorted_says (bids : Slice auction.Bid) : auction.sorted bids ⦃ r => r.val.Perm bids.val ∧ r.val.Pairwise fine ⦄ := by
  unfold auction.sorted auction.sorted_loop0
  have room := bids.property
  apply loop.spec_decr_nat (measure := fun (s : alloc.vec.Vec auction.Bid × Usize) => bids.val.length - s.2.val)
    (inv := fun (s : alloc.vec.Vec auction.Bid × Usize) => s.2.val ≤ bids.val.length ∧ s.1.val.Perm (bids.val.take s.2.val) ∧ s.1.val.Pairwise fine)
  · rintro ⟨v, i⟩ ⟨hi, pe, so⟩
    simp only at hi pe so
    simp only [auction.sorted_loop0.body]
    have lv : v.val.length = i.val := by rw [pe.length_eq, List.length_take]; omega
    split
    · rename_i g
      have g : i.val < bids.val.length := by scalar_tac
      step as ⟨b, hb⟩
      step as ⟨v1, hv1⟩
      step with put_says v1 i v.val b (by simpa using hv1) lv.symm so as ⟨v2, h2, h3⟩
      step as ⟨j, hj⟩
      refine ⟨by omega, ?_, h3, by omega⟩
      rw [hj, List.take_succ_eq_append_getElem g]
      have : bids.val[i.val] = b := by rw [hb]
      rw [this]
      refine h2.trans ?_
      rw [hv1]
      exact List.Perm.append_right _ pe
    · rename_i g
      have g : i.val = bids.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [g, List.take_length] at pe
      exact ⟨pe, so⟩
  · simp
theorem one_order {a b : List auction.Bid} (p : a.Perm b) (ha : a.Pairwise fine) (hb : b.Pairwise fine) : a = b :=
  List.Perm.eq_of_pairwise (fun x y _ _ h k => first_all k h) ha hb p

/-! ## What a round comes to -/

/-- What `n` cost at that price, rounded up. -/
def worth (n p : Nat) : Nat := (n * p + 999999) / 1000000
theorem worth_mono {n m p q : Nat} (h : n ≤ m) (k : p ≤ q) : worth n p ≤ worth m q :=
  Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul h k) _)
theorem worth_none (p) : worth 0 p = 0 := by simp [worth]
/-- It is for something, and the deposit covers it. -/
abbrev good (b : auction.Bid) : Prop := 0 < b.quantity.val ∧ 0 < b.max_price_num.val ∧ worth b.quantity.val b.max_price_num.val ≤ b.deposit.val
/-- What a bid gets while there are `n` left. -/
def fill (n : Nat) (b : auction.Bid) : Nat := if good b then min b.quantity.val n else 0
def fills : Nat → List auction.Bid → List Nat
  | _, [] => []
  | n, b :: bs => fill n b :: fills (n - fill n b) bs
/-- The price of the last who gets something. -/
def price : Nat → Nat → List auction.Bid → Nat
  | _, p, [] => p
  | n, p, b :: bs => price (n - fill n b) (if 0 < fill n b then b.max_price_num.val else p) bs
/-- What each has of it: the bidder, how much, what it costs and what goes back. -/
def each (p : Nat) (b : auction.Bid) (n : Nat) : List U8 × Nat × Nat × Nat := (b.bidder_id.val, n, worth n p, b.deposit.val - worth n p)
def view (x : auction.Allocation) : List U8 × Nat × Nat × Nat := (x.bidder_id.val, x.filled_qty.val, x.cost.val, x.refund.val)

theorem fills_length : ∀ n l, (fills n l).length = l.length
  | _, [] => rfl
  | n, b :: bs => by simp [fills, fills_length]
theorem price_low : ∀ {l : List auction.Bid} {n p : Nat}, l.Pairwise fine → (∀ b ∈ l, b.max_price_num.val ≤ p) → price n p l ≤ p
  | [], _, _, _, _ => Nat.le_refl _
  | b :: bs, n, p, so, h => by
    rw [List.pairwise_cons] at so
    have hb := h b (by simp)
    simp only [price]; split
    · refine Nat.le_trans (price_low so.2 fun c hc => ?_) hb
      have := so.1 c hc; unfold fine first at this; omega
    · exact price_low so.2 fun c hc => h c (by simp [hc])
/-- Whoever gets something offered at least the price, and gets no more than they asked for. -/
theorem winners : ∀ {l : List auction.Bid} {n p : Nat}, l.Pairwise fine → ∀ x ∈ l.zip (fills n l), 0 < x.2 →
    price n p l ≤ x.1.max_price_num.val ∧ x.2 ≤ x.1.quantity.val ∧ good x.1
  | [], _, _, _, x, hx, _ => by simp [fills] at hx
  | b :: bs, n, p, so, x, hx, pos => by
    rw [List.pairwise_cons] at so
    simp only [fills, List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with e | hx
    · subst e
      simp only at pos ⊢
      have g : good b := by by_contra c; simp [fill, c] at pos
      refine ⟨?_, by unfold fill; rw [if_pos g]; exact Nat.min_le_left .., g⟩
      simp only [price, pos, if_true]
      exact price_low so.2 fun c hc => by have := so.1 c hc; unfold fine first at this; omega
    · simp only [price]; exact winners so.2 x hx pos
theorem no_more : ∀ (l : List auction.Bid) (n : Nat), (fills n l).sum ≤ n
  | [], _ => Nat.zero_le _
  | b :: bs, n => by
    have := no_more bs (n - fill n b)
    have : fill n b ≤ n := by unfold fill; split; · exact Nat.min_le_right ..
                              · exact Nat.zero_le _
    simp only [fills, List.sum_cons]; omega
theorem none_left : ∀ (l : List auction.Bid), ∀ x ∈ l.zip (fills 0 l), x.2 = 0
  | [], x, hx => by simp [fills] at hx
  | b :: bs, x, hx => by
    simp only [fills, List.zip_cons_cons, List.mem_cons] at hx
    have z : fill 0 b = 0 := by unfold fill; split <;> simp
    rcases hx with e | hx
    · rw [e]; exact z
    · rw [z] at hx; exact none_left bs x hx
/-- As long as somebody who is served first has less than they asked for, nobody after them has anything. -/
theorem in_turn : ∀ (l : List auction.Bid) (n : Nat), (l.zip (fills n l)).Pairwise fun x y => good x.1 → x.2 < x.1.quantity.val → y.2 = 0
  | [], _ => by simp [fills]
  | b :: bs, n => by
    simp only [fills, List.zip_cons_cons, List.pairwise_cons]
    refine ⟨fun y hy g h => ?_, in_turn bs _⟩
    have e : fill n b = min b.quantity.val n := by simp [fill, g]
    rw [show n - fill n b = 0 by omega] at hy
    exact none_left bs y hy

theorem scale_val : auction.PRICE_SCALE.val = 1000000 := by simp [auction.PRICE_SCALE]
theorem costs_says (n p : U64) : auction.ceil_cost n p ⦃ c => c.val = worth n.val p.val ⦄ := by
  unfold auction.ceil_cost
  have square : U64.max * U64.max + 1000000 ≤ U128.max := by simp [U64.max, U128.max, U64.numBits, U128.numBits]
  have fits : n.val * p.val ≤ U64.max * U64.max := Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
  step as ⟨s, hs⟩
  have es : s.val = 1000000 := by rw [hs]; simpa using scale_val
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have ea : a.val = n.val := by rw [ha]; simp
  have eb : b.val = p.val := by rw [hb]; simp
  have m : a.val * b.val ≤ U128.max := by rw [ea, eb]; omega
  step as ⟨x, hx⟩
  rw [ea, eb] at hx
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  step as ⟨w, hw⟩
  rw [hw, es, worth]; congr 1; omega
theorem counts_says (b : auction.Bid) : auction.counts b ⦃ r => r = true ↔ good b ⦄ := by
  unfold auction.counts
  split
  · rename_i h; have h : 0 < b.quantity.val := by scalar_tac
    split
    · rename_i k; have k : 0 < b.max_price_num.val := by scalar_tac
      step with costs_says as ⟨c, hc⟩
      simp only [good, h, k, true_and, ← hc, decide_eq_true_eq]; scalar_tac
    · rename_i k; have k : b.max_price_num.val = 0 := by scalar_tac
      simp [good, k]
  · rename_i h; have h : b.quantity.val = 0 := by scalar_tac
    simp [good, h]

theorem served_says (o : alloc.vec.Vec auction.Bid) (supply : U64) :
    auction.clear_uniform_batch_loop0 o supply 0#u64 (alloc.vec.Vec.new U64) 0#usize ⦃ r =>
      r.1.val = price supply.val 0 o.val ∧ r.2.val.map (·.val) = fills supply.val o.val ⦄ := by
  unfold auction.clear_uniform_batch_loop0
  have room := o.property
  apply loop.spec_decr_nat (measure := fun (s : U64 × U64 × alloc.vec.Vec U64 × Usize) => o.val.length - s.2.2.2.val)
    (inv := fun (s : U64 × U64 × alloc.vec.Vec U64 × Usize) => s.2.2.1.val.length = s.2.2.2.val ∧ s.2.2.2.val ≤ o.val.length ∧
      price s.1.val s.2.1.val (o.val.drop s.2.2.2.val) = price supply.val 0 o.val ∧
      s.2.2.1.val.map (·.val) ++ fills s.1.val (o.val.drop s.2.2.2.val) = fills supply.val o.val)
  · rintro ⟨n, p, f, k⟩ ⟨lf, hk, hp, hf⟩
    simp only at lf hk hp hf
    simp only [auction.clear_uniform_batch_loop0.body]
    split
    · rename_i g
      have g : k.val < o.val.length := by scalar_tac
      step as ⟨b, hb⟩
      rw [List.drop_eq_getElem_cons g, show o.val[k.val] = b from hb.symm] at hp hf
      simp only [price, fills] at hp hf
      have took : (if n > 0#u64 then do
            let x ← auction.counts b
            if x then do
              let fill1 ← if b.quantity <= n then ok b.quantity else ok n
              let left2 ← n - fill1
              ok (left2, b.max_price_num, fill1)
            else ok (n, p, 0#u64)
          else ok (n, p, 0#u64)) ⦃ (t : U64 × U64 × U64) => t.1.val = n.val - fill n.val b ∧
            t.2.1.val = (if 0 < fill n.val b then b.max_price_num.val else p.val) ∧ t.2.2.val = fill n.val b ⦄ := by
        split
        · rename_i pos; have pos : 0 < n.val := by scalar_tac
          step with counts_says as ⟨x, hx⟩
          split
          · rename_i y; have y := hx.1 y
            have pick : (if b.quantity <= n then ok b.quantity else ok n) ⦃ (z : U64) => z.val = fill n.val b ⦄ := by
              unfold fill; rw [if_pos y]; split <;> simp only [WP.spec_ok] <;> scalar_tac
            have some : 0 < fill n.val b := by unfold fill; rw [if_pos y]; exact Nat.lt_min.2 ⟨y.1, pos⟩
            have most : fill n.val b ≤ n.val := by unfold fill; rw [if_pos y]; exact Nat.min_le_right ..
            step with pick as ⟨z, hz⟩
            step as ⟨w, hw⟩
            rw [if_pos some]
            exact ⟨by omega, rfl, hz⟩
          · rename_i y; have y : ¬ good b := fun c => y (hx.2 c)
            have : fill n.val b = 0 := by unfold fill; rw [if_neg y]
            simp [this]
        · rename_i pos; have pos : n.val = 0 := by scalar_tac
          have : fill n.val b = 0 := by unfold fill; split <;> simp [pos]
          simp [this]
      step with took as ⟨n1, p1, x, h1, h2, h3⟩
      step as ⟨f1, hf1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by rw [hf1]; simp; omega, by omega, ?_, ?_, by omega⟩
      · rw [hk1, h1, h2]; exact hp
      · rw [hk1, hf1, h1]; simp only [List.map_append, List.map_cons, List.map_nil, h3, List.append_assoc, List.singleton_append]; exact hf
    · rename_i g
      have g : k.val = o.val.length := by scalar_tac
      rw [g, List.drop_length] at hp hf
      simp only [price, fills, List.append_nil] at hp hf
      simp only [WP.spec_ok]; exact ⟨hp, hf⟩
  · simp

/-- What everybody has in the end, if nobody owes more than they paid in. -/
theorem shares_says (o : alloc.vec.Vec auction.Bid) (p : U64) (f : alloc.vec.Vec U64) (len : f.val.length = o.val.length)
    (covered : ∀ k (h : k < o.val.length), worth f.val[k].val p.val ≤ o.val[k].deposit.val) :
    auction.clear_uniform_batch_loop1 o p f (alloc.vec.Vec.new auction.Allocation) 0#usize ⦃ r =>
      r.val.map view = List.zipWith (each p.val) o.val (f.val.map (·.val)) ⦄ := by
  unfold auction.clear_uniform_batch_loop1
  have room := o.property
  apply loop.spec_decr_nat (measure := fun (s : alloc.vec.Vec auction.Allocation × Usize) => o.val.length - s.2.val)
    (inv := fun (s : alloc.vec.Vec auction.Allocation × Usize) => s.1.val.length = s.2.val ∧ s.2.val ≤ o.val.length ∧
      s.1.val.map view ++ List.zipWith (each p.val) (o.val.drop s.2.val) ((f.val.map (·.val)).drop s.2.val) = List.zipWith (each p.val) o.val (f.val.map (·.val)))
  · rintro ⟨r, k⟩ ⟨lr, hk, hr⟩
    simp only at lr hk hr
    simp only [auction.clear_uniform_batch_loop1.body]
    split
    · rename_i g
      have g : k.val < o.val.length := by scalar_tac
      have g' : k.val < (f.val.map (·.val)).length := by simp; omega
      have cov := covered k.val g
      step as ⟨b, hb⟩
      step as ⟨n, hn⟩
      rw [List.drop_eq_getElem_cons g, List.drop_eq_getElem_cons g', List.zipWith_cons_cons, List.getElem_map, show o.val[k.val] = b from hb.symm,
        show f.val[k.val] = n from hn.symm] at hr
      rw [show o.val[k.val] = b from hb.symm, show f.val[k.val] = n from hn.symm] at cov
      step with costs_says as ⟨c, hc⟩
      step as ⟨back, hback⟩
      step as ⟨r1, hr1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by rw [hr1]; simp; omega, by omega, ?_, by omega⟩
      rw [hk1, hr1, List.map_append, List.append_assoc, ← hr]
      congr 1
      simp only [List.map_cons, List.map_nil, List.singleton_append, view, each, hc]
      congr 4; omega
    · rename_i g
      have g : k.val = o.val.length := by scalar_tac
      rw [g, List.drop_length] at hr
      simp only [WP.spec_ok]; simpa using hr
  · simp

/-- A round always ends, for any bids and any deposits, and comes to this: the bids in their order, each with what is left for it, all at the one price. -/
theorem round_says (supply : U64) (bids : Slice auction.Bid) : auction.clear_uniform_batch supply bids ⦃ r => ∃ o : List auction.Bid,
    o.Perm bids.val ∧ o.Pairwise fine ∧ r.1.val = price supply.val 0 o ∧
    r.2.val.map view = List.zipWith (each r.1.val) o (fills supply.val o) ⦄ := by
  unfold auction.clear_uniform_batch
  step with sorted_says as ⟨o, pe, so⟩
  step with served_says as ⟨p, f, hp, hf⟩
  have len : f.val.length = o.val.length := by have := congrArg List.length hf; simpa [fills_length] using this
  have cov : ∀ k (h : k < o.val.length), worth f.val[k].val p.val ≤ o.val[k].deposit.val := by
    intro k h
    by_cases z : f.val[k].val = 0
    · rw [z, worth_none]; exact Nat.zero_le _
    · have lk : k < (o.val.zip (fills supply.val o.val)).length := by simp [fills_length, h]
      have w := winners (p := 0) so _ (List.getElem_mem lk)
      have e : (fills supply.val o.val)[k]'(by simpa [fills_length] using h) = f.val[k].val := by simp only [← hf, List.getElem_map]
      simp only [List.getElem_zip, e, ← hp] at w
      have w := w (by omega)
      exact Nat.le_trans (worth_mono w.2.1 w.1) w.2.2.2.2
  step with shares_says o p f len cov as ⟨r, hr⟩
  exact ⟨o.val, pe, so, hp, by rw [hr, hf]⟩

/-! ## The laws -/
theorem told {α : Type} {x : Result α} {a : α} {p : α → Prop} (e : x = ok a) (s : WP.spec x p) : p a := by
  rw [e] at s; simpa using s
theorem ends {α : Type} {x : Result α} {p : α → Prop} (h : WP.spec x p) : ∃ y, x = ok y ∧ p y := by
  cases x <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]

theorem sold : ∀ (p : Nat) (o : List auction.Bid) (f : List Nat), f.length = o.length → ((List.zipWith (each p) o f).map (·.2.1)).sum = f.sum
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h
  | p, b :: bs, n :: ns, h => by
    have := sold p bs ns (by simpa using h)
    simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, this]; rfl
/-- No more is sold than there is. -/
theorem never_oversold {supply : U64} {bids : Slice auction.Bid} {r} (e : auction.clear_uniform_batch supply bids = ok r) :
    (r.2.val.map (·.filled_qty.val)).sum ≤ supply.val := by
  obtain ⟨o, -, -, -, h⟩ := told e (round_says supply bids)
  have : r.2.val.map (·.filled_qty.val) = (r.2.val.map view).map (·.2.1) := by simp [view]
  rw [this, h, sold _ _ _ (fills_length ..)]
  exact no_more o supply.val

/-- Each share is that of a bid that was made. It isn't more than was asked for, each pays the one price, which isn't above what they offered, and has the rest of the deposit back.
Whoever gets nothing pays nothing. -/
theorem fair_to_each {supply : U64} {bids : Slice auction.Bid} {r} (e : auction.clear_uniform_batch supply bids = ok r) :
    ∀ x ∈ r.2.val, ∃ b ∈ bids.val, x.bidder_id = b.bidder_id ∧ x.filled_qty.val ≤ b.quantity.val ∧ x.cost.val = worth x.filled_qty.val r.1.val ∧
      x.cost.val + x.refund.val = b.deposit.val ∧ (0 < x.filled_qty.val → r.1.val ≤ b.max_price_num.val) ∧ (x.filled_qty.val = 0 → x.cost.val = 0) := by
  obtain ⟨o, pe, so, hp, h⟩ := told e (round_says supply bids)
  intro x hx
  have hv : view x ∈ List.zipWith (each r.1.val) o (fills supply.val o) := by rw [← h]; exact List.mem_map_of_mem hx
  rw [← List.map_uncurry_zip_eq_zipWith, List.mem_map] at hv
  obtain ⟨⟨b, n⟩, hz, hv⟩ := hv
  simp only [Function.uncurry, each, view, Prod.mk.injEq] at hv
  obtain ⟨h1, h2, h3, h4⟩ := hv
  refine ⟨b, pe.mem_iff.1 (List.of_mem_zip hz).1, (Aeneas.Std.Array.eq_iff _ _).2 h1.symm, ?_⟩
  rw [← h2, ← h3, ← h4]
  by_cases z : n = 0
  · subst z; simp [worth_none]
  · have w := winners (p := 0) so _ hz (by simp only; omega)
    rw [← hp] at w
    have : worth n r.1.val ≤ b.deposit.val := Nat.le_trans (worth_mono w.2.1 w.1) w.2.2.2.2
    exact ⟨w.2.1, rfl, by omega, fun _ => w.1, fun c => absurd c z⟩

theorem paid_back : ∀ (p : Nat) (o : List auction.Bid) (f : List Nat), f.length = o.length → (∀ x ∈ o.zip f, worth x.2 p ≤ x.1.deposit.val) →
    ((List.zipWith (each p) o f).map (fun x => x.2.2.1 + x.2.2.2)).sum = (o.map (·.deposit.val)).sum
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, h, _ => by simp at h
  | _, _ :: _, [], h, _ => by simp at h
  | p, b :: bs, n :: ns, h, c => by
    have := paid_back p bs ns (by simpa using h) fun x hx => c x (by simp [hx])
    have d := c (b, n) (by simp)
    simp only at d
    simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, this, each]; omega
/-- All that was paid in goes to the seller or back, to the last unit. -/
theorem nothing_lost {supply : U64} {bids : Slice auction.Bid} {r} (e : auction.clear_uniform_batch supply bids = ok r) :
    (r.2.val.map fun x => x.cost.val + x.refund.val).sum = (bids.val.map (·.deposit.val)).sum := by
  obtain ⟨o, pe, so, hp, h⟩ := told e (round_says supply bids)
  have : (r.2.val.map fun x => x.cost.val + x.refund.val) = (r.2.val.map view).map fun x => x.2.2.1 + x.2.2.2 := by simp [view]
  rw [this, h, paid_back _ _ _ (fills_length ..) ?_]
  · exact (pe.map _).sum_eq
  · rintro ⟨b, n⟩ hx
    by_cases z : n = 0
    · subst z; simp [worth_none]
    · have w := winners (p := 0) so _ hx (by simp only; omega)
      rw [← hp] at w
      exact Nat.le_trans (worth_mono w.2.1 w.1) w.2.2.2.2

theorem view_one {x y : auction.Allocation} (h : view x = view y) : x = y := by
  simp only [view, Prod.mk.injEq] at h
  cases x; cases y
  simp only [auction.Allocation.mk.injEq] at *
  exact ⟨(Aeneas.Std.Array.eq_iff _ _).2 h.1, UScalar.eq_of_val_eq h.2.1, UScalar.eq_of_val_eq h.2.2.1, UScalar.eq_of_val_eq h.2.2.2⟩
/-- In whatever order the bids come in, a round comes to the same, share by share. So nobody gains by being early or late, nor whoever orders the entries. -/
theorem order_never_counts (supply : U64) {a b : Slice auction.Bid} (p : a.val.Perm b.val) :
    auction.clear_uniform_batch supply a = auction.clear_uniform_batch supply b := by
  obtain ⟨r, er, o, pe, so, hp, h⟩ := ends (round_says supply a)
  obtain ⟨r', er', o', pe', so', hp', h'⟩ := ends (round_says supply b)
  have eo : o = o' := one_order (pe.trans (p.trans pe'.symm)) so so'
  subst eo
  have e1 : r.1 = r'.1 := UScalar.eq_of_val_eq (hp.trans hp'.symm)
  rw [← e1, ← h] at h'
  have e2 : r'.2.val = r.2.val := List.map_injective_iff.2 (fun _ _ => view_one) h'
  have e3 : r.2 = r'.2 := (alloc.vec.Vec.eq_iff _ _).2 e2.symm
  rw [er, er', Prod.ext e1 e3]
/-- Nobody is passed over: while somebody whose bid counts has less than they asked for, nobody served after them, who offers no more, has anything. -/
theorem nobody_passed_over {supply : U64} {bids : Slice auction.Bid} {r} (e : auction.clear_uniform_batch supply bids = ok r) :
    ∃ o : List auction.Bid, o.Perm bids.val ∧ o.Pairwise fine ∧ r.2.val.map (·.filled_qty.val) = fills supply.val o ∧
      (o.zip (fills supply.val o)).Pairwise fun x y => good x.1 → x.2 < x.1.quantity.val → y.2 = 0 := by
  obtain ⟨o, pe, so, -, h⟩ := told e (round_says supply bids)
  refine ⟨o, pe, so, ?_, in_turn o _⟩
  have : r.2.val.map (·.filled_qty.val) = (r.2.val.map view).map (·.2.1) := by simp [view]
  rw [this, h]
  exact List.ext_getElem (by simp [fills_length]) fun i h1 h2 => by simp [each]

#print axioms round_says
#print axioms never_oversold
#print axioms fair_to_each
#print axioms nothing_lost
#print axioms order_never_counts
#print axioms nobody_passed_over
#print axioms costs_says
#print axioms first_all
#print axioms first_trans
/-- Whoever opened their bid loses nothing by it, and whoever didn't no more than was said, and never more than they paid in. -/
theorem forfeit_says (quantity : U64) (deposit forfeit : U128) : auction.forfeited quantity deposit forfeit ⦃ r =>
    (0 < quantity.val → r.val = 0) ∧ (quantity.val = 0 → r.val = min deposit.val forfeit.val) ⦄ := by
  unfold auction.forfeited
  split
  · simp only [WP.spec_ok]; constructor <;> intro _ <;> scalar_tac
  · split <;> simp only [WP.spec_ok] <;> constructor <;> intro _ <;> scalar_tac
end AuctionProof
#print axioms AuctionProof.forfeit_says
