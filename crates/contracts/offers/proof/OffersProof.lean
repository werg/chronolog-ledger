import Offers
/-! Whose turn it is, and who loses a bond, proved about the Rust itself: `Offers` is made from `src/lib.rs`. -/
open Aeneas Aeneas.Std Result
namespace OffersProof

/-! ## Who comes before whom -/
/-- It was opened, and isn't less than what was asked for. -/
def good (least : Nat) (o : offers.Offer) : Prop := o.opened = true ∧ least ≤ o.amount.val
/-- That the offer at this place counts. -/
def Good (l : List offers.Offer) (least k : Nat) : Prop := ∃ o, l[k]? = some o ∧ good least o
/-- How much is offered at this place. -/
def amt (l : List offers.Offer) (k : Nat) : Nat := (l[k]?.map (·.amount.val)).getD 0
/-- The one at `a` has its turn before the one at `b`: it offers more, or as much and was there earlier. -/
def first (l : List offers.Offer) (a b : Nat) : Prop := amt l b < amt l a ∨ amt l a = amt l b ∧ a < b
theorem first_self (l a) : ¬ first l a a := by unfold first; omega
theorem first_trans {l a b c} (h : first l a b) (k : first l b c) : first l a c := by unfold first at *; omega
theorem first_all {l a b} (h : a ≠ b) : first l a b ∨ first l b a := by unfold first; omega

open Classical in
/-- Those who have their turn before the one at `i`, of the first `n`. -/
noncomputable def ahead (l : List offers.Offer) (least i n : Nat) : Finset Nat := (Finset.range n).filter fun k => Good l least k ∧ first l k i
open Classical in
/-- Those whose offers count, of the first `n`. -/
noncomputable def standing (l : List offers.Offer) (least n : Nat) : Finset Nat := (Finset.range n).filter (Good l least)
theorem in_ahead {l least i n k} : k ∈ ahead l least i n ↔ k < n ∧ Good l least k ∧ first l k i := by simp [ahead]
theorem in_standing {l least n k} : k ∈ standing l least n ↔ k < n ∧ Good l least k := by simp [standing]
theorem ahead_next (l least i n) (p : Good l least n ∧ first l n i) : (ahead l least i (n + 1)).card = (ahead l least i n).card + 1 := by
  classical
  have e : ahead l least i (n + 1) = insert n (ahead l least i n) := by ext k; simp only [Finset.mem_insert, in_ahead]; constructor
                                                                        · rintro ⟨a, b⟩; by_cases c : k = n
                                                                          · exact .inl c
                                                                          · exact .inr ⟨by omega, b⟩
                                                                        · rintro (rfl | ⟨a, b⟩)
                                                                          · exact ⟨by omega, p⟩
                                                                          · exact ⟨by omega, b⟩
  rw [e, Finset.card_insert_of_notMem (by simp [in_ahead])]
theorem ahead_same (l least i n) (p : ¬ (Good l least n ∧ first l n i)) : ahead l least i (n + 1) = ahead l least i n := by
  ext k; simp only [in_ahead]
  constructor
  · rintro ⟨a, b⟩; by_cases c : k = n
    · exact absurd (c ▸ b) p
    · exact ⟨by omega, b⟩
  · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
theorem standing_next (l least n) (p : Good l least n) : (standing l least (n + 1)).card = (standing l least n).card + 1 := by
  classical
  have e : standing l least (n + 1) = insert n (standing l least n) := by
    ext k; simp only [Finset.mem_insert, in_standing]
    constructor
    · rintro ⟨a, b⟩; by_cases c : k = n
      · exact .inl c
      · exact .inr ⟨by omega, b⟩
    · rintro (rfl | ⟨a, b⟩)
      · exact ⟨by omega, p⟩
      · exact ⟨by omega, b⟩
  rw [e, Finset.card_insert_of_notMem (by simp [in_standing])]
theorem standing_same (l least n) (p : ¬ Good l least n) : standing l least (n + 1) = standing l least n := by
  ext k; simp only [in_standing]
  constructor
  · rintro ⟨a, b⟩; by_cases c : k = n
    · exact absurd (c ▸ b) p
    · exact ⟨by omega, b⟩
  · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
theorem card_le (s : Finset Nat) (n : Nat) (h : ∀ k ∈ s, k < n) : s.card ≤ n := by
  simpa using Finset.card_le_card (t := Finset.range n) fun k m => Finset.mem_range.2 (h k m)

/-! ## What the Rust says -/
theorem stands_says (o : offers.Offer) (least : U128) : offers.stands o least ⦃ r => r = true ↔ good least.val o ⦄ := by
  unfold offers.stands
  split
  · rename_i h; simp only [WP.spec_ok, decide_eq_true_eq, good, h, true_and]; scalar_tac
  · rename_i h; simp [good, h]
theorem amt_at {l : List offers.Offer} {k : Nat} (h : k < l.length) : amt l k = l[k].amount.val := by simp [amt, h]
theorem good_at {l : List offers.Offer} {least k : Nat} (h : k < l.length) : Good l least k ↔ good least l[k] := by simp [Good, h]
theorem before_says (s : Slice offers.Offer) (a b : Usize) (ha : a.val < s.val.length) (hb : b.val < s.val.length) :
    offers.before s a b ⦃ r => r = true ↔ first s.val a.val b.val ⦄ := by
  unfold offers.before
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have ex : amt s.val a.val = x.amount.val := by rw [amt_at ha, hx]
  have ey : amt s.val b.val = y.amount.val := by rw [amt_at hb, hy]
  split
  · rename_i h
    have h : x.amount.val = y.amount.val := by rw [h]
    simp only [WP.spec_ok, decide_eq_true_eq, first, ex, ey]; scalar_tac
  · rename_i h
    have h : x.amount.val ≠ y.amount.val := fun e => h (UScalar.eq_of_val_eq e)
    simp only [WP.spec_ok, decide_eq_true_eq, first, ex, ey]; scalar_tac
theorem place_says (s : Slice offers.Offer) (i : Usize) (least : U128) (hi : i.val < s.val.length) :
    offers.place s i least ⦃ r => r.val = (ahead s.val least.val i.val s.val.length).card ⦄ := by
  unfold offers.place offers.place_loop
  apply loop.spec_decr_nat (measure := fun (p : Usize × Usize) => s.val.length - p.2.val)
    (inv := fun (p : Usize × Usize) => p.2.val ≤ s.val.length ∧ p.1.val = (ahead s.val least.val i.val p.2.val).card)
  · rintro ⟨n, k⟩ ⟨hk, hn⟩
    simp only at hk hn
    simp only [offers.place_loop.body]
    split
    · rename_i g
      have g : k.val < s.val.length := by scalar_tac
      have few : n.val ≤ k.val := hn ▸ card_le _ _ fun x m => (in_ahead.1 m).1
      have room : s.val.length ≤ Usize.max := by scalar_tac
      step as ⟨o, ho⟩
      step with stands_says as ⟨b, hb⟩
      have hb : b = true ↔ Good s.val least.val k.val := by rw [hb, good_at g, ho]
      by_cases c : b = true
      · simp only [c, if_true]
        step with before_says as ⟨d, hd⟩
        by_cases e : d = true
        · simp only [e, if_true]
          step as ⟨m, hm⟩
          step as ⟨j, hj⟩
          exact ⟨by omega, by rw [hm, hj, ahead_next _ _ _ _ ⟨hb.1 c, hd.1 e⟩, hn], by omega⟩
        · simp only [e, Bool.false_eq_true, if_false]
          step as ⟨j, hj⟩
          exact ⟨by omega, by rw [hj, ahead_same _ _ _ _ fun x => e (hd.2 x.2), hn], by omega⟩
      · simp only [c, Bool.false_eq_true, if_false]
        step as ⟨j, hj⟩
        exact ⟨by omega, by rw [hj, ahead_same _ _ _ _ fun x => c (hb.2 x.1), hn], by omega⟩
    · rename_i g
      have g : k.val = s.val.length := by scalar_tac
      simp only [WP.spec_ok]; rw [hn, g]
  · simp [ahead]
theorem turns_says (s : Slice offers.Offer) (least : U128) : offers.turns s least ⦃ r => r.val = (standing s.val least.val s.val.length).card ⦄ := by
  unfold offers.turns offers.turns_loop
  apply loop.spec_decr_nat (measure := fun (p : Usize × Usize) => s.val.length - p.2.val)
    (inv := fun (p : Usize × Usize) => p.2.val ≤ s.val.length ∧ p.1.val = (standing s.val least.val p.2.val).card)
  · rintro ⟨n, k⟩ ⟨hk, hn⟩
    simp only at hk hn
    simp only [offers.turns_loop.body]
    split
    · rename_i g
      have g : k.val < s.val.length := by scalar_tac
      have few : n.val ≤ k.val := hn ▸ card_le _ _ fun x m => (in_standing.1 m).1
      have room : s.val.length ≤ Usize.max := by scalar_tac
      step as ⟨o, ho⟩
      step with stands_says as ⟨b, hb⟩
      have hb : b = true ↔ Good s.val least.val k.val := by rw [hb, good_at g, ho]
      by_cases c : b = true
      · simp only [c, if_true]
        step as ⟨m, hm⟩
        step as ⟨j, hj⟩
        exact ⟨by omega, by rw [hm, hj, standing_next _ _ _ (hb.1 c), hn], by omega⟩
      · simp only [c, Bool.false_eq_true, if_false]
        step as ⟨j, hj⟩
        exact ⟨by omega, by rw [hj, standing_same _ _ _ fun x => c (hb.2 x), hn], by omega⟩
    · rename_i g
      have g : k.val = s.val.length := by scalar_tac
      simp only [WP.spec_ok]; rw [hn, g]
  · simp [standing]

/-! ## The laws -/
theorem told {α : Type} {x : Result α} {a : α} {p : α → Prop} (e : x = ok a) (s : WP.spec x p) : p a := by rw [e] at s; simpa using s
theorem ends {α : Type} {x : Result α} {p : α → Prop} (h : WP.spec x p) : ∃ y, x = ok y ∧ p y := by
  cases x <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]
theorem good_in {l : List offers.Offer} {least k : Nat} (h : Good l least k) : k < l.length := by
  obtain ⟨o, h, _⟩ := h; exact (List.getElem?_eq_some_iff.1 h).1
theorem ahead_less {l : List offers.Offer} {least a b : Nat} (h : Good l least a) (f : first l a b) : (ahead l least a l.length).card < (ahead l least b l.length).card := by
  apply Finset.card_lt_card
  refine ⟨fun k m => ?_, fun s => ?_⟩
  · obtain ⟨x, y, z⟩ := in_ahead.1 m; exact in_ahead.2 ⟨x, y, first_trans z f⟩
  · exact first_self l a (in_ahead.1 (s (in_ahead.2 ⟨good_in h, h, f⟩))).2.2

/-- **More goes first.** Of two offers that count, the one whose turn is earlier isn't less. So nobody has a turn while somebody who offers more still waits for theirs. -/
theorem more_goes_first {s : Slice offers.Offer} {least : U128} {i j a b : Usize} (gj : Good s.val least.val j.val) (hi : i.val < s.val.length)
    (ei : offers.place s i least = ok a) (ej : offers.place s j least = ok b) (h : a.val < b.val ∨ a.val = 0) : amt s.val j.val ≤ amt s.val i.val := by
  have pi := told ei (place_says s i least hi)
  have pj := told ej (place_says s j least (good_in gj))
  by_contra c
  have f : first s.val j.val i.val := .inl (by omega)
  have := ahead_less gj f
  omega
/-- **A turn is one's alone.** Two offers that count never have the same. -/
theorem turn_is_ones {s : Slice offers.Offer} {least : U128} {i j a : Usize} (gi : Good s.val least.val i.val) (gj : Good s.val least.val j.val)
    (ei : offers.place s i least = ok a) (ej : offers.place s j least = ok a) : i.val = j.val := by
  have pi := told ei (place_says s i least (good_in gi))
  have pj := told ej (place_says s j least (good_in gj))
  by_contra c
  rcases first_all (l := s.val) c with f | f
  · have := ahead_less gi f; omega
  · have := ahead_less gj f; omega
theorem ahead_in_standing {l : List offers.Offer} {least i : Nat} (g : Good l least i) : (ahead l least i l.length).card < (standing l least l.length).card := by
  apply Finset.card_lt_card
  refine ⟨fun k m => ?_, fun s => ?_⟩
  · obtain ⟨x, y, _⟩ := in_ahead.1 m; exact in_standing.2 ⟨x, y⟩
  · exact first_self l i (in_ahead.1 (s (in_standing.2 ⟨good_in g, g⟩))).2.2
/-- **Whoever offered has a turn.** Every offer that counts has one among them, -/
theorem everybody_has_a_turn {s : Slice offers.Offer} {least : U128} {i a n : Usize} (g : Good s.val least.val i.val)
    (ei : offers.place s i least = ok a) (en : offers.turns s least = ok n) : a.val < n.val := by
  have pi := told ei (place_says s i least (good_in g))
  have pn := told en (turns_says s least)
  have := ahead_in_standing g
  omega
/-- **and none goes by for nobody.** Each turn is that of some offer that counts. -/
theorem no_turn_for_nobody {s : Slice offers.Offer} {least : U128} {n : Usize} (en : offers.turns s least = ok n) {t : Nat} (h : t < n.val) :
    ∃ i a : Usize, Good s.val least.val i.val ∧ offers.place s i least = ok a ∧ a.val = t := by
  have pn := told en (turns_says s least)
  let f := fun k => (ahead s.val least.val k s.val.length).card
  have into : Set.MapsTo f (standing s.val least.val s.val.length) (Finset.range n.val) := fun k m => by
    have := ahead_in_standing (in_standing.1 m).2
    simp only [Finset.coe_range, Set.mem_Iio, f]; omega
  have inj : Set.InjOn f (standing s.val least.val s.val.length) := fun x mx y my e => by
    by_contra c
    rcases first_all (l := s.val) c with g | g
    · have := ahead_less (in_standing.1 mx).2 g; simp only [f] at e; omega
    · have := ahead_less (in_standing.1 my).2 g; simp only [f] at e; omega
  obtain ⟨k, m, e⟩ := Finset.surjOn_of_injOn_of_card_le f into inj (by simp [pn]) (Finset.mem_coe.2 (Finset.mem_range.2 h))
  have g := (in_standing.1 m).2
  have small : k < 2 ^ UScalarTy.Usize.numBits := by have := good_in g; have : s.val.length ≤ Usize.max := by scalar_tac
                                                     scalar_tac
  obtain ⟨a, ea, pa⟩ := ends (place_says s (Usize.ofNatCore k small) least (by simpa using good_in g))
  exact ⟨Usize.ofNatCore k small, a, by simpa using g, ea, by rw [pa]; simpa [f] using e⟩
/-- Its offer counts, and its turn wasn't among those that went by unused. -/
def Kept (l : List offers.Offer) (least i unused : Nat) : Prop := Good l least i ∧ unused ≤ (ahead l least i l.length).card
/-- What is lost, whatever anybody offered: it always comes to an answer. -/
theorem lost_says (s : Slice offers.Offer) (i : Usize) (least : U128) (unused : Usize) (hi : i.val < s.val.length) :
    offers.lost s i least unused ⦃ r => (Kept s.val least.val i.val unused.val → r.val = 0) ∧
      (¬ Kept s.val least.val i.val unused.val → r.val = s.val[i.val].bond.val) ⦄ := by
  unfold offers.lost
  step as ⟨o, ho⟩
  step with stands_says as ⟨b, hb⟩
  have hb : b = true ↔ Good s.val least.val i.val := by rw [hb, good_at hi, ho]
  by_cases c : b = true
  · simp only [c, if_true]
    step with place_says as ⟨a, ha⟩
    split
    · rename_i h; have h : unused.val ≤ a.val := by scalar_tac
      have k : Kept s.val least.val i.val unused.val := ⟨hb.1 c, by omega⟩
      simp [k]
    · rename_i h; have h : ¬ unused.val ≤ a.val := by scalar_tac
      have k : ¬ Kept s.val least.val i.val unused.val := fun x => h (by have := x.2; omega)
      simp [k, ← ho]
  · have k : ¬ Kept s.val least.val i.val unused.val := fun x => c (hb.2 x.1)
    simp [c, k, ← ho]
/-- **Whoever keeps their word loses nothing:** who opened an offer that counts, and whose turn didn't go by unused, has the whole bond back. -/
theorem word_kept {s : Slice offers.Offer} {least : U128} {i a unused : Usize} {r : U128} (g : Good s.val least.val i.val)
    (ei : offers.place s i least = ok a) (h : unused.val ≤ a.val) (e : offers.lost s i least unused = ok r) : r.val = 0 := by
  have pi := told ei (place_says s i least (good_in g))
  exact (told e (lost_says s i least unused (good_in g))).1 ⟨g, by omega⟩
/-- **Whoever doesn't loses just the bond:** who never opened it, or let their turn go by. -/
theorem word_broken {s : Slice offers.Offer} {least : U128} {i unused : Usize} {r : U128} (hi : i.val < s.val.length)
    (h : ¬ Good s.val least.val i.val ∨ ∃ a : Usize, offers.place s i least = ok a ∧ a.val < unused.val) (e : offers.lost s i least unused = ok r) :
    r.val = s.val[i.val].bond.val := by
  refine (told e (lost_says s i least unused hi)).2 fun ⟨g, k⟩ => ?_
  rcases h with h | ⟨a, ea, h⟩
  · exact h g
  · have := told ea (place_says s i least hi); omega
end OffersProof
#print axioms OffersProof.more_goes_first
#print axioms OffersProof.turn_is_ones
#print axioms OffersProof.everybody_has_a_turn
#print axioms OffersProof.no_turn_for_nobody
#print axioms OffersProof.lost_says
#print axioms OffersProof.word_kept
#print axioms OffersProof.word_broken
