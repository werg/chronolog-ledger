import Runway
/-! What an agent can take from a purse that somebody else owns, proved about the Rust itself: `Runway` is made from `src/lib.rs`. -/
open Aeneas Aeneas.Std Result
namespace RunwayProof
open runway

/-- The epoch in which a time lies. With a length of 0 there is one alone. -/
def epochOf (ms t : Nat) : Nat := if ms = 0 then 0 else t / ms
/-- What counts as spent at `t`: from the first moment of a later epoch on it is nothing. -/
def Now (ms : U64) (u : Usage) (t : U64) (r : Usage) : Prop :=
  if u.epoch.val < epochOf ms.val t.val then r.epoch.val = epochOf ms.val t.val ∧ r.economic_spent.val = 0 ∧ r.compute_spent.val = 0 else r = u

theorem now_unique {ms u t r₁ r₂} (h₁ : Now ms u t r₁) (h₂ : Now ms u t r₂) : r₁ = r₂ := by
  unfold Now at h₁ h₂
  split at h₁
  · rename_i h; rw [if_pos h] at h₂
    obtain ⟨a, b, c⟩ := h₁; obtain ⟨a', b', c'⟩ := h₂
    rcases r₁ with ⟨x, y, z⟩; rcases r₂ with ⟨x', y', z'⟩
    simp only at a b c a' b' c'
    rw [UScalar.eq_of_val_eq (a.trans a'.symm), UScalar.eq_of_val_eq (b.trans b'.symm), UScalar.eq_of_val_eq (c.trans c'.symm)]
  · rename_i h; rw [if_neg h] at h₂; exact h₁.trans h₂.symm

theorem epoch_says (ms t : U64) : epoch_of ms t ⦃ r => r.val = epochOf ms.val t.val ⦄ := by
  unfold epoch_of epochOf
  split
  · rename_i h; simp [h]
  · rename_i h
    have h' : ms.val ≠ 0 := fun c => h (UScalar.eq_of_val_eq c)
    rw [if_neg h']; step as ⟨r, hr⟩; exact hr
theorem advance_says (ms : U64) (u : Usage) (t : U64) : advance_epoch ms u t ⦃ r => Now ms u t r ⦄ := by
  unfold advance_epoch
  step with epoch_says as ⟨now, h⟩
  unfold Now; rw [← h]
  split
  · rename_i g; simp [show u.epoch.val < now.val by scalar_tac]
  · rename_i g; simp [show ¬ u.epoch.val < now.val by scalar_tac]

/-- What an ordinary payment, or a promise to somebody who works for it, has to keep to. `now`: what counts as spent before it. -/
structure Ordinary (c : Constitution) (now : Usage) (balance promised amount : Nat) : Prop where
  some_ : 0 < amount
  each : amount ≤ c.max_per_tx.val
  reserve : promised + c.min_runway_reserve.val + amount ≤ balance
  epoch : now.economic_spent.val + amount ≤ c.max_epoch_drawdown.val
/-- And one for computing, which may take from the reserve. -/
structure Computing (c : Constitution) (now : Usage) (balance promised amount : Nat) : Prop where
  some_ : 0 < amount
  promised : promised + amount ≤ balance
  epoch : now.compute_spent.val + amount ≤ c.max_compute_per_epoch.val

/-- **An ordinary payment goes through just where it keeps to every limit,** and counts from then on. -/
theorem ordinary_says (c : Constitution) (u : Usage) (b p : U128) (t : U64) (a : U128) :
    check_economic_spend c u b p t a ⦃ r => ∃ now, Now c.epoch_ms u t now ∧ match r with
      | none => ¬ Ordinary c now b.val p.val a.val
      | some w => Ordinary c now b.val p.val a.val ∧ w.epoch = now.epoch ∧ w.economic_spent.val = now.economic_spent.val + a.val ∧ w.compute_spent = now.compute_spent ⦄ := by
  obtain ⟨now, hn⟩ := WP.spec_exists (advance_says c.epoch_ms u t)
  unfold check_economic_spend
  split
  · rename_i h; simp only [WP.spec_ok]; exact ⟨now, hn, fun o => by have := o.some_; simp [h] at this⟩
  rename_i ha
  have ha : 0 < a.val := by scalar_tac
  split
  · simp only [WP.spec_ok]; exact ⟨now, hn, fun o => by have := o.each; scalar_tac⟩
  split
  · simp only [WP.spec_ok]; exact ⟨now, hn, fun o => by have := o.reserve; scalar_tac⟩
  step as ⟨free, hf⟩
  split
  · simp only [WP.spec_ok]; exact ⟨now, hn, fun o => by have := o.reserve; scalar_tac⟩
  step as ⟨rest, hr⟩
  split
  · simp only [WP.spec_ok]; exact ⟨now, hn, fun o => by have := o.reserve; scalar_tac⟩
  step with advance_says as ⟨cur, hc⟩
  obtain rfl := now_unique hn hc
  split
  · simp only [WP.spec_ok]; exact ⟨now, hn, fun o => by have := o.epoch; scalar_tac⟩
  step as ⟨room, hm⟩
  split
  · simp only [WP.spec_ok]; exact ⟨now, hn, fun o => by have := o.epoch; scalar_tac⟩
  step as ⟨s, hs⟩
  exact ⟨now, hn, ⟨ha, by scalar_tac, by scalar_tac, by scalar_tac⟩, rfl, hs, rfl⟩
/-- **So does one for computing.** -/
theorem computing_says (c : Constitution) (u : Usage) (b p : U128) (t : U64) (a : U128) :
    check_compute_spend c u b p t a ⦃ r => ∃ now, Now c.epoch_ms u t now ∧ match r with
      | none => ¬ Computing c now b.val p.val a.val
      | some w => Computing c now b.val p.val a.val ∧ w.epoch = now.epoch ∧ w.compute_spent.val = now.compute_spent.val + a.val ∧ w.economic_spent = now.economic_spent ⦄ := by
  obtain ⟨now, hn⟩ := WP.spec_exists (advance_says c.epoch_ms u t)
  unfold check_compute_spend
  split
  · rename_i h; simp only [WP.spec_ok]; exact ⟨now, hn, fun o => by have := o.some_; simp [h] at this⟩
  rename_i ha
  have ha : 0 < a.val := by scalar_tac
  split
  · simp only [WP.spec_ok]; exact ⟨now, hn, fun o => by have := o.promised; scalar_tac⟩
  step as ⟨free, hf⟩
  split
  · simp only [WP.spec_ok]; exact ⟨now, hn, fun o => by have := o.promised; scalar_tac⟩
  step with advance_says as ⟨cur, hc⟩
  obtain rfl := now_unique hn hc
  split
  · simp only [WP.spec_ok]; exact ⟨now, hn, fun o => by have := o.epoch; scalar_tac⟩
  step as ⟨room, hm⟩
  split
  · simp only [WP.spec_ok]; exact ⟨now, hn, fun o => by have := o.epoch; scalar_tac⟩
  step as ⟨s, hs⟩
  exact ⟨now, hn, ⟨ha, by scalar_tac, by scalar_tac⟩, rfl, hs, rfl⟩

/-- **No payment touches what is promised to somebody, and an ordinary one leaves the reserve too.** -/
theorem what_is_promised_stays {c u b p t a w} :
    (check_economic_spend c u b p t a = ok (some w) → p.val + c.min_runway_reserve.val ≤ b.val - a.val ∧ a.val ≤ b.val) ∧
    (check_compute_spend c u b p t a = ok (some w) → p.val ≤ b.val - a.val ∧ a.val ≤ b.val) := by
  constructor <;> intro h
  · have o := ordinary_says c u b p t a
    rw [h] at o; simp only [WP.spec_ok] at o; obtain ⟨_, _, o⟩ := o; have := o.1.reserve; omega
  · have o := computing_says c u b p t a
    rw [h] at o; simp only [WP.spec_ok] at o; obtain ⟨_, _, o⟩ := o; have := o.1.promised; omega

/-- A payment that was let through: the epoch it counted in, and how much of which kind. -/
structure Paid where
  epoch : Nat
  ordinary : Nat
  computing : Nat
/-- Any payments one after the other under the same limits, with whatever is in the purse, whatever is promised, and whatever time the entries say. -/
inductive Run (c : Constitution) (u : Usage) : List Paid → Usage → Prop where
  | none : Run c u [] u
  | ordinary {ps v b p t a w} (h : Run c u ps v) (is : check_economic_spend c v b p t a = ok (some w)) : Run c u (⟨w.epoch.val, a.val, 0⟩ :: ps) w
  | computing {ps v b p t a w} (h : Run c u ps v) (is : check_compute_spend c v b p t a = ok (some w)) : Run c u (⟨w.epoch.val, 0, a.val⟩ :: ps) w
def ordinaryIn (e : Nat) : List Paid → Nat
  | [] => 0
  | p :: ps => (if p.epoch = e then p.ordinary else 0) + ordinaryIn e ps
def computingIn (e : Nat) : List Paid → Nat
  | [] => 0
  | p :: ps => (if p.epoch = e then p.computing else 0) + computingIn e ps

/-- What was paid in an epoch is within what is counted, or that epoch is over and it kept to the limit. -/
def Kept (paid : Nat → Nat) (epoch spent cap : Nat) : Prop := spent ≤ cap ∧ paid epoch ≤ spent ∧ (∀ e, epoch < e → paid e = 0) ∧ ∀ e, paid e ≤ cap
theorem kept_now {paid : Nat → Nat} {ms u t now} {spent : Usage → Nat} {cap : Nat} (h : Now ms u t now) (zero : now ≠ u → spent now = 0)
    (k : Kept paid u.epoch.val (spent u) cap) : Kept paid now.epoch.val (spent now) cap := by
  unfold Now at h
  split at h
  · rename_i g
    have ne : now ≠ u := fun e => by rw [e] at h; omega
    rw [zero ne]
    exact ⟨Nat.zero_le _, by rw [k.2.2.1 _ (by omega)], fun e he => k.2.2.1 e (by omega), k.2.2.2⟩
  · rw [h]; exact k
theorem kept_more {paid : Nat → Nat} {epoch spent cap a : Nat} (k : Kept paid epoch spent cap) (h : spent + a ≤ cap) :
    Kept (fun e => (if epoch = e then a else 0) + paid e) epoch (spent + a) cap := by
  obtain ⟨_, b, later, all⟩ := k
  refine ⟨h, by simp only [if_true]; omega, fun e he => ?_, fun e => ?_⟩
  · simp only [if_neg (show epoch ≠ e by omega), later e he]
  · by_cases c : epoch = e
    · subst c; simp only [if_true]; omega
    · simp only [if_neg c]; have := all e; omega
theorem kept_same {paid : Nat → Nat} {epoch spent cap f : Nat} (k : Kept paid epoch spent cap) : Kept (fun e => (if f = e then 0 else 0) + paid e) epoch spent cap := by
  simpa using k
theorem zero_after {ms u t now} (h : Now ms u t now) (ne : now ≠ u) : now.economic_spent.val = 0 ∧ now.compute_spent.val = 0 := by
  unfold Now at h
  split at h
  · exact h.2
  · exact absurd h ne

theorem run_kept {c u ps v} (r : Run c u ps v) (h₁ : u.economic_spent.val ≤ c.max_epoch_drawdown.val) (h₂ : u.compute_spent.val ≤ c.max_compute_per_epoch.val) :
    Kept (ordinaryIn · ps) v.epoch.val v.economic_spent.val c.max_epoch_drawdown.val ∧ Kept (computingIn · ps) v.epoch.val v.compute_spent.val c.max_compute_per_epoch.val := by
  induction r with
  | none => exact ⟨⟨h₁, Nat.zero_le _, fun _ _ => rfl, fun _ => Nat.zero_le _⟩, ⟨h₂, Nat.zero_le _, fun _ _ => rfl, fun _ => Nat.zero_le _⟩⟩
  | @ordinary ps v b p t a w _ is ih =>
    have o := ordinary_says c v b p t a
    rw [is] at o; simp only [WP.spec_ok] at o
    obtain ⟨now, hn, o, ep, ec, co⟩ := o
    have k₁ := kept_now (spent := (·.economic_spent.val)) hn (fun ne => (zero_after hn ne).1) ih.1
    have k₂ := kept_now (spent := (·.compute_spent.val)) hn (fun ne => (zero_after hn ne).2) ih.2
    rw [ep, ec, co]
    exact ⟨kept_more k₁ o.epoch, kept_same k₂⟩
  | @computing ps v b p t a w _ is ih =>
    have o := computing_says c v b p t a
    rw [is] at o; simp only [WP.spec_ok] at o
    obtain ⟨now, hn, o, ep, co, ec⟩ := o
    have k₁ := kept_now (spent := (·.economic_spent.val)) hn (fun ne => (zero_after hn ne).1) ih.1
    have k₂ := kept_now (spent := (·.compute_spent.val)) hn (fun ne => (zero_after hn ne).2) ih.2
    rw [ep, co, ec]
    exact ⟨kept_same k₁, kept_more k₂ o.epoch⟩
/-- **All payments of one epoch together keep to its limits,** ordinary ones and those for computing each to their own, in whatever order they come and whatever times they say. -/
theorem never_more_in_an_epoch {c u ps v} (r : Run c u ps v) (h₁ : u.economic_spent.val ≤ c.max_epoch_drawdown.val) (h₂ : u.compute_spent.val ≤ c.max_compute_per_epoch.val) (e : Nat) :
    ordinaryIn e ps ≤ c.max_epoch_drawdown.val ∧ computingIn e ps ≤ c.max_compute_per_epoch.val :=
  ⟨(run_kept r h₁ h₂).1.2.2.2 e, (run_kept r h₁ h₂).2.2.2.2 e⟩

/-- **Other limits forget nothing:** what counted as spent at that moment still does. -/
theorem other_limits_forget_nothing (before ms : U64) (u : Usage) (t : U64) : amended before ms u t ⦃ r => ∃ now, Now before u t now ∧
    r.economic_spent = now.economic_spent ∧ r.compute_spent = now.compute_spent ∧ (before = ms → r = now) ∧ (before ≠ ms → r.epoch.val = epochOf ms.val t.val) ⦄ := by
  unfold amended
  step with advance_says as ⟨now, hn⟩
  split
  · rename_i h; simp only [WP.spec_ok]; exact ⟨now, hn, rfl, rfl, fun _ => rfl, fun c => absurd h c⟩
  · rename_i h
    step with epoch_says as ⟨e, he⟩
    exact ⟨now, hn, rfl, rfl, fun c => absurd c h, fun _ => he⟩

/-- **The owner has back all that isn't promised,** and what is promised stays. -/
theorem the_rest_comes_back (b p : U128) : kill_switch_payout b p ⦃ r => r.val = b.val - p.val ∧ (p.val ≤ b.val → b.val - r.val = p.val) ⦄ := by
  unfold kill_switch_payout
  split
  · step as ⟨r, hr⟩; omega
  · simp only [WP.spec_ok]; refine ⟨by scalar_tac, fun h => by scalar_tac⟩

private theorem max64 : (core.num.U64.MAX).val = U64.max := by simp [core.num.U64.MAX, U64.rMax, U64.max, U64.numBits]
private theorem rmax64 : U64.rMax = U64.max := by simp [U64.rMax, U64.max, U64.numBits]
private theorem room10k : 10000 * 10000 ≤ U128.max := by simp [U128.max, U128.numBits]

/-- **A guardian pause is strictly positive, bounded by `max_pause_ms`, and expires automatically at or after `until`.** -/
theorem guardian_pause_bounded (at_ms dur max_p : U64) :
    pause_until at_ms dur max_p ⦃ r => match r with
      | none => dur.val = 0 ∨ max_p.val < dur.val ∨ U64.max < at_ms.val + dur.val
      | some u => 0 < dur.val ∧ dur.val ≤ max_p.val ∧ u.val = at_ms.val + dur.val ⦄ := by
  have hm := max64
  have hrm := rmax64
  unfold pause_until
  split
  · simp only [WP.spec_ok]; left; scalar_tac
  split
  · simp only [WP.spec_ok]; right; left; scalar_tac
  step as ⟨rem, hrem⟩
  split
  · simp only [WP.spec_ok]; right; right; scalar_tac
  step as ⟨u, hu⟩
  exact ⟨by scalar_tac, by scalar_tac, hu⟩

/-- **Once `at_ms ≥ paused_until_ms`, a guardian pause has expired.** -/
theorem pause_auto_expires (until_ms at_ms : U64) :
    is_paused until_ms at_ms ⦃ r => r = decide (at_ms.val < until_ms.val) ⦄ := by
  unfold is_paused
  simp only [WP.spec_ok]
  by_cases h : at_ms < until_ms
  · have hv : at_ms.val < until_ms.val := h
    simp [h, hv]
  · have hv : ¬ at_ms.val < until_ms.val := h
    simp [h, hv]

/-- **Surplus distribution never touches promised subtask funds or `min_runway_reserve`.** -/
theorem surplus_keeps_reserve (b p res : U128) :
    distributable_surplus b p res ⦃ s => s.val = b.val - p.val - res.val ∧ (p.val + res.val ≤ b.val → p.val + res.val + s.val = b.val) ∧ (b.val ≤ p.val + res.val → s.val = 0) ⦄ := by
  unfold distributable_surplus
  split
  · simp only [WP.spec_ok]; refine ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩
  step as ⟨free, hfree⟩
  split
  · simp only [WP.spec_ok]; refine ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩
  step as ⟨s, hs⟩
  refine ⟨by omega, by omega, by omega⟩

/-- **A basis-point share is exact (`floor(surplus * bps / 10000)`), overflow-free, and never exceeds `surplus`.** -/
theorem share_exact_and_bounded (s : U128) (bps : U64) :
    share_of s bps ⦃ r => match r with
      | none => 10000 < bps.val
      | some out => bps.val ≤ 10000 ∧ out.val = (s.val * bps.val) / 10000 ∧ out.val ≤ s.val ⦄ := by
  unfold share_of
  split
  · simp only [WP.spec_ok]; scalar_tac
  rename_i hbps
  have hbps' : bps.val ≤ 10000 := by scalar_tac
  have hsmax : s.val ≤ U128.max := by scalar_tac
  have hdiv : s.val = 10000 * (s.val / 10000) + s.val % 10000 := (Nat.div_add_mod s.val 10000).symm
  have hmul : s.val * bps.val = 10000 * ((s.val / 10000) * bps.val) + (s.val % 10000) * bps.val := by
    conv_lhs => rw [hdiv]
    rw [Nat.add_mul, Nat.mul_assoc]
  have hexact : (s.val * bps.val) / 10000 = (s.val / 10000) * bps.val + ((s.val % 10000) * bps.val) / 10000 := by
    rw [hmul, Nat.mul_add_div (by decide)]
  have hle : (s.val * bps.val) / 10000 ≤ s.val := by
    calc (s.val * bps.val) / 10000 ≤ (s.val * 10000) / 10000 := Nat.div_le_div_right (Nat.mul_le_mul_left _ hbps')
      _ = s.val := Nat.mul_div_cancel _ (by decide)
  have hqmul : (s.val / 10000) * bps.val ≤ U128.max := by
    have h1 : (s.val / 10000) * bps.val ≤ (s.val / 10000) * 10000 := Nat.mul_le_mul_left _ hbps'
    have h2 : (s.val / 10000) * 10000 ≤ s.val := Nat.div_mul_le_self s.val 10000
    exact Nat.le_trans (Nat.le_trans h1 h2) hsmax
  have hrmul : (s.val % 10000) * bps.val ≤ U128.max := by
    have h1 : s.val % 10000 < 10000 := Nat.mod_lt s.val (by decide)
    have h2 : (s.val % 10000) * bps.val ≤ 10000 * 10000 := Nat.mul_le_mul (Nat.le_of_lt h1) hbps'
    exact Nat.le_trans h2 room10k
  step as ⟨b128, hb128⟩
  have hb128v : b128.val = bps.val := by rw [hb128]; scalar_tac
  step as ⟨q, hq⟩
  step as ⟨rem, hrem⟩
  step as ⟨qb, hqb⟩
  · rw [hq, hb128v]; exact hqmul
  step as ⟨rb, hrb⟩
  · rw [hrem, hb128v]; exact hrmul
  step as ⟨rbq, hrbq⟩
  step as ⟨out, hout⟩
  refine ⟨hbps', ?_, ?_⟩
  · rw [hout, hqb, hrbq, hrb, hq, hrem, hb128v]; exact hexact.symm
  · rw [hout, hqb, hrbq, hrb, hq, hrem, hb128v, ← hexact]; exact hle

/-- **A constitutional amendment is never ready before `approved_at_ms + delay_ms`, and overflow fails closed.** -/
theorem amendment_timelock_exact (approved delay : U64) :
    amendment_ready_at approved delay ⦃ r => match r with
      | none => U64.max < approved.val + delay.val
      | some ready => ready.val = approved.val + delay.val ⦄ := by
  have hm := max64
  have hrm := rmax64
  unfold amendment_ready_at
  step as ⟨rem, hrem⟩
  split
  · simp only [WP.spec_ok]; scalar_tac
  step as ⟨ready, hready⟩
  exact hready

theorem amendment_ready_iff (ready at_ms : U64) :
    amendment_ready ready at_ms ⦃ r => r = decide (ready.val ≤ at_ms.val) ⦄ := by
  unfold amendment_ready
  simp only [WP.spec_ok]
  by_cases h : at_ms ≥ ready
  · have hv : ready.val ≤ at_ms.val := h
    simp [h, hv]
  · have hv : ¬ ready.val ≤ at_ms.val := h
    simp [h, hv]

end RunwayProof
#print axioms RunwayProof.ordinary_says
#print axioms RunwayProof.computing_says
#print axioms RunwayProof.what_is_promised_stays
#print axioms RunwayProof.never_more_in_an_epoch
#print axioms RunwayProof.other_limits_forget_nothing
#print axioms RunwayProof.the_rest_comes_back
#print axioms RunwayProof.guardian_pause_bounded
#print axioms RunwayProof.pause_auto_expires
#print axioms RunwayProof.surplus_keeps_reserve
#print axioms RunwayProof.share_exact_and_bounded
#print axioms RunwayProof.amendment_timelock_exact
#print axioms RunwayProof.amendment_ready_iff
