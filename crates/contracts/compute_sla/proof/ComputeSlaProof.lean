import ComputeSla
/-!
What a job of the market for computation comes to (Spec 23), proved about the Rust itself: `ComputeSla` is made from `src/lib.rs`.

First the sums, each for any numbers. Then the steps and the times. Then the end of a job: who gets what, whatever the others said. That a peer's word is theirs, and that the note is what
the judges recorded, the program sees to (`contracts/compute`); what goes over several jobs and entries is `formal/tla/ComputeMarket.tla`.
-/
open Aeneas Aeneas.Std Result WP compute_sla
namespace ComputeSlaProof

/-- That many of 10,000 parts, rounded down, and never more than all of it. -/
def share (n bps : Nat) : Nat := n * min bps 10000 / 10000
/-- `n / d`, rounded up. -/
def up (n d : Nat) : Nat := if n = 0 then 0 else (n - 1) / d + 1

theorem share_le (n bps) : share n bps ≤ n :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm 10000 n]; exact Nat.mul_le_mul_left n (Nat.min_le_right ..))
theorem share_all (n bps) (h : 10000 ≤ bps) : share n bps = n := by simp [share, Nat.min_eq_right h]
theorem share_none (n) : share n 0 = 0 := by simp [share]
/-- Rounded up it covers what is due, and is less than one more. -/
theorem up_covers (n d : Nat) (h : 0 < d) : n ≤ up n d * d ∧ up n d * d < n + d := by
  unfold up; split
  · omega
  · have a := Nat.div_add_mod (n - 1) d
    have b := Nat.mod_lt (n - 1) h
    rw [Nat.add_mul, Nat.mul_comm _ d, Nat.one_mul]; omega

theorem parts (n b : Nat) : n / 10000 * b + n % 10000 * b / 10000 = n * b / 10000 := by
  conv => rhs; rw [← Nat.div_add_mod n 10000, Nat.add_mul, Nat.mul_assoc, Nat.mul_add_div (by decide)]
theorem bps_val : compute_sla.BPS_DENOM.val = 10000 := by simp [compute_sla.BPS_DENOM]
theorem unit_val : compute_sla.PRICED_UNITS.val = 1000000000 := by simp [compute_sla.PRICED_UNITS]
theorem max_val : (core.num.U128.MAX).val = U128.max := by simp [core.num.U128.MAX, U128.rMax, U128.max, U128.numBits]
theorem rmax : U128.rMax = U128.max := by simp [U128.rMax, U128.max, U128.numBits]
theorem room : 10000 * U64.max ≤ U128.max := by simp [U64.max, U128.max, U64.numBits, U128.numBits]
theorem room' : 10000 * 10000 ≤ U128.max := by simp [U128.max, U128.numBits]

theorem share_says (n : U128) (bps : U64) : compute_sla.mul_div_floor_bps n bps ⦃ r => r.val = share n.val bps.val ⦄ := by
  unfold compute_sla.mul_div_floor_bps
  have hb := bps_val
  have clamp : (if bps > 10000#u64 then ok 10000#u128 else ok (UScalar.cast .U128 bps)) ⦃ (c : U128) => c.val = min bps.val 10000 ⦄ := by
    split
    · simp only [WP.spec_ok]; scalar_tac
    · have : (UScalar.cast UScalarTy.U128 bps).val = bps.val := by simp
      simp only [WP.spec_ok]; rw [this]; scalar_tac
  step with clamp as ⟨c, hc⟩
  have hc' : c.val ≤ 10000 := by omega
  have nm : n.val ≤ U128.max := by scalar_tac
  have r2 := room'
  step as ⟨q, hq⟩
  step as ⟨r, hr⟩
  rw [hb] at hq hr
  have e := parts n.val c.val
  have le : n.val * c.val / 10000 ≤ n.val := by have := share_le n.val bps.val; rwa [share, ← hc] at this
  have hr' : r.val < 10000 := by omega
  have m1 : q.val * c.val ≤ U128.max := by rw [hq]; omega
  have m2 : r.val * c.val ≤ U128.max := Nat.le_trans (Nat.mul_le_mul (by omega) hc') r2
  step as ⟨a, ha⟩
  step as ⟨b, hb2⟩
  step as ⟨d, hd⟩
  rw [hb, hb2, hr] at hd
  rw [hq] at ha
  have s : a.val + d.val = n.val * c.val / 10000 := by rw [ha, hd]; exact e
  step as ⟨z, hz⟩
  rw [hz, s, share, hc]

/-- Late work costs its share and work in time costs nothing. Whatever the numbers, what is paid out is what was there. -/
theorem late_says (pay refund : U128) (elapsed sla bps : U64) :
    compute_sla.apply_latency_sla pay refund elapsed sla bps ⦃ r => r.1.val + r.2.val = pay.val + refund.val ∧ r.1.val ≤ pay.val ∧
      (pay.val + refund.val ≤ U128.max → r.1.val = pay.val - if elapsed.val ≤ sla.val then 0 else share pay.val bps.val) ⦄ := by
  unfold compute_sla.apply_latency_sla
  split
  · rename_i h; have : elapsed.val ≤ sla.val := by scalar_tac
    simp [this]
  rename_i h; have h : ¬ elapsed.val ≤ sla.val := by scalar_tac
  split
  · rename_i z; have z' : bps.val = 0 := by simp [z]
    simp [z', share_none]
  split
  · rename_i z; have z' : pay.val = 0 := by simp [z]
    simp [z', share]
  have le := share_le pay.val bps.val
  have mx := max_val
  step with share_says as ⟨p, hp⟩
  step as ⟨m, hm⟩
  have pick : (if p < m then ok p else ok m) ⦃ (x : U128) => x.val = min p.val m.val ⦄ := by split <;> simp only [WP.spec_ok] <;> scalar_tac
  step with pick as ⟨x, hx⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  refine ⟨by omega, by omega, fun f => ?_⟩
  rw [rmax] at hm
  have : x.val = p.val := by omega
  omega

/-- It bills what the work comes to, rounded up, and says no just where that is more than was agreed or than there is. -/
theorem bill_says (used most : U64) (price escrow : U128) :
    compute_sla.bill used most price escrow ⦃ r => match r with
      | some (pay, refund) => used.val ≤ most.val ∧ used.val * price.val ≤ U128.max ∧ pay.val = up (used.val * price.val) 1000000000 ∧ pay.val + refund.val = escrow.val
      | none => ¬ (used.val ≤ most.val ∧ used.val * price.val ≤ U128.max ∧ up (used.val * price.val) 1000000000 ≤ escrow.val) ⦄ := by
  unfold compute_sla.bill
  split
  · simp only [WP.spec_ok]; scalar_tac
  rename_i h
  have hu := unit_val
  step as ⟨u, hu2⟩
  have hu3 : u.val = used.val := by rw [hu2]; simp
  step as ⟨o, ho⟩
  rw [hu3] at ho
  cases o with
  | none => simp only at ho; simp only [WP.spec_ok]; omega
  | some raw =>
    simp only at ho
    obtain ⟨h1, h2, -⟩ := ho
    have cost_says : (if raw = 0#u128 then ok 0#u128 else do
        let i1 ← raw - 1#u128
        let i2 ← i1 / compute_sla.PRICED_UNITS
        i2 + 1#u128) ⦃ (c : U128) => c.val = up raw.val 1000000000 ⦄ := by
      split
      · rename_i z; have z' : raw.val = 0 := by simp [z]
        simp [up, z']
      · rename_i z; have z' : raw.val ≠ 0 := by scalar_tac
        step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        rw [hu] at hb
        have : raw.val ≤ U128.max := by scalar_tac
        step as ⟨c, hc⟩
        have ea : a.val = raw.val - 1 := by scalar_tac
        rw [hc, hb, ea, up, if_neg z']
    step with cost_says as ⟨c, hc⟩
    rw [h2] at hc
    split
    · rename_i g; have g : escrow.val < c.val := by scalar_tac
      simp only [WP.spec_ok]; omega
    · rename_i g; have g : c.val ≤ escrow.val := by scalar_tac
      step as ⟨d, hd⟩
      exact ⟨by scalar_tac, by omega, hc, by scalar_tac⟩

theorem up_mono {a b : Nat} (d : Nat) (h : a ≤ b) : up a d ≤ up b d := by
  unfold up; split
  · omega
  · rw [if_neg (by omega)]; have := Nat.div_le_div_right (c := d) (show a - 1 ≤ b - 1 by omega); omega
/-- What is enough for the most units is enough for fewer, so no claim that was agreed to is without its bill. -/
theorem bill_less {used most : U64} {price escrow : U128} {r} (h : compute_sla.bill most most price escrow = ok (some r)) (le : used.val ≤ most.val) :
    used.val * price.val ≤ U128.max ∧ up (used.val * price.val) 1000000000 ≤ escrow.val := by
  have b := bill_says most most price escrow
  rw [h] at b; simp only [WP.spec_ok] at b
  obtain ⟨pay, refund⟩ := r
  obtain ⟨-, b1, b2, b3⟩ := b
  have m := Nat.mul_le_mul_right price.val le
  have u := up_mono 1000000000 m
  exact ⟨by omega, by omega⟩

theorem up_parts (e b : Nat) : e / 10000 * b + up (e % 10000 * b) 10000 = up (e * b) 10000 := by
  have h : e * b = e / 10000 * b * 10000 + e % 10000 * b := by
    conv => lhs; rw [← Nat.div_add_mod e 10000, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 10000]
  generalize e / 10000 * b = x at *
  generalize e % 10000 * b = y at *
  rw [h]; unfold up; split <;> split <;> omega
/-- The bond is that share of the escrow, rounded up, and may be more than all of it. It says no just where nobody could have so much. -/
theorem bond_says (escrow : U128) (bps : U64) :
    compute_sla.bond_required escrow bps ⦃ r => match r with
      | some n => n.val = up (escrow.val * bps.val) 10000
      | none => U128.max < up (escrow.val * bps.val) 10000 ⦄ := by
  unfold compute_sla.bond_required
  split
  · rename_i z; have z' : escrow.val = 0 := by simp [z]
    simp only [WP.spec_ok, z', up]; simp
  split
  · rename_i z; have z' : bps.val = 0 := by simp [z]
    simp [z', up]
  have hb := bps_val
  have ep := up_parts escrow.val bps.val
  step as ⟨b, hb1⟩
  have hb2 : b.val = bps.val := by rw [hb1]; simp
  step as ⟨q, hq⟩
  step as ⟨r, hr⟩
  rw [hb] at hq hr
  step as ⟨o, ho⟩
  rw [hq, hb2] at ho
  cases o with
  | none => simp only at ho; simp only [WP.spec_ok]; omega
  | some hi =>
    simp only at ho
    obtain ⟨-, h2, -⟩ := ho
    have small : r.val * b.val ≤ U128.max :=
      Nat.le_trans (Nat.mul_le_mul (by rw [hr]; exact Nat.le_of_lt (Nat.mod_lt _ (by decide))) (by rw [hb2]; scalar_tac)) room
    step as ⟨m, hm⟩
    rw [hr, hb2] at hm
    have lo_says : (if m = 0#u128 then ok 0#u128 else do
        let i ← m - 1#u128
        let i1 ← i / compute_sla.BPS_DENOM
        i1 + 1#u128) ⦃ (c : U128) => c.val = up m.val 10000 ⦄ := by
      split
      · rename_i z; have z' : m.val = 0 := by simp [z]
        simp [up, z']
      · rename_i z; have z' : m.val ≠ 0 := by scalar_tac
        step as ⟨x, hx⟩
        step as ⟨y, hy⟩
        rw [hb] at hy
        have : m.val ≤ U128.max := by scalar_tac
        step as ⟨c, hc⟩
        have ex : x.val = m.val - 1 := by scalar_tac
        rw [hc, hy, ex, up, if_neg z']
    step with lo_says as ⟨lo, hlo⟩
    rw [hm] at hlo
    have fin := U128.checked_add_bv_spec hi lo
    cases h : U128.checked_add hi lo with
    | none => rw [h] at fin; simp only at fin ⊢; omega
    | some n => rw [h] at fin; simp only at fin ⊢; omega

/-- Whoever cheated loses the whole bond: a share of it to whoever showed that, the rest and the escrow to the buyer. Nothing is made or lost. -/
theorem slash_says (bond escrow : U128) (bps : U64) :
    compute_sla.slash_split bond escrow bps ⦃ r => r.1.val + r.2.1.val + r.2.2.val = bond.val + escrow.val ∧ r.2.1.val = share bond.val bps.val ∧
      (bond.val + escrow.val ≤ U128.max → r.2.2.val = 0) ⦄ := by
  unfold compute_sla.slash_split
  have le := share_le bond.val bps.val
  have mx := max_val
  step with share_says as ⟨c, hc⟩
  step as ⟨b, hb⟩
  step as ⟨room, hr⟩
  split
  · step as ⟨x, hx⟩
    refine ⟨by scalar_tac, hc, fun _ => by simp⟩
  · step as ⟨x, hx⟩
    refine ⟨by scalar_tac, hc, fun f => by scalar_tac⟩

/-- Who didn't do it in time loses a share of the bond to the buyer, never more than all of it, and the rest is free. Nothing is made or lost. -/
theorem miss_says (bond escrow : U128) (bps : U64) :
    compute_sla.miss_split bond escrow bps ⦃ r => r.1.val + r.2.val = bond.val + escrow.val ∧ r.2.val ≤ bond.val ∧ escrow.val ≤ r.1.val ∧
      (bond.val + escrow.val ≤ U128.max → r.2.val = bond.val - share bond.val bps.val) ⦄ := by
  unfold compute_sla.miss_split
  have le := share_le bond.val bps.val
  have mx := max_val
  have rm := rmax
  step with share_says as ⟨p, hp⟩
  step as ⟨m, hm⟩
  have pick : (if p < m then ok p else ok m) ⦃ (x : U128) => x.val = min p.val m.val ⦄ := by split <;> simp only [WP.spec_ok] <;> scalar_tac
  step with pick as ⟨x, hx⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  refine ⟨by omega, by omega, by omega, fun f => ?_⟩
  omega

/-- No more is ever bound than there is, and what is bound can't be taken out. -/
theorem lock_says (bond locked need : U128) :
    compute_sla.lock_bond bond locked need ⦃ r => match r with
      | some n => n.val = locked.val + need.val ∧ n.val ≤ bond.val
      | none => bond.val < locked.val + need.val ⦄ := by
  unfold compute_sla.lock_bond
  split
  · simp only [WP.spec_ok]; scalar_tac
  step as ⟨i, hi⟩
  split
  · simp only [WP.spec_ok]; scalar_tac
  step as ⟨n, hn⟩
  constructor <;> scalar_tac
theorem withdraw_says (bond locked amount : U128) :
    compute_sla.can_withdraw bond locked amount ⦃ r => match r with
      | some n => n.val + amount.val = bond.val ∧ locked.val ≤ n.val
      | none => bond.val < locked.val + amount.val ⦄ := by
  unfold compute_sla.can_withdraw
  split
  · simp only [WP.spec_ok]; scalar_tac
  step as ⟨i, hi⟩
  split
  · simp only [WP.spec_ok]; scalar_tac
  step as ⟨n, hn⟩
  constructor <;> scalar_tac

/-- What an executor is known for: of all jobs that they did or missed how much was done in time, in 10,000 parts, and less by a fixed amount for each bond they lost. Who never did
anything stands in the middle. -/
def known (done late missed lost : Nat) : Nat := (if done + missed = 0 then 5000 else (done - late) * 10000 / (done + missed)) - lost * 2500
theorem known_le (d l m s) : known d l m s ≤ 10000 := by
  unfold known; split
  · omega
  · have : (d - l) * 10000 / (d + m) ≤ 10000 := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (by omega))
    omega
/-- Another lost bond never makes it better, and neither does another missed job for whoever did any. -/
theorem known_worse (d l m s) : known d l m (s + 1) ≤ known d l m s ∧ (0 < d + m → known d l (m + 1) s ≤ known d l m s) := by
  refine ⟨by unfold known; omega, fun h => ?_⟩
  unfold known
  rw [if_neg (by omega), if_neg (by omega)]
  have : (d - l) * 10000 / (d + (m + 1)) ≤ (d - l) * 10000 / (d + m) := Nat.div_le_div_left (by omega) h
  omega
theorem reputation_says (done late missed lost : U64) :
    compute_sla.reputation_bps done late missed lost ⦃ r => r.val = known done.val late.val missed.val lost.val ⦄ := by
  unfold compute_sla.reputation_bps
  have hd := bps_val
  have h5 : compute_sla.INITIAL_REPUTATION_BPS.val = 5000 := by simp [compute_sla.INITIAL_REPUTATION_BPS]
  have h25 : compute_sla.SLASH_REPUTATION_PENALTY_BPS.val = 2500 := by simp [compute_sla.SLASH_REPUTATION_PENALTY_BPS]
  have b1 : done.val ≤ U64.max := by scalar_tac
  have b2 : missed.val ≤ U64.max := by scalar_tac
  have b4 : lost.val ≤ U64.max := by scalar_tac
  have big : 100000 * U64.max ≤ U128.max := by simp [U64.max, U128.max, U64.numBits, U128.numBits]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have ei : i.val = done.val := by rw [hi]; simp
  have ei1 : i1.val = missed.val := by rw [hi1]; simp
  step as ⟨trials, ht⟩
  have et : trials.val = done.val + missed.val := by omega
  have base_says : (if trials = 0#u128 then ok (UScalar.cast .U128 compute_sla.INITIAL_REPUTATION_BPS) else do
      let good ← if done > late then do
          let i2 ← done - late
          ok (UScalar.cast .U128 i2)
        else ok 0#u128
      let i2 ← good * compute_sla.BPS_DENOM
      i2 / trials) ⦃ (b : U128) => b.val = if done.val + missed.val = 0 then 5000 else (done.val - late.val) * 10000 / (done.val + missed.val) ⦄ := by
    split
    · rename_i z; have z' : trials.val = 0 := by simp [z]
      rw [et] at z'; simp [z', h5]
    · rename_i z; have z' : trials.val ≠ 0 := by scalar_tac
      have on : (if done > late then do
          let i2 ← done - late
          ok (UScalar.cast .U128 i2)
        else ok 0#u128) ⦃ (x : U128) => x.val = done.val - late.val ⦄ := by
        split
        · step as ⟨y, hy⟩
          have : y.val = done.val - late.val := by scalar_tac
          simpa using this
        · simp only [WP.spec_ok]; scalar_tac
      step with on as ⟨x, hx⟩
      have less : x.val * 10000 ≤ U128.max := by omega
      have fits : x.val * compute_sla.BPS_DENOM.val ≤ U128.max := by rw [hd]; exact less
      step as ⟨m, hm⟩
      step as ⟨b, hb⟩
      rw [hb, hm, hd, hx, et, if_neg (by omega)]
  step with base_says as ⟨base, hbase⟩
  step as ⟨i4, hi4⟩
  have e4 : i4.val = lost.val := by rw [hi4]; simp
  step as ⟨pen, hpen⟩
  have ep : pen.val = lost.val * 2500 := by rw [hpen, e4, h25]
  have top := known_le done.val late.val missed.val lost.val
  have k : known done.val late.val missed.val lost.val = base.val - pen.val := by rw [known, ← hbase, ep]
  split
  · step as ⟨z, hz⟩
    have ez : z.val = base.val - pen.val := by scalar_tac
    have ten : 10000 ≤ U64.max := by simp [U64.max, U64.numBits]
    have small : z.val ≤ U64.max := by omega
    have e : (UScalar.cast UScalarTy.U64 z).val = z.val := by simp; scalar_tac
    omega
  · rename_i g; have g : base.val ≤ pen.val := by scalar_tac
    simp only [WP.spec_ok]; rw [k]; simp; omega

/-- Each lost bond asks for more of the next one, up to the most that can be said. -/
theorem ratchet_says (base lost : U64) :
    compute_sla.effective_bond_bps base lost ⦃ r => r.val = min U64.max (base.val + lost.val * 5000) ⦄ := by
  unfold compute_sla.effective_bond_bps
  have h50 : compute_sla.SLASH_BOND_RATCHET_BPS.val = 5000 := by simp [compute_sla.SLASH_BOND_RATCHET_BPS]
  have top : (core.num.U64.MAX).val = U64.max := by simp [core.num.U64.MAX, U64.rMax, U64.max, U64.numBits]
  have b1 : base.val ≤ U64.max := by scalar_tac
  have b2 : lost.val ≤ U64.max := by scalar_tac
  have big : 100000 * U64.max ≤ U128.max := by simp [U64.max, U128.max, U64.numBits, U128.numBits]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have e : i.val = base.val := by rw [hi]; simp
  have e1 : i1.val = lost.val := by rw [hi1]; simp
  have e2 : i2.val = 5000 := by rw [hi2]; simpa using h50
  have m1 : i1.val * i2.val ≤ U128.max := by rw [e1, e2]; omega
  step as ⟨i3, hi3⟩
  rw [e1, e2] at hi3
  step as ⟨sum, hs⟩
  step as ⟨i8, hi8⟩
  have e8 : i8.val = U64.max := by rw [hi8]; simpa using top
  split
  · rename_i g; have g : i8.val < sum.val := by scalar_tac
    simp only [WP.spec_ok]; omega
  · rename_i g; have g : sum.val ≤ i8.val := by scalar_tac
    have : (UScalar.cast UScalarTy.U64 sum).val = sum.val := by simp; scalar_tac
    simp only [WP.spec_ok]; omega

/-! ## Who is checked -/
theorem below (c : Nat) : ∀ n, ((List.range n).filter fun k => decide (k < c)).length = min c n
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, below c n]
    by_cases h : n < c
    · simp [h]; omega
    · simp [h]; omega
/-- **The chance is what the buyer said:** of the 10,000 remainders just so many are drawn. Whoever is, is looked for from a place in the list on. -/
theorem draw_says (first second chance listed : U64) :
    (compute_sla.draw first second chance listed ⦃ r => match r with
      | some p => first.val % 10000 < chance.val ∧ p.val = second.val % listed.val ∧ p.val < listed.val
      | none => listed.val = 0 ∨ chance.val ≤ first.val % 10000 ⦄) ∧
    (chance.val ≤ 10000 → ((List.range 10000).filter fun k => decide (k < chance.val)).length = chance.val) := by
  refine ⟨?_, fun h => by rw [below]; omega⟩
  unfold compute_sla.draw
  split
  · rename_i z; simp only [WP.spec_ok]; left; simp [z]
  rename_i z
  have z : listed.val ≠ 0 := by scalar_tac
  step as ⟨m, hm⟩
  have hm : m.val = first.val % 10000 := by simpa using hm
  split
  · simp only [WP.spec_ok]; right; scalar_tac
  rename_i g
  have g : m.val < chance.val := by scalar_tac
  step as ⟨p, hp⟩
  have := Nat.mod_lt second.val (Nat.pos_of_ne_zero z)
  exact ⟨by omega, hp, by omega⟩

/-! ## Why it doesn't pay to make something up -/
/-- Jobs side by side: of so many equal cases those in which somebody finds out, what a job pays, what it costs to do, and the bond that lies for it alone. -/
structure Case where
  cases : Nat
  found : Nat
  pay : Nat
  cost : Nat
  bond : Nat
def working : List Case → Int
  | [] => 0
  | j :: js => (j.cases : Int) * ((j.pay : Int) - j.cost) + working js
def cheating : List Case → Int
  | [] => 0
  | j :: js => ((j.cases : Int) - j.found) * j.pay - (j.found : Int) * j.bond + cheating js
/-- **However many jobs somebody has at a time, making something up pays less than working,** where the bond of each is above what it costs to do it, by how seldom somebody looks:
`cost · cases < found · (bond + pay)`, which is `bond > (cost − pay · s) / s` with `s = found / cases`. A bond that lies for several jobs at once would not do. -/
theorem cheat_says : ∀ js : List Case, js ≠ [] → (∀ j ∈ js, j.cases * j.cost < j.found * (j.bond + j.pay)) → cheating js < working js := by
  have one : ∀ j : Case, j.cases * j.cost < j.found * (j.bond + j.pay) →
      ((j.cases : Int) - j.found) * j.pay - (j.found : Int) * j.bond < (j.cases : Int) * ((j.pay : Int) - j.cost) := by
    intro j h
    have h' : (j.cases : Int) * j.cost < (j.found : Int) * ((j.bond : Int) + j.pay) := by exact_mod_cast h
    rw [Int.mul_add] at h'
    rw [Int.sub_mul, Int.mul_sub]
    omega
  intro js
  induction js with
  | nil => intro h; exact absurd rfl h
  | cons j js ih =>
    intro _ h
    have a := one j (h j (by simp))
    simp only [cheating, working]
    cases js with
    | nil => simp only [cheating, working]; omega
    | cons k ks =>
      have b := ih (by simp) fun x m => h x (by simp [m])
      omega

/-! ## Steps -/
/-- What a law says of a call, it says of what came of it. -/
theorem got {α} {x : Result α} {P : α → Prop} (h : x ⦃ P ⦄) : ∃ y, x = ok y ∧ P y := by
  cases x <;> simp_all
theorem from_bind {α β} {x : Result α} {f : α → Result β} {y : β} (h : (do let a ← x; f a) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x <;> simp_all
/-- **Nothing leads out of an ended job, and a claim is taken once:** only of an open one, and nothing opens one again. -/
theorem next_once (row now : Phase) (op : Op) (p : Phase) :
    compute_sla.next .Ended .Ended op ≠ ok (.Ok p) ∧
    (∀ coin, compute_sla.next row now (.Claim coin) = ok (.Ok p) → now = .Open) ∧
    (compute_sla.next row now op = ok (.Ok p) → p ≠ .Open) := by
  refine ⟨?_, ?_, ?_⟩
  · cases op <;> simp [compute_sla.next]
  · intro coin h
    cases now <;> first | rfl | (exfalso; simp [compute_sla.next] at h)
  · intro h e
    subst e
    cases op with
    | Refuse a => cases a <;> cases now <;> simp [compute_sla.next] at h
    | Claim a => cases a <;> cases now <;> simp [compute_sla.next] at h
    | Toss a => cases a <;> cases now <;> first | (simp [compute_sla.next] at h; done) | (cases row <;> simp [compute_sla.next] at h)
    | Report a => cases a <;> cases now <;> first | (simp [compute_sla.next] at h; done) | (cases row <;> simp [compute_sla.next] at h)
    | Show a b => cases a <;> cases b <;> cases now <;> simp [compute_sla.next] at h
    | Tell a => cases a <;> cases now <;> first | (simp [compute_sla.next] at h; done) | (cases row <;> simp [compute_sla.next] at h)
    | Missing => cases now <;> simp [compute_sla.next] at h
    | Challenge => cases now <;> simp [compute_sla.next] at h

/-! ## Times -/
theorem max64 : (core.num.U64.MAX).val = U64.max := by simp [core.num.U64.MAX, U64.rMax, U64.max, U64.numBits]
theorem rmax64 : U64.rMax = U64.max := by simp [U64.rMax, U64.max, U64.numBits]
theorem later_says (a ms : U64) : compute_sla.later a ms ⦃ r => r.val = min U64.max (a.val + ms.val) ⦄ := by
  have hm := max64
  have hr := rmax64
  have ha : a.val ≤ U64.max := by scalar_tac
  unfold compute_sla.later
  step as ⟨room, h⟩
  split
  · rename_i g; have g : room.val < ms.val := by scalar_tac
    simp only [WP.spec_ok]; omega
  · rename_i g; have g : ms.val ≤ room.val := by scalar_tac
    step as ⟨z, hz⟩
    omega
theorem past {a ms now : U64} (h : min U64.max (a.val + ms.val) ≤ now.val) : ∃ e, compute_sla.later a ms = ok e ∧ e.val ≤ now.val ∧ e.val ≤ a.val + ms.val := by
  obtain ⟨e, h1, h2⟩ := got (later_says a ms)
  exact ⟨e, h1, by omega, by omega⟩

def isTold : Answer → Bool
  | .Told _ _ => true
  | _ => false
theorem told_is (a : Answer) : compute_sla.told a = ok (isTold a) := by cases a <;> simp [compute_sla.told, isTold]
/-- Somebody who was drawn has said something, or it is for the judges in any case. -/
def hears (j : Job) (x : Answers) : Bool := j.wait || isTold x.a || isTold x.b || isTold x.c
theorem stage_is {j t x now s₁ s₂} (h₁ : compute_sla.lapse ⟨j.phase, j.since_ms⟩ j t (hears j x) now = ok s₁)
    (h₂ : compute_sla.lapse s₁ j t (hears j x) now = ok s₂) : compute_sla.stage j t x now = ok s₂ := by
  have b : (if j.wait then ok true else do
      let b ← compute_sla.told x.a
      if b then ok true else do
        let b1 ← compute_sla.told x.b
        if b1 then ok true else compute_sla.told x.c) = ok (hears j x) := by
    simp only [told_is, Aeneas.Std.bind_ok, hears]
    cases j.wait <;> cases isTold x.a <;> cases isTold x.b <;> simp
  unfold compute_sla.stage
  rw [b]
  simp only [Aeneas.Std.bind_ok, h₁, h₂]

section Lapse
variable {j : Job} {t : Times} {b : Bool} {now s : U64}
theorem late_at (h : j.deadline_ms.val ≤ now.val) : compute_sla.lapse ⟨.Open, s⟩ j t b now = ok ⟨.Late, j.deadline_ms⟩ := by
  have h : j.deadline_ms ≤ now := by scalar_tac
  simp [compute_sla.lapse, h]
theorem ready_at (h : min U64.max (s.val + t.toss_ms.val) ≤ now.val) :
    ∃ e, compute_sla.lapse ⟨.Claimed, s⟩ j t b now = ok ⟨.Ready, e⟩ ∧ e.val ≤ s.val + t.toss_ms.val := by
  obtain ⟨e, h1, h2, h3⟩ := past h
  exact ⟨e, by simp [compute_sla.lapse, h1, h2], h3⟩
theorem run_by (op : j.opened = true) (h : min U64.max (s.val + t.open_ms.val + j.span_ms.val) ≤ now.val) :
    ∃ e, compute_sla.lapse ⟨.Drawn, s⟩ j t b now = ok ⟨.Ready, e⟩ ∧ e.val ≤ s.val + t.open_ms.val + j.span_ms.val := by
  obtain ⟨o, o1, o2⟩ := got (later_says s t.open_ms)
  obtain ⟨e, h1, h2, h3⟩ := past (a := o) (ms := j.span_ms) (now := now) (by omega)
  exact ⟨e, by simp [compute_sla.lapse, op, o1, h1, h2], by omega⟩
theorem closed_at (op : j.opened = false) (h : min U64.max (s.val + t.open_ms.val) ≤ now.val) :
    ∃ e, compute_sla.lapse ⟨.Drawn, s⟩ j t b now = ok ⟨.Closed, e⟩ := by
  obtain ⟨e, h1, h2, _⟩ := past h
  exact ⟨e, by simp [compute_sla.lapse, op, h1, h2]⟩
theorem unshown_at (p : Phase) (hp : p = .Ready ∨ p = .Asked) (h : min U64.max (s.val + t.show_ms.val) ≤ now.val) :
    ∃ e, compute_sla.lapse ⟨p, s⟩ j t b now = ok ⟨.Unshown, e⟩ := by
  obtain ⟨e, h1, h2, _⟩ := past h
  rcases hp with rfl | rfl <;> exact ⟨e, by simp [compute_sla.lapse, h1, h2]⟩
theorem stood_at (h : min U64.max (s.val + t.window_ms.val) ≤ now.val) : ∃ e, compute_sla.lapse ⟨.Shown, s⟩ j t b now = ok ⟨.Stood, e⟩ := by
  obtain ⟨e, h1, h2, _⟩ := past h
  exact ⟨e, by simp [compute_sla.lapse, h1, h2]⟩
theorem seen_by (h : min U64.max (s.val + t.show_ms.val) ≤ now.val) :
    ∃ e, compute_sla.lapse ⟨.Seen, s⟩ j t b now = ok ⟨if b then .Heard else .Shown, e⟩ ∧ e.val ≤ s.val + t.show_ms.val := by
  obtain ⟨e, h1, h2, h3⟩ := past h
  exact ⟨e, by cases b <;> simp [compute_sla.lapse, h1, h2], h3⟩
theorem stays (p : Phase) (hp : p = .Late ∨ p = .Closed ∨ p = .Unshown ∨ p = .Stood ∨ p = .Heard) :
    compute_sla.lapse ⟨p, s⟩ j t b now = ok ⟨p, s⟩ := by
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [compute_sla.lapse]
end Lapse

/-! ## What was said -/
open Classical in
theorem same_is (a b : Said) : compute_sla.same a b = ok (decide (a = b)) := by
  obtain ⟨h1, l1, u1⟩ := a
  obtain ⟨h2, l2, u2⟩ := b
  unfold compute_sla.same
  by_cases p : h1 = h2 <;> by_cases q : l1 = l2 <;> by_cases r : u1 = u2 <;> simp [p, q, r]
open Classical in
theorem garbled_is (v : Said) : compute_sla.garbled v = ok (decide (v = compute_sla.GARBLED)) := by
  simp [compute_sla.garbled, same_is]
open Classical in
/-- What an answer comes to: a run that is as claimed, and whose output can't be had, is another result. -/
noncomputable def meantIs (claim v : Said) (delivered : Bool) : Said :=
  if delivered = true then v else if claim = v then compute_sla.UNDELIVERED else v
theorem meant_is (claim v : Said) (d : Bool) : compute_sla.meant claim v d = ok (meantIs claim v d) := by
  cases d <;> by_cases h : claim = v <;> simp [compute_sla.meant, meantIs, same_is, h]
theorem differs_ok (claim : Said) (a : Answer) : ∃ b, compute_sla.differs claim a = ok b := by
  cases a with
  | Told v d => cases d <;> by_cases h : claim = v <;> simp [compute_sla.differs, same_is, h]
  | _ => simp [compute_sla.differs]
theorem one_of {α} {c : Prop} [Decidable c] {x y : Result α} (hx : ∃ b, x = ok b) (hy : ∃ b, y = ok b) : ∃ b, (if c then x else y) = ok b := by
  split <;> assumption
theorem contested_ok (j : Job) (x : Answers) : ∃ b, compute_sla.contested j x = ok b := by
  obtain ⟨b₁, h₁⟩ := differs_ok j.claim x.a
  obtain ⟨b₂, h₂⟩ := differs_ok j.claim x.b
  obtain ⟨b₃, h₃⟩ := differs_ok j.claim x.c
  unfold compute_sla.contested
  simp only [h₁, h₂, h₃, Aeneas.Std.bind_ok]
  exact one_of ⟨_, rfl⟩ (one_of ⟨_, rfl⟩ (one_of ⟨_, rfl⟩ (one_of ⟨_, rfl⟩ ⟨_, rfl⟩)))

/-! ## It ends -/
section Ends
variable {j : Job} {t : Times} {x : Answers} {note : Option Said} {now e : U64}
theorem ended (p : Phase) (hp : p = .Late ∨ p = .Closed ∨ p = .Unshown ∨ p = .Stood) (h : compute_sla.stage j t x now = ok ⟨p, e⟩) :
    ∃ f, compute_sla.fate j t x note now = ok (some f) := by
  unfold compute_sla.fate
  rcases hp with rfl | rfl | rfl | rfl <;> simp [h]
theorem heard_ends (h : compute_sla.stage j t x now = ok ⟨.Heard, e⟩) (v : min U64.max (e.val + t.verdict_ms.val) ≤ now.val) :
    ∃ f, compute_sla.fate j t x note now = ok (some f) := by
  obtain ⟨c, hc⟩ := contested_ok j x
  obtain ⟨o, o1, o2, _⟩ := past v
  unfold compute_sla.fate
  cases c with
  | false => simp [h, hc]
  | true =>
    cases note with
    | none => simp [h, hc, o1, o2]
    | some n => by_cases q : j.claim = n <;> simp [h, hc, same_is, q]
end Ends
/-- Worked out from its row alone: by then it can end, whatever anybody does or leaves. -/
def horizon (j : Job) (t : Times) : Nat :=
  max j.deadline_ms.val (j.since_ms.val + t.toss_ms.val + t.open_ms.val + j.span_ms.val + t.show_ms.val + t.window_ms.val + t.verdict_ms.val)
theorem fate_comes (j : Job) (t : Times) (x : Answers) (note : Option Said) (now : U64) (alive : j.phase ≠ .Ended) (h : min U64.max (horizon j t) ≤ now.val) :
    ∃ f, compute_sla.fate j t x note now = ok (some f) := by
  unfold horizon at h
  have top : now.val ≤ U64.max := by scalar_tac
  cases hp : j.phase with
  | Open =>
    have dl : j.deadline_ms.val ≤ U64.max := by scalar_tac
    exact ended .Late (by simp) (stage_is (by rw [hp]; exact late_at (by omega)) (stays _ (by simp)))
  | Claimed =>
    obtain ⟨a, a1, a2⟩ := ready_at (j := j) (t := t) (b := hears j x) (now := now) (s := j.since_ms) (by omega)
    obtain ⟨b, b1⟩ := unshown_at (j := j) (t := t) (b := hears j x) (now := now) (s := a) .Ready (by simp) (by omega)
    exact ended .Unshown (by simp) (stage_is (by rw [hp]; exact a1) b1)
  | Drawn =>
    cases op : j.opened with
    | true =>
      obtain ⟨a, a1, a2⟩ := run_by (j := j) (t := t) (b := hears j x) (now := now) (s := j.since_ms) op (by omega)
      obtain ⟨b, b1⟩ := unshown_at (j := j) (t := t) (b := hears j x) (now := now) (s := a) .Ready (by simp) (by omega)
      exact ended .Unshown (by simp) (stage_is (by rw [hp]; exact a1) b1)
    | false =>
      obtain ⟨a, a1⟩ := closed_at (j := j) (t := t) (b := hears j x) (now := now) (s := j.since_ms) op (by omega)
      exact ended .Closed (by simp) (stage_is (by rw [hp]; exact a1) (stays _ (by simp)))
  | Ready =>
    obtain ⟨b, b1⟩ := unshown_at (j := j) (t := t) (b := hears j x) (now := now) (s := j.since_ms) .Ready (by simp) (by omega)
    exact ended .Unshown (by simp) (stage_is (by rw [hp]; exact b1) (stays _ (by simp)))
  | Asked =>
    obtain ⟨b, b1⟩ := unshown_at (j := j) (t := t) (b := hears j x) (now := now) (s := j.since_ms) .Asked (by simp) (by omega)
    exact ended .Unshown (by simp) (stage_is (by rw [hp]; exact b1) (stays _ (by simp)))
  | Shown =>
    obtain ⟨b, b1⟩ := stood_at (j := j) (t := t) (b := hears j x) (now := now) (s := j.since_ms) (by omega)
    exact ended .Stood (by simp) (stage_is (by rw [hp]; exact b1) (stays _ (by simp)))
  | Seen =>
    obtain ⟨a, a1, a2⟩ := seen_by (j := j) (t := t) (b := hears j x) (now := now) (s := j.since_ms) (by omega)
    cases hb : hears j x with
    | true =>
      rw [hb] at a1
      simp only [if_true] at a1
      refine heard_ends (e := a) (stage_is (s₁ := ⟨.Heard, a⟩) (by rw [hp, hb]; exact a1) (stays _ (by simp))) (by omega)
    | false =>
      rw [hb] at a1
      simp only [Bool.false_eq_true, if_false] at a1
      obtain ⟨b, b1⟩ := stood_at (j := j) (t := t) (b := false) (now := now) (s := a) (by omega)
      exact ended .Stood (by simp) (stage_is (s₁ := ⟨.Shown, a⟩) (by rw [hp, hb]; exact a1) (by rw [hb]; exact b1))
  | Heard => exact heard_ends (e := j.since_ms) (stage_is (by rw [hp]; exact stays _ (by simp)) (stays _ (by simp))) (by omega)
  | Late => exact ended .Late (by simp) (stage_is (by rw [hp]; exact stays _ (by simp)) (stays _ (by simp)))
  | Closed => exact ended .Closed (by simp) (stage_is (by rw [hp]; exact stays _ (by simp)) (stays _ (by simp)))
  | Unshown => exact ended .Unshown (by simp) (stage_is (by rw [hp]; exact stays _ (by simp)) (stays _ (by simp)))
  | Stood => exact ended .Stood (by simp) (stage_is (by rw [hp]; exact stays _ (by simp)) (stays _ (by simp)))
  | Ended => exact absurd hp alive

/-- Where it is for the judges, it ends by what they recorded or, without that, by their silence. -/
theorem judged_fate {j : Job} {t : Times} {x : Answers} {note : Option Said} {now : U64} {f : Fate} (jd : compute_sla.judged j t x now = ok true)
    (h : compute_sla.fate j t x note now = ok (some f)) :
    (note = none → f = .Silent) ∧ (∀ n, note = some n → (n = j.claim → f = .Upheld) ∧ (n ≠ j.claim → f = .Refuted)) := by
  unfold compute_sla.judged at jd
  obtain ⟨⟨p, e⟩, hs, jd⟩ := from_bind jd
  unfold compute_sla.fate at h
  rw [hs] at h
  simp only [Aeneas.Std.bind_ok] at h
  cases p <;> simp only [Result.ok.injEq, Bool.false_eq_true] at jd
  simp only [jd, Aeneas.Std.bind_ok, if_true] at h
  cases note with
  | none =>
    simp only at h
    refine ⟨fun _ => ?_, fun n k => by cases k⟩
    obtain ⟨o, -, h⟩ := from_bind h
    split at h
    · simp only [Result.ok.injEq, Option.some.injEq] at h; exact h.symm
    · simp at h
  | some m =>
    simp only at h
    have key : (j.claim = m → f = .Upheld) ∧ (j.claim ≠ m → f = .Refuted) := by
      by_cases q : j.claim = m
      · simp only [same_is, q, decide_true, Aeneas.Std.bind_ok, if_true, Result.ok.injEq, Option.some.injEq] at h
        exact ⟨fun _ => h.symm, fun c => absurd q c⟩
      · simp only [same_is, q, decide_false, Aeneas.Std.bind_ok, Bool.false_eq_true, if_false, Result.ok.injEq, Option.some.injEq] at h
        exact ⟨fun c => absurd c q, fun _ => h.symm⟩
    refine ⟨fun k => (by cases k), fun n k => ?_⟩
    rw [← Option.some.inj k]
    exact ⟨fun c => key.1 c.symm, fun c => key.2 fun d => c d.symm⟩

/-! ## Who gets what -/
/-- 2^120: what the program lets any one sum of a job be (`MOST`). -/
local notation "TOP" => 1329227995784915872903807060280344576
theorem most_val : compute_sla.MOST.val = TOP := by simp [compute_sla.MOST]
theorem big : U128.max = 340282366920938463463374607431768211455 := by simp [U128.max, U128.numBits]
structure Fits (j : Job) : Prop where
  escrow : j.escrow.val ≤ TOP
  locked : j.locked.val ≤ TOP
  challenge : j.challenge.val ≤ TOP
  pay : j.pay.val ≤ TOP
  fee : j.fee.val ≤ TOP

/-- What was put up for one of the three places: the pay for its check, and a stake if somebody was drawn for it, which is as much and the fee of the judges. -/
def put (pay fee : Nat) : Answer → Nat
  | .Unbought => 0
  | .Untossed => pay
  | .Nobody => pay
  | _ => pay + (pay + fee)
def putS (pay fee : Nat) : Seat → Nat
  | .Unbought => 0
  | .Spare => pay
  | .Kept => pay
  | _ => pay + (pay + fee)

open Classical in
/-- What a place comes to whose peer has shown something. -/
noncomputable def toldSeat (claim v : Said) (d : Bool) (note : Option Said) : Seat :=
  if v = compute_sla.GARBLED then .Garbled else match note with
    | none => .Paid
    | some n => if meantIs claim v d = n then .Right else .Wrong
theorem seat_says (f : Fate) (c : Said) (n : Option Said) (a : Answer) : ∃ s, compute_sla.seat f c n a = ok s ∧ (∀ p q, putS p q s = put p q a) ∧
    (s = .Kept → f = .Stands ∨ f = .Upheld) ∧ (s = .Wrong → n ≠ none) ∧ (∀ v d, a = .Told v d → s = toldSeat c v d n) := by
  cases a with
  | Told v d =>
    by_cases g : v = compute_sla.GARBLED
    · refine ⟨.Garbled, by simp [compute_sla.seat, garbled_is, g], fun _ _ => rfl, by simp, by simp, ?_⟩
      intro v' d' h; cases h; simp [toldSeat, g]
    · cases n with
      | none =>
        refine ⟨.Paid, by simp [compute_sla.seat, garbled_is, g], fun _ _ => rfl, by simp, by simp, ?_⟩
        intro v' d' h; cases h; simp [toldSeat, g]
      | some m =>
        by_cases q : meantIs c v d = m
        · refine ⟨.Right, by simp [compute_sla.seat, garbled_is, g, meant_is, same_is, q], fun _ _ => rfl, by simp, by simp, ?_⟩
          intro v' d' h; cases h; simp [toldSeat, g, q]
        · refine ⟨.Wrong, by simp [compute_sla.seat, garbled_is, g, meant_is, same_is, q], fun _ _ => rfl, by simp, by simp, ?_⟩
          intro v' d' h; cases h; simp [toldSeat, g, q]
  | _ => cases f <;> exact ⟨_, rfl, fun _ _ => rfl, by simp, by simp, by simp⟩

/-- Where the pay and the stake of one place go. -/
structure Goes (s : Seat) (f : Fate) (pay fee bps : Nat) (p : Split) : Prop where
  whole : p.peer.val + p.back.val + p.judges.val + p.executor.val + p.buyer.val = putS pay fee s
  paid : s = .Paid ∨ s = .Right → p.peer.val = pay ∧ p.back.val = pay + fee
  none_ : s ≠ .Paid → s ≠ .Right → p.peer.val = 0
  wrong : s = .Wrong → p.back.val = 0
  garbled : s = .Garbled → p.back.val = pay + fee
  missed : s = .Missed → p.back.val = pay + fee - share (pay + fee) bps
  executor : p.executor.val ≠ 0 → s = .Kept ∨ (s = .Wrong ∧ f = .Upheld)
  silent : f = .Silent → s ≠ .Wrong → p.judges.val = 0
theorem divided_says (s : Seat) (f : Fate) (pay fee : U128) (bps : U64) (hp : pay.val ≤ TOP) (hf : fee.val ≤ TOP) :
    compute_sla.divided s f pay fee bps ⦃ p => Goes s f pay.val fee.val bps.val p ⦄ := by
  have hb := big
  unfold compute_sla.divided
  step as ⟨stake, hs⟩
  cases s with
  | Missed =>
    simp only []
    have le := share_le stake.val bps.val
    step with share_says as ⟨lost, hl⟩
    step as ⟨back, h1⟩
    step as ⟨buyer, h2⟩
    rw [hs] at hl le
    constructor <;> simp [putS] <;> omega
  | Wrong =>
    cases f with
    | Upheld => simp only [WP.spec_ok]; constructor <;> simp [putS] <;> omega
    | _ =>
      simp only []
      step as ⟨buyer, h1⟩
      constructor <;> simp [putS] <;> omega
  | Garbled => cases f <;> simp only [WP.spec_ok] <;> constructor <;> simp [putS] <;> omega
  | _ => simp only [WP.spec_ok]; constructor <;> simp [putS] <;> omega

/-- The bill, less for lateness. 0 where there is none (`bill_less`: never for a claim of no more units than were agreed). -/
def due (j : Job) : Nat :=
  if j.claim.units.val ≤ j.max_units.val ∧ j.claim.units.val * j.price.val ≤ U128.max ∧ up (j.claim.units.val * j.price.val) 1000000000 ≤ j.escrow.val then
    up (j.claim.units.val * j.price.val) 1000000000 -
      (if j.elapsed_ms.val ≤ j.late_ms.val then 0 else share (up (j.claim.units.val * j.price.val) 1000000000) j.late_bps.val)
  else 0
theorem paid_says (j : Job) : compute_sla.paid j ⦃ r => r.1.val + r.2.val = j.escrow.val ∧ r.1.val = due j ⦄ := by
  have top : j.escrow.val ≤ U128.max := by scalar_tac
  unfold compute_sla.paid
  obtain ⟨o, eo, ho⟩ := got (bill_says j.claim.units j.max_units j.price j.escrow)
  rw [eo]
  simp only [Aeneas.Std.bind_ok]
  cases o with
  | none =>
    simp only at ho
    simp only [WP.spec_ok]
    unfold due
    rw [if_neg ho]
    simp
  | some p =>
    obtain ⟨p1, p2⟩ := p
    simp only at ho
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨h1, h2, h3, h4⟩ := ho
    refine WP.spec_mono (late_says p1 p2 j.elapsed_ms j.late_ms j.late_bps) ?_
    rintro ⟨r1, r2⟩ ⟨k1, _, k3⟩
    simp only at k1 k3 ⊢
    refine ⟨by omega, ?_⟩
    have all : j.claim.units.val ≤ j.max_units.val ∧ j.claim.units.val * j.price.val ≤ U128.max ∧ up (j.claim.units.val * j.price.val) 1000000000 ≤ j.escrow.val :=
      ⟨h1, h2, by omega⟩
    unfold due
    rw [if_pos all, ← h3]
    exact k3 (by omega)
theorem least_says (a b : U128) : compute_sla.least a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold compute_sla.least
  split <;> simp only [WP.spec_ok] <;> scalar_tac

/-- Where the escrow, the executor's bond and a challenger's bond go. -/
structure Left (j : Job) (f : Fate) (right missBps : Nat) (k : Rest) : Prop where
  whole : k.buyer.val + k.executor.val + k.judges.val + k.challenger.val + k.freed.val + k.each.val * right = j.escrow.val + j.locked.val + j.challenge.val
  each : k.each.val ≤ j.locked.val
  refuted : f = .Refuted → k.executor.val = 0 ∧ k.freed.val = 0
  lost : f = .Closed ∨ f = .Unshown → k.executor.val = 0 ∧ k.freed.val = 0
  late : f = .Late → k.executor.val = 0 ∧ k.freed.val = j.locked.val - share j.locked.val missBps
  silent : f = .Silent → k.executor.val = j.challenge.val ∧ k.freed.val = j.locked.val ∧ k.judges.val = 0
  stands : f = .Stands ∨ f = .Upheld → due j ≤ k.executor.val ∧ k.freed.val = j.locked.val
theorem refuted_says (j : Job) (F : Fits j) (bps missBps : U64) (right : U128) :
    compute_sla.refuted j bps right ⦃ k => Left j .Refuted right.val missBps.val k ⦄ := by
  have hb := big
  obtain ⟨F1, F2, F3, F4, F5⟩ := F
  unfold compute_sla.refuted
  obtain ⟨fee, ef, hf⟩ := got (least_says j.fee j.locked)
  rw [ef]
  simp only [Aeneas.Std.bind_ok]
  step as ⟨left, hl⟩
  split
  · obtain ⟨⟨b1, f1, z1⟩, es, s1, s2, s3⟩ := got (slash_says left j.escrow bps)
    simp only at s1 s2 s3
    have z := s3 (by omega)
    have le := share_le left.val bps.val
    rw [es]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    step as ⟨ch, hc⟩
    constructor <;> simp <;> omega
  rename_i nc
  have nc : j.challenge.val = 0 := by scalar_tac
  split
  · rename_i r0
    have r0 : right.val = 0 := by simp [r0]
    step as ⟨buyer, h1⟩
    constructor <;> simp <;> omega
  · rename_i r0
    have r0 : right.val ≠ 0 := by scalar_tac
    obtain ⟨⟨b1, f1, z1⟩, es, s1, s2, s3⟩ := got (slash_says left j.escrow bps)
    simp only at s1 s2 s3
    have z := s3 (by omega)
    have le := share_le left.val bps.val
    have dv := Nat.div_mul_le_self f1.val right.val
    have dl := Nat.div_le_self f1.val right.val
    rw [es]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    step as ⟨each, he⟩
    rw [← he] at dv dl
    have room : each.val * right.val ≤ U128.max := by omega
    step as ⟨given, hg⟩
    have gl : given.val ≤ f1.val := by rw [hg]; exact dv
    step as ⟨over, ho⟩
    step as ⟨buyer, hy⟩
    constructor <;> simp <;> omega
theorem rest_says (j : Job) (F : Fits j) (r : Rates) (f : Fate) (right : U128) :
    compute_sla.rest j r f right ⦃ k => Left j f right.val r.miss_bps.val k ⦄ := by
  have hb := big
  obtain ⟨F1, F2, F3, F4, F5⟩ := id F
  unfold compute_sla.rest
  cases f with
  | Late =>
    simp only []
    obtain ⟨⟨b1, f1⟩, es, s1, s2, s3, s4⟩ := got (miss_says j.locked j.escrow r.miss_bps)
    simp only at s1 s2 s3 s4
    have s := s4 (by omega)
    rw [es]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair, WP.spec_ok]
    constructor <;> simp <;> omega
  | Closed =>
    simp only []
    step as ⟨b, h⟩
    constructor <;> simp <;> omega
  | Unshown =>
    simp only []
    step as ⟨b, h⟩
    constructor <;> simp <;> omega
  | Stands =>
    simp only []
    obtain ⟨⟨p1, p2⟩, es, s1, s2⟩ := got (paid_says j)
    simp only at s1 s2
    rw [es]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair, WP.spec_ok]
    constructor <;> simp <;> omega
  | Upheld =>
    simp only []
    obtain ⟨⟨p1, p2⟩, es, s1, s2⟩ := got (paid_says j)
    simp only at s1 s2
    obtain ⟨fee, ef, hf⟩ := got (least_says j.fee j.challenge)
    rw [es]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    rw [ef]
    simp only [Aeneas.Std.bind_ok]
    step as ⟨won, hw⟩
    step as ⟨ex, he⟩
    constructor <;> simp <;> omega
  | Refuted => exact refuted_says j F r.finder_bps r.miss_bps right
  | Silent =>
    simp only [WP.spec_ok]
    constructor <;> simp <;> omega

/-- One who found what the judges did. -/
def cnt : Seat → Nat
  | .Right => 1
  | _ => 0
theorem found_says (s : Seat) : ∃ n, compute_sla.found s = ok n ∧ n.val = cnt s := by cases s <;> exact ⟨_, rfl, by simp [cnt]⟩
theorem four_says (a b c d : U128) (h : a.val + b.val + c.val + d.val ≤ U128.max) : compute_sla.four a b c d ⦃ r => r.val = a.val + b.val + c.val + d.val ⦄ := by
  unfold compute_sla.four
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  omega
theorem gets_says (s : Seat) (p : Split) (each : U128) (h : p.peer.val + each.val ≤ U128.max) :
    compute_sla.gets s p each ⦃ g => g.pay.val = p.peer.val + each.val * cnt s ∧ g.back.val = p.back.val ⦄ := by
  unfold compute_sla.gets
  cases s with
  | Right =>
    simp only []
    step as ⟨q, hq⟩
    simp [cnt, hq]
  | _ => simp [cnt]

/-- One of the three: what its place comes to, and where its pay and its stake go. -/
structure Place (j : Job) (r : Rates) (f : Fate) (note : Option Said) (each : Nat) (a : Answer) (s : Seat) (p : Split) (g : Gets) : Prop where
  seat : compute_sla.seat f j.claim note a = ok s
  goes : Goes s f j.pay.val j.fee.val r.miss_bps.val p
  pay : g.pay.val = p.peer.val + each * cnt s
  back : g.back.val = p.back.val
/-- All that an end is put together from. -/
def Parts (j : Job) (r : Rates) (x : Answers) (note : Option Said) (f : Fate) (e : End) : Prop :=
  ∃ sa sb sc k pa pb pc, Left j f (cnt sa + cnt sb + cnt sc) r.miss_bps.val k ∧
    Place j r f note k.each.val x.a sa pa e.a ∧ Place j r f note k.each.val x.b sb pb e.b ∧ Place j r f note k.each.val x.c sc pc e.c ∧
    e.buyer.val = k.buyer.val + pa.buyer.val + pb.buyer.val + pc.buyer.val ∧ e.executor.val = k.executor.val + pa.executor.val + pb.executor.val + pc.executor.val ∧
    e.judges.val = k.judges.val + pa.judges.val + pb.judges.val + pc.judges.val ∧ e.challenger.val = k.challenger.val ∧ e.freed.val = k.freed.val
theorem putS_le (pay fee : Nat) (s : Seat) : putS pay fee s ≤ pay + (pay + fee) := by cases s <;> simp [putS] <;> omega
theorem close_says (j : Job) (F : Fits j) (r : Rates) (x : Answers) (note : Option Said) (f : Fate) :
    compute_sla.close j r x note f ⦃ e => Parts j r x note f e ⦄ := by
  have hb := big
  obtain ⟨F1, F2, F3, F4, F5⟩ := id F
  obtain ⟨sa, ea, -⟩ := seat_says f j.claim note x.a
  obtain ⟨sb, eb, -⟩ := seat_says f j.claim note x.b
  obtain ⟨sc, ec, -⟩ := seat_says f j.claim note x.c
  obtain ⟨na, ena, ca⟩ := found_says sa
  obtain ⟨nb, enb, cb⟩ := found_says sb
  obtain ⟨nc, enc, cc⟩ := found_says sc
  have la : cnt sa ≤ 1 := by cases sa <;> simp [cnt]
  have lb : cnt sb ≤ 1 := by cases sb <;> simp [cnt]
  have lc : cnt sc ≤ 1 := by cases sc <;> simp [cnt]
  have z : (0#u128).val = 0 := by simp
  obtain ⟨right, er, hr⟩ := got (four_says na nb nc 0#u128 (by omega))
  have hr : right.val = cnt sa + cnt sb + cnt sc := by omega
  obtain ⟨k, ek, hk⟩ := got (rest_says j F r f right)
  rw [hr] at hk
  obtain ⟨pa, epa, ga⟩ := got (divided_says sa f j.pay j.fee r.miss_bps F4 F5)
  obtain ⟨pb, epb, gb⟩ := got (divided_says sb f j.pay j.fee r.miss_bps F4 F5)
  obtain ⟨pc, epc, gc⟩ := got (divided_says sc f j.pay j.fee r.miss_bps F4 F5)
  have wk := hk.whole
  have wa := ga.whole
  have wb := gb.whole
  have wc := gc.whole
  have ma := putS_le j.pay.val j.fee.val sa
  have mb := putS_le j.pay.val j.fee.val sb
  have mc := putS_le j.pay.val j.fee.val sc
  have me := hk.each
  obtain ⟨buyer, e1, h1⟩ := got (four_says k.buyer pa.buyer pb.buyer pc.buyer (by omega))
  obtain ⟨executor, e2, h2⟩ := got (four_says k.executor pa.executor pb.executor pc.executor (by omega))
  obtain ⟨judges, e3, h3⟩ := got (four_says k.judges pa.judges pb.judges pc.judges (by omega))
  obtain ⟨a, e4, h4, h4'⟩ := got (gets_says sa pa k.each (by omega))
  obtain ⟨b, e5, h5, h5'⟩ := got (gets_says sb pb k.each (by omega))
  obtain ⟨c, e6, h6, h6'⟩ := got (gets_says sc pc k.each (by omega))
  unfold compute_sla.close
  simp only [ea, eb, ec, ena, enb, enc, er, ek, epa, epb, epc, e1, e2, e3, e4, e5, e6, Aeneas.Std.bind_ok, WP.spec_ok]
  unfold Parts
  exact ⟨sa, sb, sc, k, pa, pb, pc, hk, ⟨ea, ga, h4, h4'⟩, ⟨eb, gb, h5, h5'⟩, ⟨ec, gc, h6, h6'⟩, h1, h2, h3, rfl, rfl⟩

variable {j : Job} {t : Times} {r : Rates} {x : Answers} {note : Option Said} {now : U64} {e : End}
theorem end_is (F : Fits j) (h : compute_sla.«end» j t r x note now = ok (some e)) :
    ∃ f, compute_sla.fate j t x note now = ok (some f) ∧ Parts j r x note f e := by
  unfold compute_sla.«end» at h
  obtain ⟨o, ho, h⟩ := from_bind h
  cases o with
  | none => simp at h
  | some f =>
    simp only at h
    obtain ⟨e', he, h⟩ := from_bind h
    simp only [Result.ok.injEq, Option.some.injEq] at h
    subst h
    have c := close_says j F r x note f
    rw [he] at c
    exact ⟨f, ho, (WP.spec_ok _).1 c⟩
/-- A place has what its answer comes to. -/
theorem place_seat {f : Fate} {each : Nat} {a : Answer} {s : Seat} {p : Split} {g : Gets} (h : Place j r f note each a s p g) :
    putS j.pay.val j.fee.val s = put j.pay.val j.fee.val a ∧ (s = .Kept → f = .Stands ∨ f = .Upheld) ∧ (s = .Wrong → note ≠ none) ∧
      (∀ v d, a = .Told v d → s = toldSeat j.claim v d note) := by
  obtain ⟨s', e', h1, h2, h3, h4⟩ := seat_says f j.claim note a
  have q := h.seat
  rw [e', Result.ok.injEq] at q
  subst q
  exact ⟨h1 _ _, h2, h3, h4⟩

/-- **Nothing is made or lost:** what everybody gets and what is free again is the escrow, the executor's bond, the challenger's, the pay for the checks and the stakes. -/
theorem end_keeps (F : Fits j) (h : compute_sla.«end» j t r x note now = ok (some e)) :
    e.buyer.val + e.executor.val + e.judges.val + e.challenger.val + e.freed.val + (e.a.pay.val + e.a.back.val) + (e.b.pay.val + e.b.back.val) + (e.c.pay.val + e.c.back.val) =
      j.escrow.val + j.locked.val + j.challenge.val + put j.pay.val j.fee.val x.a + put j.pay.val j.fee.val x.b + put j.pay.val j.fee.val x.c := by
  obtain ⟨f, -, sa, sb, sc, k, pa, pb, pc, hk, A, B, C, h1, h2, h3, h4, h5⟩ := end_is F h
  have wk := hk.whole
  rw [Nat.mul_add, Nat.mul_add] at wk
  have wa := A.goes.whole
  have wb := B.goes.whole
  have wc := C.goes.whole
  rw [(place_seat A).1] at wa
  rw [(place_seat B).1] at wb
  rw [(place_seat C).1] at wc
  have a1 := A.pay
  have a2 := A.back
  have b1 := B.pay
  have b2 := B.back
  have c1 := C.pay
  have c2 := C.back
  omega

/-- What the executor has of a place: nothing, unless the claim stands or was found to be right. -/
theorem place_none {f : Fate} {each : Nat} {a : Answer} {s : Seat} {p : Split} {g : Gets} (h : Place j r f note each a s p g) (s1 : f ≠ .Stands) (s2 : f ≠ .Upheld) : p.executor.val = 0 := by
  by_contra c
  rcases h.goes.executor c with k | ⟨_, k⟩
  · rcases (place_seat h).2.1 k with q | q
    · exact s1 q
    · exact s2 q
  · exact s2 k

/-- **A wrong claim earns nothing, and its bond is lost.** -/
theorem end_wrong (F : Fits j) {n : Said} (jd : compute_sla.judged j t x now = ok true) (wrong : n ≠ j.claim)
    (h : compute_sla.«end» j t r x (some n) now = ok (some e)) : e.executor.val = 0 ∧ e.freed.val = 0 := by
  obtain ⟨f, hf, sa, sb, sc, k, pa, pb, pc, hk, A, B, C, h1, h2, h3, h4, h5⟩ := end_is F h
  have q := ((judged_fate jd hf).2 n rfl).2 wrong
  subst q
  have a := place_none A (by simp) (by simp)
  have b := place_none B (by simp) (by simp)
  have c := place_none C (by simp) (by simp)
  have l := hk.refuted rfl
  omega
/-- **A right one is paid,** the bill and less only for lateness, and its bond is free, whatever those who were drawn said. -/
theorem end_honest (F : Fits j) (jd : compute_sla.judged j t x now = ok true) (h : compute_sla.«end» j t r x (some j.claim) now = ok (some e)) :
    due j ≤ e.executor.val ∧ e.freed.val = j.locked.val := by
  obtain ⟨f, hf, sa, sb, sc, k, pa, pb, pc, hk, A, B, C, h1, h2, h3, h4, h5⟩ := end_is F h
  have q := ((judged_fate jd hf).2 _ rfl).1 rfl
  subst q
  have l := hk.stands (.inr rfl)
  omega
/-- **Silence of the judges earns nothing from the escrow and costs no bond.** The executor has the bond of whoever challenged it and nobody answered, and the judges have nothing. -/
theorem end_silent (F : Fits j) (jd : compute_sla.judged j t x now = ok true) (h : compute_sla.«end» j t r x none now = ok (some e)) :
    e.executor.val = j.challenge.val ∧ e.freed.val = j.locked.val ∧ e.judges.val = 0 := by
  obtain ⟨f, hf, sa, sb, sc, k, pa, pb, pc, hk, A, B, C, h1, h2, h3, h4, h5⟩ := end_is F h
  have q := (judged_fate jd hf).1 rfl
  subst q
  have a := place_none A (by simp) (by simp)
  have b := place_none B (by simp) (by simp)
  have c := place_none C (by simp) (by simp)
  have l := hk.silent rfl
  have a' := A.goes.silent rfl fun w => (place_seat A).2.2.1 w rfl
  have b' := B.goes.silent rfl fun w => (place_seat B).2.2.1 w rfl
  have c' := C.goes.silent rfl fun w => (place_seat C).2.2.1 w rfl
  omega
/-- **A buyer gains nothing by a challenge that nobody answers:** with a bond of at least the escrow they have no more than if they had paid all of it. The pay for checks that nobody made
is theirs besides. -/
theorem end_buyer (F : Fits j) (jd : compute_sla.judged j t x now = ok true) (bond : j.escrow.val ≤ j.challenge.val)
    (h : compute_sla.«end» j t r x none now = ok (some e)) :
    e.buyer.val ≤ j.challenge.val + put j.pay.val j.fee.val x.a + put j.pay.val j.fee.val x.b + put j.pay.val j.fee.val x.c := by
  have a := end_keeps F h
  have b := end_silent F jd h
  omega

/-- What one of the three gets who showed `v`. -/
def Fair (j : Job) (note : Option Said) (v : Said) (d : Bool) (g : Gets) : Prop :=
  (v = compute_sla.GARBLED → g.pay.val = 0 ∧ g.back.val = j.pay.val + j.fee.val) ∧
  (v ≠ compute_sla.GARBLED → note = none → j.pay.val ≤ g.pay.val ∧ g.back.val = j.pay.val + j.fee.val) ∧
  (v ≠ compute_sla.GARBLED → ∀ n, note = some n →
    (meantIs j.claim v d = n → j.pay.val ≤ g.pay.val ∧ g.back.val = j.pay.val + j.fee.val) ∧
    (meantIs j.claim v d ≠ n → g.pay.val = 0 ∧ g.back.val = 0))
theorem place_fair {f : Fate} {each : Nat} {s : Seat} {p : Split} {g : Gets} {v : Said} {d : Bool} (h : Place j r f note each (.Told v d) s p g) : Fair j note v d g := by
  have q := (place_seat h).2.2.2 v d rfl
  have h1 := h.pay
  have h2 := h.back
  refine ⟨fun c => ?_, fun c n0 => ?_, fun c n hn => ⟨fun m => ?_, fun m => ?_⟩⟩
  · have q : s = .Garbled := by rw [q]; simp [toldSeat, c]
    subst q
    have a := h.goes.none_ (by simp) (by simp)
    have b := h.goes.garbled rfl
    simp only [cnt] at h1
    omega
  · have q : s = .Paid := by rw [q, n0]; simp [toldSeat, c]
    subst q
    have a := h.goes.paid (.inl rfl)
    omega
  · have q : s = .Right := by rw [q, hn]; simp [toldSeat, c, m]
    subst q
    have a := h.goes.paid (.inr rfl)
    omega
  · have q : s = .Wrong := by rw [q, hn]; simp [toldSeat, c, m]
    subst q
    have a := h.goes.none_ (by simp) (by simp)
    have b := h.goes.wrong rfl
    simp only [cnt] at h1
    omega
theorem told_fair (F : Fits j) (h : compute_sla.«end» j t r x note now = ok (some e)) {v : Said} {d : Bool} :
    (x.a = .Told v d → Fair j note v d e.a) ∧ (x.b = .Told v d → Fair j note v d e.b) ∧ (x.c = .Told v d → Fair j note v d e.c) := by
  obtain ⟨f, -, sa, sb, sc, k, pa, pb, pc, hk, A, B, C, -⟩ := end_is F h
  exact ⟨fun q => by rw [q] at A; exact place_fair A, fun q => by rw [q] at B; exact place_fair B, fun q => by rw [q] at C; exact place_fair C⟩
/-- Who sits at one of the three places, and what they get. -/
def At (x : Answers) (e : End) (a : Answer) (g : Gets) : Prop := (x.a = a ∧ g = e.a) ∨ (x.b = a ∧ g = e.b) ∨ (x.c = a ∧ g = e.c)
theorem at_fair (F : Fits j) (h : compute_sla.«end» j t r x note now = ok (some e)) {v : Said} {d : Bool} {g : Gets} (is : At x e (.Told v d) g) : Fair j note v d g := by
  have f := told_fair F h (v := v) (d := d)
  rcases is with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact f.1 q
  · exact f.2.1 q
  · exact f.2.2 q
/-- **Whoever shows what the judges find has all of their pay and stake, whatever the others say.** So does anybody who showed something, if the judges say nothing or aren't needed. -/
theorem end_checker (F : Fits j) (h : compute_sla.«end» j t r x note now = ok (some e)) {v : Said} {d : Bool} {g : Gets} (is : At x e (.Told v d) g)
    (ran : v ≠ compute_sla.GARBLED) (right : note = none ∨ note = some (meantIs j.claim v d)) : j.pay.val ≤ g.pay.val ∧ g.back.val = j.pay.val + j.fee.val := by
  have f := at_fair F h is
  rcases right with q | q
  · exact f.2.1 ran q
  · exact (f.2.2 ran _ q).1 rfl
/-- **Whoever shows anything else has nothing and loses the stake,** and whoever says that they couldn't open it has the stake back and nothing else. -/
theorem end_lazy (F : Fits j) (h : compute_sla.«end» j t r x note now = ok (some e)) {v : Said} {d : Bool} {g : Gets} (is : At x e (.Told v d) g) :
    (v = compute_sla.GARBLED → g.pay.val = 0 ∧ g.back.val = j.pay.val + j.fee.val) ∧
    (v ≠ compute_sla.GARBLED → ∀ n, note = some n → meantIs j.claim v d ≠ n → g.pay.val = 0 ∧ g.back.val = 0) := by
  have f := at_fair F h is
  exact ⟨f.1, fun c n q => (f.2.2 c n q).2⟩
/-- **No money is stuck:** from a time on that follows from its row, every job that hasn't ended can end, whatever anybody did or left. -/
theorem end_comes (F : Fits j) (alive : j.phase ≠ .Ended) (late : min U64.max (horizon j t) ≤ now.val) :
    ∃ e, compute_sla.«end» j t r x note now = ok (some e) := by
  obtain ⟨f, hf⟩ := fate_comes j t x note now alive late
  obtain ⟨e, he, -⟩ := got (close_says j F r x note f)
  exact ⟨e, by unfold compute_sla.«end»; simp [hf, he]⟩

#print axioms share_says
#print axioms share_le
#print axioms up_covers
#print axioms late_says
#print axioms bill_says
#print axioms bill_less
#print axioms bond_says
#print axioms slash_says
#print axioms miss_says
#print axioms lock_says
#print axioms withdraw_says
#print axioms reputation_says
#print axioms known_le
#print axioms known_worse
#print axioms ratchet_says
#print axioms draw_says
#print axioms cheat_says
#print axioms next_once
#print axioms end_keeps
#print axioms end_wrong
#print axioms end_honest
#print axioms end_silent
#print axioms end_buyer
#print axioms end_checker
#print axioms end_lazy
#print axioms end_comes
end ComputeSlaProof
