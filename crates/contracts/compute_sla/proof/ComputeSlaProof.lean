import ComputeSla
/-! The sums of the market for computation, proved about the Rust itself: `ComputeSla` is made from `src/lib.rs`. Each always ends, for any numbers, and comes to what anybody would write down; what is paid out is what was there. -/
open Aeneas Aeneas.Std Result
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
theorem unit_val : compute_sla.TOKENS_UNIT.val = 1000 := by simp [compute_sla.TOKENS_UNIT]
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
    compute_sla.bill_tokens used most price escrow ⦃ r => match r with
      | some (pay, refund) => used.val ≤ most.val ∧ pay.val = up (used.val * price.val) 1000 ∧ pay.val + refund.val = escrow.val
      | none => ¬ (used.val ≤ most.val ∧ used.val * price.val ≤ U128.max ∧ up (used.val * price.val) 1000 ≤ escrow.val) ⦄ := by
  unfold compute_sla.bill_tokens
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
        let i2 ← i1 / compute_sla.TOKENS_UNIT
        i2 + 1#u128) ⦃ (c : U128) => c.val = up raw.val 1000 ⦄ := by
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
      exact ⟨by scalar_tac, hc, by scalar_tac⟩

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

/-- What somebody is known for: of all that they tried how much was good and in time, in 10,000 parts, and less by a fixed amount for each fraud and each failed test. Who never did anything stands in the middle. -/
def known (jobs late frauds passed failed : Nat) : Nat :=
  (if jobs + passed + failed = 0 then 5000 else (jobs - late + passed) * 10000 / (jobs + passed + failed)) - (frauds * 2500 + failed * 2000)
theorem known_le (j l f p q) : known j l f p q ≤ 10000 := by
  unfold known; split
  · omega
  · have : (j - l + p) * 10000 / (j + p + q) ≤ 10000 := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (by omega))
    omega
/-- Another fraud never makes it better. -/
theorem known_worse (j l f p q) : known j l (f + 1) p q ≤ known j l f p q := by unfold known; omega
theorem reputation_says (jobs late frauds passed failed : U64) :
    compute_sla.reputation_bps jobs late frauds passed failed ⦃ r => r.val = known jobs.val late.val frauds.val passed.val failed.val ⦄ := by
  unfold compute_sla.reputation_bps
  have hd := bps_val
  have h5 : compute_sla.INITIAL_REPUTATION_BPS.val = 5000 := by simp [compute_sla.INITIAL_REPUTATION_BPS]
  have h25 : compute_sla.SLASH_REPUTATION_PENALTY_BPS.val = 2500 := by simp [compute_sla.SLASH_REPUTATION_PENALTY_BPS]
  have h20 : compute_sla.FINGERPRINT_FAIL_REPUTATION_PENALTY_BPS.val = 2000 := by simp [compute_sla.FINGERPRINT_FAIL_REPUTATION_PENALTY_BPS]
  have b1 : jobs.val ≤ U64.max := by scalar_tac
  have b2 : passed.val ≤ U64.max := by scalar_tac
  have b3 : failed.val ≤ U64.max := by scalar_tac
  have b4 : frauds.val ≤ U64.max := by scalar_tac
  have big : 100000 * U64.max ≤ U128.max := by simp [U64.max, U128.max, U64.numBits, U128.numBits]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have ei : i.val = jobs.val := by rw [hi]; simp
  have ei1 : i1.val = passed.val := by rw [hi1]; simp
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have ei3 : i3.val = failed.val := by rw [hi3]; simp
  step as ⟨trials, ht⟩
  have et : trials.val = jobs.val + passed.val + failed.val := by omega
  have base_says : (if trials = 0#u128 then ok (UScalar.cast .U128 compute_sla.INITIAL_REPUTATION_BPS) else do
      let on_time ← if jobs > late then do
          let i4 ← jobs - late
          ok (UScalar.cast .U128 i4)
        else ok 0#u128
      let i4 ← lift (UScalar.cast .U128 passed)
      let good ← on_time + i4
      let i5 ← good * compute_sla.BPS_DENOM
      i5 / trials) ⦃ (b : U128) => b.val = if jobs.val + passed.val + failed.val = 0 then 5000 else (jobs.val - late.val + passed.val) * 10000 / (jobs.val + passed.val + failed.val) ⦄ := by
    split
    · rename_i z; have z' : trials.val = 0 := by simp [z]
      rw [et] at z'; simp [z', h5]
    · rename_i z; have z' : trials.val ≠ 0 := by scalar_tac
      have on : (if jobs > late then do
          let i4 ← jobs - late
          ok (UScalar.cast .U128 i4)
        else ok 0#u128) ⦃ (x : U128) => x.val = jobs.val - late.val ⦄ := by
        split
        · step as ⟨y, hy⟩
          have : y.val = jobs.val - late.val := by scalar_tac
          simpa using this
        · simp only [WP.spec_ok]; scalar_tac
      step with on as ⟨x, hx⟩
      step as ⟨y, hy⟩
      have ey : y.val = passed.val := by rw [hy]; simp
      have less : x.val + y.val ≤ 2 * U64.max := by omega
      have fits1 : x.val + y.val ≤ U128.max := by omega
      step as ⟨g, hg⟩
      have less2 : g.val * 10000 ≤ U128.max := by omega
      have fits : g.val * compute_sla.BPS_DENOM.val ≤ U128.max := by rw [hd]; exact less2
      step as ⟨m, hm⟩
      step as ⟨b, hb⟩
      rw [hb, hm, hd, hg, hx, ey, et, if_neg (by omega)]
  step with base_says as ⟨base, hbase⟩
  step as ⟨i4, hi4⟩
  have e4 : i4.val = frauds.val := by rw [hi4]; simp
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  have e6 : i6.val = failed.val := by rw [hi6]; simp
  step as ⟨i7, hi7⟩
  step as ⟨pen, hpen⟩
  have ep : pen.val = frauds.val * 2500 + failed.val * 2000 := by rw [hpen, hi5, hi7, e4, e6, h25, h20]
  have top := known_le jobs.val late.val frauds.val passed.val failed.val
  have k : known jobs.val late.val frauds.val passed.val failed.val = base.val - pen.val := by rw [known, ← hbase, ep]
  split
  · step as ⟨z, hz⟩
    have ez : z.val = base.val - pen.val := by scalar_tac
    have ten : 10000 ≤ U64.max := by simp [U64.max, U64.numBits]
    have small : z.val ≤ U64.max := by omega
    have e : (UScalar.cast UScalarTy.U64 z).val = z.val := by simp; scalar_tac
    omega
  · rename_i g; have g : base.val ≤ pen.val := by scalar_tac
    simp only [WP.spec_ok]; rw [k]; simp; omega

/-- Each fraud and each failed test asks for more of a bond, up to the most that can be said. -/
theorem ratchet_says (base frauds failed : U64) :
    compute_sla.effective_bond_bps base frauds failed ⦃ r => r.val = min U64.max (base.val + frauds.val * 5000 + failed.val * 2500) ⦄ := by
  unfold compute_sla.effective_bond_bps
  have h50 : compute_sla.SLASH_BOND_RATCHET_BPS.val = 5000 := by simp [compute_sla.SLASH_BOND_RATCHET_BPS]
  have h25 : compute_sla.FINGERPRINT_FAIL_BOND_RATCHET_BPS.val = 2500 := by simp [compute_sla.FINGERPRINT_FAIL_BOND_RATCHET_BPS]
  have top : (core.num.U64.MAX).val = U64.max := by simp [core.num.U64.MAX, U64.rMax, U64.max, U64.numBits]
  have b1 : base.val ≤ U64.max := by scalar_tac
  have b2 : frauds.val ≤ U64.max := by scalar_tac
  have b3 : failed.val ≤ U64.max := by scalar_tac
  have big : 100000 * U64.max ≤ U128.max := by simp [U64.max, U128.max, U64.numBits, U128.numBits]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have e : i.val = base.val := by rw [hi]; simp
  have e1 : i1.val = frauds.val := by rw [hi1]; simp
  have e2 : i2.val = 5000 := by rw [hi2]; simpa using h50
  have m1 : i1.val * i2.val ≤ U128.max := by rw [e1, e2]; omega
  step as ⟨i3, hi3⟩
  rw [e1, e2] at hi3
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  have e5 : i5.val = failed.val := by rw [hi5]; simp
  have e6 : i6.val = 2500 := by rw [hi6]; simpa using h25
  have m2 : i5.val * i6.val ≤ U128.max := by rw [e5, e6]; omega
  step as ⟨i7, hi7⟩
  rw [e5, e6] at hi7
  step as ⟨sum, hs⟩
  step as ⟨i8, hi8⟩
  have e8 : i8.val = U64.max := by rw [hi8]; simpa using top
  split
  · rename_i g; have g : i8.val < sum.val := by scalar_tac
    simp only [WP.spec_ok]; omega
  · rename_i g; have g : sum.val ≤ i8.val := by scalar_tac
    have : (UScalar.cast UScalarTy.U64 sum).val = sum.val := by simp; scalar_tac
    simp only [WP.spec_ok]; omega

#print axioms share_says
#print axioms share_le
#print axioms up_covers
#print axioms late_says
#print axioms bill_says
#print axioms bond_says
#print axioms slash_says
#print axioms lock_says
#print axioms withdraw_says
#print axioms reputation_says
#print axioms known_le
#print axioms known_worse
#print axioms ratchet_says
end ComputeSlaProof
