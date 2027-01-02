import AdmissionRules
/-!
Laws of `crates/contracts/admission_rules`, proved about the Rust itself (`AdmissionRules` is made
from `src/lib.rs` by Charon and Aeneas):

1. `price` is overflow-free, exact, monotone in excess `E`, and upward-closed in refusal.
2. All share splits (`slash`, `complicit_parent_slash`, `deposit`) conserve the exact input amount.
3. `epoch_of` never moves an epoch backward.
4. Place state transitions and §3.3.1 laws: `filling_delta` matches `fillsSpec`, `Struck` is absorbing,
   `Leave` is refused while a case is open or `Dormant` and keeps `Lapsed` as `Lapsed`, `Left`
   returns via `return_place` (shifting age & held `bond_epoch`, preserving penalties, and requiring
   the next epoch) unless its bond ended (becoming `Lapsed`, refusing `return`), `Left` accepts
   `Answered`/`rekey`/`Silent`/`Lapse` (lapsing to `Lapsed`), `admission_bond` conserves `pays =
   fee + bond`, penalties never shorten (Law 7), `slash_held` and `slash_other_bond` enforce
   single-reward and pool-whole slashing, `can_challenge` blocks `Struck` and bondless `Left`,
   `bond_releasable` respects `bond_epoch` and `silent_since`, and `is_tenured` distinguishes
   opening founders from added founders and allows non-`Held` bonds.
5. Non-locking config bounds (`min_pool_most`, `pool_most_valid`, `epoch_ms_valid`,
   `config_notice_valid`, `zk_root_age_valid`).
-/
open Aeneas Aeneas.Std Result
namespace AdmissionRulesProof
open admission_rules

private theorem told {α : Type} {x : Result α} {a : α} {p : α → Prop}
    (e : x = ok a) (s : WP.spec x p) : p a := by
  rw [e] at s; simpa using s

private theorem ends {α : Type} {x : Result α} {p : α → Prop}
    (h : WP.spec x p) : ∃ y, x = ok y ∧ p y := by
  cases x <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]

private theorem q128_val : admission_rules.Q_U128.val = 65536 := by
  simp [admission_rules.Q_U128]

private theorem max_base_val : admission_rules.MAX_BASE.val = 18446744073709551615 := by
  simp [admission_rules.MAX_BASE]

private theorem max_exp_val : admission_rules.MAX_EXPONENT_Q.val = 2621440 := by
  simp [admission_rules.MAX_EXPONENT_Q]

private theorem max_u32_val : admission_rules.MAX_U32.val = U32.max := by
  simp [admission_rules.MAX_U32, U32.max, U32.numBits]

private theorem tenured_epochs_val : admission_rules.TENURED_EPOCHS.val = 13 := by
  simp [admission_rules.TENURED_EPOCHS]

private theorem third_u128_val :
    admission_rules.THIRD_U128.val = 113427455640312821154458202477256070485 := by
  simp [admission_rules.THIRD_U128]

private theorem barred_forever_val : admission_rules.BARRED_FOREVER.val = U32.max := by
  simp [admission_rules.BARRED_FOREVER, U32.max, U32.numBits]

private theorem return_cooldown_val : admission_rules.RETURN_COOLDOWN_EPOCHS.val = 1 := by
  simp [admission_rules.RETURN_COOLDOWN_EPOCHS]

private theorem max_u128_val : admission_rules.MAX_U128.val = U128.max := by
  simp [admission_rules.MAX_U128, U128.max, U128.numBits]

private theorem sixth_u128_val :
    admission_rules.SIXTH_U128.val = 56713727820156410577229101238628035242 := by
  simp [admission_rules.SIXTH_U128]

private theorem thirtysecond_u128_val :
    admission_rules.THIRTYSECOND_U128.val = 10633823966279326983230456482242756607 := by
  simp [admission_rules.THIRTYSECOND_U128]

private theorem min_epoch_ms_val : admission_rules.MIN_EPOCH_MS.val = 86400000 := by
  simp [admission_rules.MIN_EPOCH_MS]

private theorem max_epoch_ms_val : admission_rules.MAX_EPOCH_MS.val = 4838400000 := by
  simp [admission_rules.MAX_EPOCH_MS]

private theorem min_config_notice_ms_val : admission_rules.MIN_CONFIG_NOTICE_MS.val = 345600000 := by
  simp [admission_rules.MIN_CONFIG_NOTICE_MS]

private theorem max_config_notice_ms_val : admission_rules.MAX_CONFIG_NOTICE_MS.val = 2419200000 := by
  simp [admission_rules.MAX_CONFIG_NOTICE_MS]

private theorem min_zk_root_age_ms_val : admission_rules.MIN_ZK_ROOT_AGE_MS.val = 3600000 := by
  simp [admission_rules.MIN_ZK_ROOT_AGE_MS]

private theorem max_zk_root_age_ms_val : admission_rules.MAX_ZK_ROOT_AGE_MS.val = 1209600000 := by
  simp [admission_rules.MAX_ZK_ROOT_AGE_MS]

/-! ## 1. Price curve and monotonicity in excess `E` -/

/-- Exact Q16 exponent `t = floor((floor(E^2 / Q) + 3 * E) / 2)`. -/
def priceExp (e : Nat) : Nat := (e * e / 65536 + 3 * e) / 2

/-- Piecewise-linear `Q * 2^(t / Q)` between integer powers of two. -/
def pricePow (t : Nat) : Nat := (65536 + t % 65536) * 2 ^ (t / 65536)

/-- Exact integer admission fee for `base` and Q16 excess `e`. -/
def priceSpec (base e : Nat) : Nat :=
  base * (65536 + priceExp e % 65536) * 2 ^ (priceExp e / 65536) / 65536

theorem priceExp_mono {e1 e2 : Nat} (h : e1 ≤ e2) : priceExp e1 ≤ priceExp e2 := by
  unfold priceExp
  have hsq : e1 * e1 / 65536 ≤ e2 * e2 / 65536 := Nat.div_le_div_right (Nat.mul_le_mul h h)
  omega

theorem pricePow_step (t : Nat) : pricePow t ≤ pricePow (t + 1) := by
  unfold pricePow
  by_cases h : t % 65536 + 1 < 65536
  · have hdiv : (t + 1) / 65536 = t / 65536 := by omega
    have hmod : (t + 1) % 65536 = t % 65536 + 1 := by omega
    rw [hdiv, hmod]
    exact Nat.mul_le_mul_right _ (by omega)
  · have hrem : t % 65536 = 65535 := by omega
    have hdiv : (t + 1) / 65536 = t / 65536 + 1 := by omega
    have hmod : (t + 1) % 65536 = 0 := by omega
    rw [hrem, hdiv, hmod, Nat.add_zero]
    calc (65536 + 65535) * 2 ^ (t / 65536)
        ≤ (65536 * 2) * 2 ^ (t / 65536) := Nat.mul_le_mul_right _ (by decide)
      _ = 65536 * (2 ^ (t / 65536) * 2) := by rw [Nat.mul_right_comm, Nat.mul_assoc]
      _ = 65536 * 2 ^ (t / 65536 + 1) := by rw [← Nat.pow_succ]

theorem pricePow_mono {t1 t2 : Nat} (h : t1 ≤ t2) : pricePow t1 ≤ pricePow t2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (pricePow_step _)

private theorem bit_step_pow (r b k w : Nat) (hr : r = 2 ^ k) (hb : b < 2) :
    (if b = 1 then r * 2 ^ w else r) = 2 ^ (k + w * b) := by
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · simp [hr]
  · simp [hr, Nat.pow_add]

theorem mul_bit_says (acc bit factor : U128) (h : acc.val * factor.val ≤ U128.max) :
    admission_rules.mul_bit acc bit factor ⦃ out =>
      out.val = if bit.val = 1 then acc.val * factor.val else acc.val ⦄ := by
  unfold admission_rules.mul_bit
  split <;> rename_i hb
  · have hb1 : bit.val = 1 := by simp [hb]
    step as ⟨out, hout⟩
    rw [hout, if_pos hb1]
  · have hb0 : bit.val ≠ 1 := by scalar_tac
    simp [WP.spec_ok, hb0]

theorem pow2_u40_says (i : U128) (hi : i.val < 64) :
    admission_rules.pow2_u40 i ⦃ r => r.val = 2 ^ i.val ⦄ := by
  have hmax : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]
  unfold admission_rules.pow2_u40
  step as ⟨b0, hb0⟩
  have hb0' : b0.val = i.val % 2 := by simpa using hb0
  have hb0_lt : b0.val < 2 := by omega
  have hm0 : (1#u128).val * (2#u128).val ≤ U128.max := by simp [hmax]
  step with mul_bit_says 1#u128 b0 2#u128 hm0 as ⟨r1, hr1⟩
  have hr1_eq : r1.val = 2 ^ (0 + 1 * b0.val) := by
    rw [hr1]
    exact bit_step_pow 1 b0.val 0 1 rfl hb0_lt
  have hr1_le : r1.val ≤ 2 := by
    rw [hr1_eq]; rcases (show b0.val = 0 ∨ b0.val = 1 by omega) with h | h <;> simp [h]
  step as ⟨i1, hi1⟩
  have hi1' : i1.val = i.val / 2 := by simpa using hi1
  step as ⟨b1, hb1⟩
  have hb1' : b1.val = i1.val % 2 := by simpa using hb1
  have hb1_lt : b1.val < 2 := by omega
  have hm1 : r1.val * (4#u128).val ≤ U128.max := by
    have h4 : (4#u128).val = 4 := by simp
    rw [h4, hmax]; omega
  step with mul_bit_says r1 b1 4#u128 hm1 as ⟨r2, hr2⟩
  have hr2_eq : r2.val = 2 ^ (0 + 1 * b0.val + 2 * b1.val) := by
    rw [hr2]
    exact bit_step_pow r1.val b1.val (0 + 1 * b0.val) 2 hr1_eq hb1_lt
  have hr2_le : r2.val ≤ 8 := by
    rw [hr2_eq]
    have he : 0 + 1 * b0.val + 2 * b1.val ≤ 3 := by omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) he) (by decide)
  step as ⟨i2, hi2⟩
  have hi2' : i2.val = i1.val / 2 := by simpa using hi2
  step as ⟨b2, hb2⟩
  have hb2' : b2.val = i2.val % 2 := by simpa using hb2
  have hb2_lt : b2.val < 2 := by omega
  have hm2 : r2.val * (16#u128).val ≤ U128.max := by
    have h16 : (16#u128).val = 16 := by simp
    rw [h16, hmax]; omega
  step with mul_bit_says r2 b2 16#u128 hm2 as ⟨r3, hr3⟩
  have hr3_eq : r3.val = 2 ^ (0 + 1 * b0.val + 2 * b1.val + 4 * b2.val) := by
    rw [hr3]
    exact bit_step_pow r2.val b2.val (0 + 1 * b0.val + 2 * b1.val) 4 hr2_eq hb2_lt
  have hr3_le : r3.val ≤ 128 := by
    rw [hr3_eq]
    have he : 0 + 1 * b0.val + 2 * b1.val + 4 * b2.val ≤ 7 := by omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) he) (by decide)
  step as ⟨i3, hi3⟩
  have hi3' : i3.val = i2.val / 2 := by simpa using hi3
  step as ⟨b3, hb3⟩
  have hb3' : b3.val = i3.val % 2 := by simpa using hb3
  have hb3_lt : b3.val < 2 := by omega
  have hm3 : r3.val * (256#u128).val ≤ U128.max := by
    have h256 : (256#u128).val = 256 := by simp
    rw [h256, hmax]; omega
  step with mul_bit_says r3 b3 256#u128 hm3 as ⟨r4, hr4⟩
  have hr4_eq : r4.val = 2 ^ (0 + 1 * b0.val + 2 * b1.val + 4 * b2.val + 8 * b3.val) := by
    rw [hr4]
    exact bit_step_pow r3.val b3.val (0 + 1 * b0.val + 2 * b1.val + 4 * b2.val) 8 hr3_eq hb3_lt
  have hr4_le : r4.val ≤ 32768 := by
    rw [hr4_eq]
    have he : 0 + 1 * b0.val + 2 * b1.val + 4 * b2.val + 8 * b3.val ≤ 15 := by omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) he) (by decide)
  step as ⟨i4, hi4⟩
  have hi4' : i4.val = i3.val / 2 := by simpa using hi4
  step as ⟨b4, hb4⟩
  have hb4' : b4.val = i4.val % 2 := by simpa using hb4
  have hb4_lt : b4.val < 2 := by omega
  have hm4 : r4.val * (65536#u128).val ≤ U128.max := by
    have h65 : (65536#u128).val = 65536 := by simp
    rw [h65, hmax]; omega
  step with mul_bit_says r4 b4 65536#u128 hm4 as ⟨r5, hr5⟩
  have hr5_eq : r5.val = 2 ^ (0 + 1 * b0.val + 2 * b1.val + 4 * b2.val + 8 * b3.val + 16 * b4.val) := by
    rw [hr5]
    exact bit_step_pow r4.val b4.val (0 + 1 * b0.val + 2 * b1.val + 4 * b2.val + 8 * b3.val) 16 hr4_eq hb4_lt
  have hr5_le : r5.val ≤ 2147483648 := by
    rw [hr5_eq]
    have he : 0 + 1 * b0.val + 2 * b1.val + 4 * b2.val + 8 * b3.val + 16 * b4.val ≤ 31 := by omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) he) (by decide)
  step as ⟨i5, hi5⟩
  have hi5' : i5.val = i4.val / 2 := by simpa using hi5
  step as ⟨b5, hb5⟩
  have hb5' : b5.val = i5.val % 2 := by simpa using hb5
  have hb5_lt : b5.val < 2 := by omega
  have hm5 : r5.val * (4294967296#u128).val ≤ U128.max := by
    have h4g : (4294967296#u128).val = 4294967296 := by simp
    rw [h4g, hmax]; omega
  step with mul_bit_says r5 b5 4294967296#u128 hm5 as ⟨r6, hr6⟩
  have hr6_eq : r6.val = 2 ^ (0 + 1 * b0.val + 2 * b1.val + 4 * b2.val + 8 * b3.val + 16 * b4.val + 32 * b5.val) := by
    rw [hr6]
    exact bit_step_pow r5.val b5.val (0 + 1 * b0.val + 2 * b1.val + 4 * b2.val + 8 * b3.val + 16 * b4.val) 32 hr5_eq hb5_lt
  have hsum : 0 + 1 * b0.val + 2 * b1.val + 4 * b2.val + 8 * b3.val + 16 * b4.val + 32 * b5.val = i.val := by
    omega
  rw [hr6_eq, hsum]

/-- **`price` always terminates without overflow,** refusing iff `base` is outside `1..2^64` or
    `priceExp e > 40 * Q`, and otherwise returning exact `priceSpec base e`. -/
theorem price_says (base : U128) (e : U64) :
    admission_rules.price base e ⦃ r => match r with
      | none => base.val = 0 ∨ 18446744073709551615 < base.val ∨ 2621440 < priceExp e.val
      | some out => 1 ≤ base.val ∧ base.val ≤ 18446744073709551615 ∧ priceExp e.val ≤ 2621440 ∧
          out.val = priceSpec base.val e.val ⦄ := by
  have hq := q128_val
  have hmb := max_base_val
  have hme := max_exp_val
  have hmax : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]
  have h64 : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  unfold admission_rules.price
  split
  · simp only [WP.spec_ok]; left; scalar_tac
  rename_i hbase0
  have hbase_pos : 1 ≤ base.val := by scalar_tac
  split
  · simp only [WP.spec_ok]; right; left; scalar_tac
  rename_i hbase_le
  have hbase_ub : base.val ≤ 18446744073709551615 := by scalar_tac
  step as ⟨eu, heu⟩
  have heuv : eu.val = e.val := by rw [heu]; simp
  have heu_ub : eu.val ≤ 18446744073709551615 := by rw [heuv]; scalar_tac
  have hsq_fit : eu.val * eu.val ≤ U128.max :=
    Nat.le_trans (Nat.mul_le_mul heu_ub heu_ub) (by rw [hmax]; decide)
  step as ⟨sq, hsq⟩
  step as ⟨sq_q, hsq_q⟩
  have hlin_fit : 3 * eu.val ≤ U128.max := by rw [hmax]; omega
  step as ⟨lin, hlin⟩
  have hsq_q_ub : sq_q.val ≤ 2 ^ 112 := by
    rw [hsq_q, hq, hsq]
    exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul heu_ub heu_ub)) (by decide)
  have hlin_ub : lin.val ≤ 3 * 18446744073709551615 := by
    have hlin' : lin.val = 3 * eu.val := by simpa using hlin
    omega
  have hsum_fit : sq_q.val + lin.val ≤ U128.max := by
    rw [hmax]; omega
  step as ⟨sum, hsum⟩
  step as ⟨t, ht⟩
  have ht_eq : t.val = priceExp e.val := by
    rw [ht, hsum, hsq_q, hsq, hlin, hq, heuv]
    simp [priceExp]
  split
  · simp only [WP.spec_ok]; right; right; rw [← ht_eq]; scalar_tac
  rename_i ht_le
  have ht_ub : t.val ≤ 2621440 := by scalar_tac
  step as ⟨i, hi⟩
  step as ⟨f, hf⟩
  have hi_eq : i.val = t.val / 65536 := by rw [hi, hq]
  have hf_eq : f.val = t.val % 65536 := by rw [hf, hq]
  have hi_lt : i.val < 64 := by omega
  have hi_le40 : i.val ≤ 40 := by omega
  have hf_lt : f.val < 65536 := by omega
  have hqf_fit : admission_rules.Q_U128.val + f.val ≤ U128.max := by rw [hq, hmax]; omega
  step as ⟨qf, hqf⟩
  have hqf_ub : qf.val ≤ 131071 := by rw [hqf, hq]; omega
  step with pow2_u40_says i hi_lt as ⟨pow, hpow⟩
  have hpow_ub : pow.val ≤ 2 ^ 40 := by
    rw [hpow]; exact Nat.pow_le_pow_right (by decide) hi_le40
  have hprod_fit : base.val * qf.val ≤ U128.max :=
    Nat.le_trans (Nat.mul_le_mul hbase_ub hqf_ub) (by rw [hmax]; decide)
  step as ⟨prod, hprod⟩
  have hprod_ub : prod.val ≤ 18446744073709551615 * 131071 := by
    rw [hprod]; exact Nat.mul_le_mul hbase_ub hqf_ub
  have hscaled_fit : prod.val * pow.val ≤ U128.max :=
    Nat.le_trans (Nat.mul_le_mul hprod_ub hpow_ub) (by rw [hmax]; decide)
  step as ⟨scaled, hscaled⟩
  step as ⟨out, hout⟩
  refine ⟨hbase_pos, hbase_ub, by omega, ?_⟩
  rw [hout, hscaled, hprod, hqf, hpow, hi_eq, hf_eq, hq, ht_eq]
  rfl

/-- **`price` is monotone in excess `E`:** increasing `E` never lowers an accepted fee. -/
theorem price_monotone {base : U128} {e1 e2 : U64} {p1 p2 : U128} (hle : e1.val ≤ e2.val)
    (h1 : admission_rules.price base e1 = ok (some p1))
    (h2 : admission_rules.price base e2 = ok (some p2)) : p1.val ≤ p2.val := by
  have s1 := told h1 (price_says base e1)
  have s2 := told h2 (price_says base e2)
  rw [s1.2.2.2, s2.2.2.2]
  unfold priceSpec
  rw [Nat.mul_assoc base.val, Nat.mul_assoc base.val]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left base.val (pricePow_mono (priceExp_mono hle)))

/-- **Refusal is upward-closed in `E`:** once `price` refuses `e1`, it refuses every `e2 ≥ e1`. -/
theorem price_refusal_upward_closed {base : U128} {e1 e2 : U64} (hle : e1.val ≤ e2.val)
    (h1 : admission_rules.price base e1 = ok none) :
    admission_rules.price base e2 = ok none := by
  have s1 := told h1 (price_says base e1)
  obtain ⟨r, hr, sr⟩ := ends (price_says base e2)
  cases r with
  | none => exact hr
  | some p =>
    obtain ⟨sr1, sr2, sr3, _⟩ := sr
    have hexp := priceExp_mono hle
    rcases s1 with h0 | hbig | htoo
    · omega
    · omega
    · omega

/-- **`price` never panics or overflows** on any `(base, e)`. -/
theorem price_total (base : U128) (e : U64) : ∃ r, admission_rules.price base e = ok r :=
  let ⟨r, hr, _⟩ := ends (price_says base e); ⟨r, hr⟩

/-- **`total_cost` computes `3 * fee` iff it fits in `u128`.** -/
theorem total_cost_says (fee : U128) :
    admission_rules.total_cost fee ⦃ r => match r with
      | none => U128.max < 3 * fee.val
      | some c => 3 * fee.val ≤ U128.max ∧ c.val = 3 * fee.val ⦄ := by
  have ht := third_u128_val
  have hmax : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]
  unfold admission_rules.total_cost
  split <;> rename_i h
  · have hgt : 113427455640312821154458202477256070485 < fee.val := by
      rw [← ht]; scalar_tac
    simp only [WP.spec_ok]; rw [hmax]; omega
  · have hle : fee.val ≤ 113427455640312821154458202477256070485 := by
      rw [← ht]; scalar_tac
    have hfit : 3 * fee.val ≤ U128.max := by rw [hmax]; omega
    step as ⟨c, hc⟩
    have hc' : c.val = 3 * fee.val := by simpa using hc
    exact ⟨hfit, hc'⟩

/-- **`admission_bond` accepts iff `pays >= 3 * fee` (without overflow), conserving `fee + bond = pays`
    with `bond >= 2 * fee` so every overpayment goes to the refundable bond (§3.2).** -/
theorem admission_bond_says (fee pays : U128) :
    admission_rules.admission_bond fee pays ⦃ r => match r with
      | none => U128.max < 3 * fee.val ∨ pays.val < 3 * fee.val
      | some b => 3 * fee.val ≤ U128.max ∧ 3 * fee.val ≤ pays.val ∧
          fee.val + b.val = pays.val ∧ 2 * fee.val ≤ b.val ⦄ := by
  unfold admission_rules.admission_bond
  step with total_cost_says fee as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [WP.spec_ok]; left; exact ho
  | some min_pays =>
    obtain ⟨hfit, hmin⟩ := ho
    dsimp only
    split <;> rename_i hlt
    · have hlt' : pays.val < 3 * fee.val := by
        have : pays.val < min_pays.val := by scalar_tac
        omega
      simp only [WP.spec_ok]; right; exact hlt'
    · have hge : 3 * fee.val ≤ pays.val := by
        have : min_pays.val ≤ pays.val := by scalar_tac
        omega
      have hfe : fee.val ≤ pays.val := by omega
      step as ⟨b, hb⟩
      exact ⟨hfit, hge, by omega, by omega⟩

/-! ## 2. Conservation of slashing and deposit shares -/

/-- **`slash` conserves the bond for every amount (including odd values and `u128::MAX`).** -/
theorem slash_says (bond : U128) (reported : Bool) :
    admission_rules.slash bond reported ⦃ s =>
      s.reporter.val + s.pool.val = bond.val ∧
      (reported = false → s.reporter.val = 0 ∧ s.pool.val = bond.val) ∧
      (reported = true → s.reporter.val = bond.val / 2 ∧ s.reporter.val ≤ s.pool.val) ⦄ := by
  unfold admission_rules.slash
  split <;> rename_i hr
  · step as ⟨rep, hrep⟩
    have hrep' : rep.val = bond.val / 2 := by simpa using hrep
    have hle : rep.val ≤ bond.val := by rw [hrep']; exact Nat.div_le_self _ _
    step as ⟨pl, hpl⟩
    refine ⟨by omega, fun h => by simp [hr] at h, fun _ => ⟨hrep', by omega⟩⟩
  · have hrf : reported = false := by cases reported <;> simp_all
    simp only [WP.spec_ok]
    refine ⟨by simp, fun _ => by simp, fun h => by simp [hrf] at h⟩

theorem slash_sums_to_bond {bond : U128} {reported : Bool} {s : SlashShares}
    (h : admission_rules.slash bond reported = ok s) : s.reporter.val + s.pool.val = bond.val :=
  (told h (slash_says bond reported)).1

/-- **`slash_held` pays a reward only if the bond is still `Held`, conserving the bond when held
    and returning zero otherwise (§3.3.1 rule 6).** -/
theorem slash_held_says (bond : U128) (bst : BondState) (reported : Bool) :
    admission_rules.slash_held bond bst reported ⦃ s =>
      (bst = .Held → s.reporter.val + s.pool.val = bond.val ∧ s.reporter.val ≤ s.pool.val) ∧
      (bst ≠ .Held → s.reporter.val = 0 ∧ s.pool.val = 0) ⦄ := by
  unfold admission_rules.slash_held
  cases bst with
  | Held =>
    step with slash_says bond reported as ⟨s, hsum, hfalse, htrue⟩
    refine ⟨hsum, ?_, fun h => absurd rfl h⟩
    cases reported with
    | false => obtain ⟨hr0, _⟩ := hfalse rfl; omega
    | true => exact (htrue rfl).2
  | Back => simp [WP.spec_ok]
  | Slashed => simp [WP.spec_ok]

/-- **`slash_other_bond` sends a held bond posted for another place whole to the pool,
    with zero reporter reward (§3.3, §3.3.1 rule 6).** -/
theorem slash_other_bond_says (bond : U128) (bst : BondState) :
    admission_rules.slash_other_bond bond bst ⦃ s =>
      s.reporter.val = 0 ∧ s.pool.val = (match bst with | .Held => bond.val | _ => 0) ⦄ := by
  unfold admission_rules.slash_other_bond
  cases bst <;> simp [WP.spec_ok]

/-- **Half-bond slash of a complicit voucher's parent voucher conserves the bond.** -/
theorem complicit_parent_slash_says (bond : U128) :
    admission_rules.complicit_parent_slash bond ⦃ p =>
      p.1.val + p.2.val = bond.val ∧ p.1.val = bond.val / 2 ∧ p.1.val ≤ p.2.val ⦄ := by
  unfold admission_rules.complicit_parent_slash
  step as ⟨sl, hsl⟩
  have hsl' : sl.val = bond.val / 2 := by simpa using hsl
  have hle : sl.val ≤ bond.val := by rw [hsl']; exact Nat.div_le_self _ _
  step as ⟨rem, hrem⟩
  exact ⟨by omega, hsl', by omega⟩

/-- **`deposit` conserves the deposit amount across challenger, challenged person, and pool.** -/
theorem deposit_says (outcome : DepositOutcome) (amount : U128) :
    admission_rules.deposit outcome amount ⦃ s =>
      s.challenger.val + s.challenged.val + s.pool.val = amount.val ∧
      (outcome ≠ .Frivolous → s.challenger.val = amount.val ∧ s.challenged.val = 0 ∧ s.pool.val = 0) ∧
      (outcome = .Frivolous → s.challenger.val = 0 ∧ s.challenged.val = amount.val / 2 ∧ s.challenged.val ≤ s.pool.val) ⦄ := by
  unfold admission_rules.deposit
  cases outcome with
  | Upheld => simp [WP.spec_ok]
  | Reasonable => simp [WP.spec_ok]
  | Expired => simp [WP.spec_ok]
  | Frivolous =>
    step as ⟨ch, hch⟩
    have hch' : ch.val = amount.val / 2 := by simpa using hch
    have hle : ch.val ≤ amount.val := by rw [hch']; exact Nat.div_le_self _ _
    step as ⟨pl, hpl⟩
    refine ⟨by simp; omega, fun h => absurd rfl h, by simp, hch', by omega⟩

theorem deposit_sums_to_amount {outcome : DepositOutcome} {amount : U128} {s : DepositShares}
    (h : admission_rules.deposit outcome amount = ok s) :
    s.challenger.val + s.challenged.val + s.pool.val = amount.val :=
  (told h (deposit_says outcome amount)).1

/-! ## 3. Monotonic epoch clock -/

/-- **`epoch_of` never moves the stored epoch backward,** and leaves it unchanged if `epoch_ms = 0` or `at_ms < begun_ms`. -/
theorem epoch_of_says (begun_ms epoch_ms at_ms : U64) (stored : U32) :
    admission_rules.epoch_of begun_ms epoch_ms at_ms stored ⦃ e =>
      stored.val ≤ e.val ∧
      (epoch_ms.val = 0 ∨ at_ms.val < begun_ms.val → e = stored) ∧
      (0 < epoch_ms.val ∧ begun_ms.val ≤ at_ms.val →
        e.val = max stored.val (min U32.max ((at_ms.val - begun_ms.val) / epoch_ms.val))) ⦄ := by
  have hm := max_u32_val
  have hu32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  unfold admission_rules.epoch_of
  split <;> rename_i hz
  · have hz' : epoch_ms.val = 0 := by scalar_tac
    simp [WP.spec_ok, hz']
  have hpos : 0 < epoch_ms.val := by scalar_tac
  split <;> rename_i hlt
  · have hlt' : at_ms.val < begun_ms.val := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨Nat.le_refl _, fun _ => by simp, fun h => by omega⟩
  have hge : begun_ms.val ≤ at_ms.val := by scalar_tac
  step as ⟨elapsed, helapsed⟩
  step as ⟨raw, hraw⟩
  rw [helapsed] at hraw
  split <;> rename_i hbig
  · have hbig' : 4294967295 ≤ raw.val := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨by rw [hm]; scalar_tac, fun h => by omega, fun _ => ?_⟩
    have hst : stored.val ≤ U32.max := by scalar_tac
    rw [hm, ← hraw]; omega
  have hsmall : raw.val < 4294967295 := by scalar_tac
  have hsmall_u32 : raw.val ≤ U32.max := by omega
  step as ⟨now, hnow⟩
  have hnow_v : now.val = raw.val := by rw [hnow]; simp; scalar_tac
  split <;> rename_i hgt
  · have hgt' : stored.val < now.val := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨by omega, fun h => by omega, fun _ => by rw [← hraw]; omega⟩
  · have hle' : now.val ≤ stored.val := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨Nat.le_refl _, fun h => by omega, fun _ => by rw [← hraw]; omega⟩

/-! ## 4. Place state transitions -/

/-- Saturating addition on `u32`. -/
def satAdd (a b : Nat) : Nat := min U32.max (a + b)

theorem sat_add_u32_says (a b : U32) :
    admission_rules.sat_add_u32 a b ⦃ r => r.val = satAdd a.val b.val ⦄ := by
  have hm := max_u32_val
  unfold admission_rules.sat_add_u32 satAdd
  have hb : b.val ≤ admission_rules.MAX_U32.val := by rw [hm]; scalar_tac
  step as ⟨rem, hrem⟩
  split <;> rename_i h
  · simp only [WP.spec_ok]; rw [hm]; scalar_tac
  · have hfit : a.val + b.val ≤ U32.max := by scalar_tac
    step as ⟨r, hr⟩
    omega

def fillsSpec : PlaceState → Bool
  | .Live => true
  | .Dormant => true
  | .Lapsed => false
  | .Left => false
  | .Struck => false

/-- Every accepted place transition keeps `filling_delta` exact with respect to `fillsSpec`. -/
theorem transition_filling_consistent (st : PlaceState) (has_case : Bool) (ev : PlaceEvent) :
    admission_rules.transition_place st has_case ev ⦃ r => ∀ tr, r = some tr →
      (fillsSpec st = true ∧ fillsSpec tr.next_state = false ↔ tr.filling_delta = .Leave) ∧
      (fillsSpec st = false ∧ fillsSpec tr.next_state = true ↔ tr.filling_delta = .Enter) ∧
      (fillsSpec st = fillsSpec tr.next_state ↔ tr.filling_delta = .Same) ⦄ := by
  unfold admission_rules.transition_place
  cases ev <;> cases st <;> cases has_case <;> simp [fillsSpec, WP.spec_ok]

/-- `Struck` is absorbing: no event ever transitions out of `Struck`. -/
theorem struck_is_absorbing (has_case : Bool) (ev : PlaceEvent) :
    admission_rules.transition_place .Struck has_case ev = ok none := by
  cases ev <;> cases has_case <;> simp [admission_rules.transition_place]

/-- `Leave` is always refused while a case is open (§6.4). -/
theorem leave_blocked_by_open_case (st : PlaceState) :
    admission_rules.transition_place st true .Leave = ok none := by
  cases st <;> simp [admission_rules.transition_place]

/-- `Leave` is always refused while `Dormant` (§3.3.1 rule 5, §6.4). -/
theorem leave_blocked_while_dormant (has_case : Bool) :
    admission_rules.transition_place .Dormant has_case .Leave = ok none := by
  cases has_case <;> simp [admission_rules.transition_place]

/-- `Leave` on a `Lapsed` place keeps it `Lapsed` so leaving and returning cannot replace the meeting (§3.3.1 rule 4). -/
theorem lapsed_leave_stays_lapsed :
    admission_rules.transition_place .Lapsed false .Leave = ok (some {
      next_state := .Lapsed, filling_delta := .Same,
      bond_action := .Keep, silence_action := .Keep }) := by
  simp [admission_rules.transition_place]

/-- On a `Left` place, `Stays` keeps it `Left` while `Answered` brings it back to `Live` and enters filling (§3.3.1 rule 4). -/
theorem left_stays_and_answered (has_case : Bool) :
    admission_rules.transition_place .Left has_case .Stays = ok (some {
      next_state := .Left, filling_delta := .Same,
      bond_action := .Keep, silence_action := .Clear }) ∧
    admission_rules.transition_place .Left has_case .Answered = ok (some {
      next_state := .Live, filling_delta := .Enter,
      bond_action := .Keep, silence_action := .Clear }) := by
  constructor <;> simp [admission_rules.transition_place]

/-- A `Left` place accepts `Silent` (staying `Left` and starting silence) and `Lapse`
    (becoming `Lapsed` and forfeiting its bond to the pool; §3.3.1 rules 4 & 5). -/
theorem left_silent_and_lapse (has_case : Bool) :
    admission_rules.transition_place .Left has_case .Silent = ok (some {
      next_state := .Left, filling_delta := .Same,
      bond_action := .Keep, silence_action := .StartIfUnset }) ∧
    admission_rules.transition_place .Left has_case .Lapse = ok (some {
      next_state := .Lapsed, filling_delta := .Same,
      bond_action := .ForfeitToPool, silence_action := .Clear }) := by
  constructor <;> simp [admission_rules.transition_place]

/-- `Lapse` only succeeds from `Dormant` or `Left`, transitioning both to `Lapsed`,
    forfeiting the bond to the pool, and clearing silence (§3.3.1 rules 4–5, §4.2, Law 8). -/
theorem lapse_only_from_dormant_or_left (st : PlaceState) (has_case : Bool) {tr : PlaceTransition}
    (h : admission_rules.transition_place st has_case .Lapse = ok (some tr)) :
    ((st = .Dormant ∧ tr.filling_delta = .Leave) ∨
     (st = .Left ∧ tr.filling_delta = .Same)) ∧
    tr.next_state = .Lapsed ∧ tr.bond_action = .ForfeitToPool ∧ tr.silence_action = .Clear := by
  cases st <;> simp [admission_rules.transition_place] at h
  · subst h; exact ⟨.inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  · subst h; exact ⟨.inr ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-- `can_rekey` allows every non-`Struck` state (including `Left`, which returns to `Live`; §3.3.1 rule 4). -/
theorem can_rekey_says (st : PlaceState) :
    admission_rules.can_rekey st ⦃ b => b = true ↔ st ≠ .Struck ⦄ := by
  cases st <;> simp [admission_rules.can_rekey, WP.spec_ok]

/-- `state_after_bond_end` moves `Left` to `Lapsed` and leaves all other states unchanged (§3.3.1 rule 4). -/
theorem state_after_bond_end_says (st : PlaceState) :
    admission_rules.state_after_bond_end st ⦃ next =>
      (st = .Left → next = .Lapsed) ∧ (st ≠ .Left → next = st) ⦄ := by
  cases st <;> simp [admission_rules.state_after_bond_end, WP.spec_ok]

theorem max_u32_says (a b : U32) :
    admission_rules.max_u32 a b ⦃ r => r.val = max a.val b.val ⦄ := by
  unfold admission_rules.max_u32
  split <;> rename_i h
  · have hgt : b.val < a.val := by scalar_tac
    simp only [WP.spec_ok]; omega
  · have hle : a.val ≤ b.val := by scalar_tac
    simp only [WP.spec_ok]; omega

theorem sub_or_zero_u32_says (a b : U32) :
    admission_rules.sub_or_zero_u32 a b ⦃ r => r.val = a.val - b.val ⦄ := by
  unfold admission_rules.sub_or_zero_u32
  split <;> rename_i h
  · have hgt : b.val < a.val := by scalar_tac
    step as ⟨r, hr⟩
    omega
  · have hle : a.val ≤ b.val := by scalar_tac
    simp [WP.spec_ok]; omega

theorem shift_bond_epoch_says (bst : BondState) (bond_epoch away : U32) :
    admission_rules.shift_bond_epoch bst bond_epoch away ⦃ r =>
      r.val = match bst with | .Held => satAdd bond_epoch.val away.val | _ => bond_epoch.val ⦄ := by
  unfold admission_rules.shift_bond_epoch
  cases bst with
  | Held =>
    step with sat_add_u32_says bond_epoch away as ⟨r, hr⟩
    exact hr
  | Back => simp [WP.spec_ok]
  | Slashed => simp [WP.spec_ok]

/-- **`return_place` returns a `Left` place to `Live` iff no case is open, `silent_since` is unset,
    and `left_epoch` is set:** shifts `epoch` (and held `bond_epoch`) forward by `away`, never
    shortens `barred_until` or `penalized_until` (Law 7), and defers counting/vouching until at
    least the next epoch (§3.3.1 rule 4). -/
theorem return_place_says (st : PlaceState) (has_case : Bool)
    (silent_since left_epoch : Option U32)
    (admitted_epoch : U32) (bst : BondState)
    (bond_epoch barred_until penalized_until current_epoch : U32) :
    admission_rules.return_place st has_case silent_since left_epoch
      admitted_epoch bst bond_epoch barred_until penalized_until current_epoch ⦃ r =>
      match r with
      | none => st ≠ .Left ∨ has_case = true ∨ silent_since ≠ none ∨ left_epoch = none
      | some res =>
        st = .Left ∧ has_case = false ∧ silent_since = none ∧
        ∃ left_at, left_epoch = some left_at ∧
          res.next_state = .Live ∧
          res.filling_delta = .Enter ∧
          res.epoch.val = satAdd admitted_epoch.val (current_epoch.val - left_at.val) ∧
          res.bond_epoch.val = (match bst with
            | .Held => satAdd bond_epoch.val (current_epoch.val - left_at.val)
            | _ => bond_epoch.val) ∧
          barred_until.val ≤ res.barred_until.val ∧
          satAdd current_epoch.val 1 ≤ res.barred_until.val ∧
          penalized_until.val ≤ res.penalized_until.val ∧
          satAdd current_epoch.val 1 ≤ res.penalized_until.val ⦄ := by
  have hrc := return_cooldown_val
  unfold admission_rules.return_place
  cases st with
  | Live => simp [WP.spec_ok]
  | Dormant => simp [WP.spec_ok]
  | Lapsed => simp [WP.spec_ok]
  | Struck => simp [WP.spec_ok]
  | Left =>
    cases has_case with
    | true => simp [WP.spec_ok]
    | false =>
      cases silent_since with
      | some _ => simp [WP.spec_ok]
      | none =>
        cases left_epoch with
        | none => simp [WP.spec_ok]
        | some left_at =>
          simp only [Bool.false_eq_true, if_false]
          step with sub_or_zero_u32_says current_epoch left_at as ⟨away, haway⟩
          step with sat_add_u32_says admitted_epoch away as ⟨ne, hne⟩
          step with shift_bond_epoch_says bst bond_epoch away as ⟨nbe, hnbe⟩
          step with sat_add_u32_says current_epoch admission_rules.RETURN_COOLDOWN_EPOCHS as ⟨nx, hnx⟩
          step with max_u32_says barred_until nx as ⟨nb, hnb⟩
          step with max_u32_says penalized_until nx as ⟨np, hnp⟩
          refine ⟨left_at, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hne, haway]
          · rw [hnbe, haway]
          · rw [hnb]; exact Nat.le_max_left _ _
          · rw [hnb, hnx, hrc]; exact Nat.le_max_right _ _
          · rw [hnp]; exact Nat.le_max_left _ _
          · rw [hnp, hnx, hrc]; exact Nat.le_max_right _ _

/-- If a `Left` place's bond ends while away, it becomes `Lapsed` and `return` is refused (§3.3.1 rule 4). -/
theorem return_refused_after_bond_end (has_case : Bool) (silent_since left_epoch : Option U32)
    (admitted_epoch : U32) (bst : BondState)
    (bond_epoch barred_until penalized_until current_epoch : U32) :
    (do
      let st' ← admission_rules.state_after_bond_end .Left
      admission_rules.return_place st' has_case silent_since left_epoch
        admitted_epoch bst bond_epoch barred_until penalized_until current_epoch) = ok none := by
  simp [admission_rules.state_after_bond_end, admission_rules.return_place]

/-- Law 7 (pure rules): `voucher_penalty` never shortens `barred_until` or `out_of_sets_until`,
    and `Complicit` bars permanently (`BARRED_FOREVER`). -/
theorem voucher_penalty_monotone (v : VoucherVerdict) (epoch cur_bar cur_out : U32) :
    admission_rules.voucher_penalty v epoch cur_bar cur_out ⦃ p =>
      cur_bar.val ≤ p.barred_until.val ∧ cur_out.val ≤ p.out_of_sets_until.val ∧
      (v = .Complicit → p.barred_until = admission_rules.BARRED_FOREVER) ⦄ := by
  have hbf := barred_forever_val
  unfold admission_rules.voucher_penalty
  cases v with
  | None => simp [WP.spec_ok]
  | Fair => simp [WP.spec_ok]
  | Careless =>
    step with sat_add_u32_says as ⟨u, _⟩
    step with max_u32_says cur_bar u as ⟨b, hb⟩
    exact ⟨by rw [hb]; exact Nat.le_max_left _ _, Nat.le_refl _, fun h => by cases h⟩
  | Complicit =>
    step with sat_add_u32_says as ⟨u, _⟩
    step with max_u32_says cur_out u as ⟨o, ho⟩
    have hcur : cur_bar.val ≤ U32.max := by scalar_tac
    exact ⟨by rw [hbf]; exact hcur, by rw [ho]; exact Nat.le_max_left _ _⟩

/-- Law 7 (pure rules): `double_earlier_penalty` never shortens `barred_until` or `out_of_sets_until`. -/
theorem double_earlier_penalty_monotone (epoch cur_bar cur_out : U32) :
    admission_rules.double_earlier_penalty epoch cur_bar cur_out ⦃ p =>
      cur_bar.val ≤ p.1.val ∧ cur_out.val ≤ p.2.val ⦄ := by
  unfold admission_rules.double_earlier_penalty
  step with sat_add_u32_says as ⟨u, _⟩
  step with max_u32_says cur_bar u as ⟨b, hb⟩
  step with max_u32_says cur_out u as ⟨o, ho⟩
  exact ⟨by rw [hb]; exact Nat.le_max_left _ _, by rw [ho]; exact Nat.le_max_left _ _⟩

/-- `can_challenge` refuses when a case is open, when `Struck`, or when `Left` with no bond held
    (§3.3.1 rule 3, §6.4). -/
theorem can_challenge_says (st : PlaceState) (bst : BondState) (has_case : Bool) :
    admission_rules.can_challenge st bst has_case ⦃ b =>
      b = true ↔ has_case = false ∧ st ≠ .Struck ∧ (st = .Left → bst = .Held) ⦄ := by
  unfold admission_rules.can_challenge
  cases has_case <;> cases st <;> cases bst <;> simp [WP.spec_ok]

/-- **`bond_releasable` holds iff the bond is `Held`, no case is open, no silence is running
    (`silent_since = none`), and 13 epochs have passed since `bond_epoch` (§3.2, §3.3.1 rule 5).** -/
theorem bond_releasable_says (bst : BondState) (bond_epoch current_epoch : U32)
    (has_case : Bool) (silent_since : Option U32) :
    admission_rules.bond_releasable bst bond_epoch current_epoch has_case silent_since ⦃ b =>
      b = true ↔ bst = .Held ∧ has_case = false ∧ silent_since = none ∧
        bond_epoch.val + 13 ≤ current_epoch.val ⦄ := by
  have ht := tenured_epochs_val
  unfold admission_rules.bond_releasable
  cases bst with
  | Back => simp
  | Slashed => simp
  | Held =>
    cases has_case with
    | true => simp
    | false =>
      cases silent_since with
      | some s => simp
      | none =>
        simp only [Bool.false_eq_true, if_false, true_and]
        split <;> rename_i hlt
        · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
          scalar_tac
        · have hge : bond_epoch.val ≤ current_epoch.val := by scalar_tac
          step as ⟨age, hage⟩
          simp only [decide_eq_true_eq, ge_iff_le, UScalar.le_equiv]
          omega

/-- **`is_tenured` holds iff the place is `Live`, not an orphan, not penalized, and either is an
    opening founder or has a non-`Held` bond (`Back` or `Slashed`) and is at least 13 epochs old
    (§1.2, §1.5, §3.3.1 rule 2).** -/
theorem is_tenured_says (st : PlaceState) (admitted_epoch current_epoch : U32)
    (is_opening_founder : Bool) (bst : BondState) (orphan : Bool) (penalized_until : U32) :
    admission_rules.is_tenured st admitted_epoch current_epoch is_opening_founder bst orphan penalized_until ⦃ b =>
      b = true ↔ st = .Live ∧ orphan = false ∧ penalized_until.val ≤ current_epoch.val ∧
        (is_opening_founder = true ∨ (bst ≠ .Held ∧ admitted_epoch.val + 13 ≤ current_epoch.val)) ⦄ := by
  have ht := tenured_epochs_val
  unfold admission_rules.is_tenured
  cases st with
  | Dormant => simp
  | Lapsed => simp
  | Left => simp
  | Struck => simp
  | Live =>
    cases orphan with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, if_false, true_and]
      split <;> rename_i hpen
      · have hpen' : current_epoch.val < penalized_until.val := by scalar_tac
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        omega
      · have hpenge : penalized_until.val ≤ current_epoch.val := by scalar_tac
        cases is_opening_founder with
        | true => simp [hpenge]
        | false =>
          cases bst with
          | Held => simp
          | Back =>
            simp only [Bool.false_eq_true, if_false, false_or]
            split <;> rename_i hlt
            · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
              scalar_tac
            · have hge : admitted_epoch.val ≤ current_epoch.val := by scalar_tac
              step as ⟨age, hage⟩
              simp [hpenge]
              scalar_tac
          | Slashed =>
            simp only [Bool.false_eq_true, if_false, false_or]
            split <;> rename_i hlt
            · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
              scalar_tac
            · have hge : admitted_epoch.val ≤ current_epoch.val := by scalar_tac
              step as ⟨age, hage⟩
              simp [hpenge]
              scalar_tac

/-! ## 5. Non-locking config bounds (§6.4) -/

/-- **`min_pool_most` computes `6 * inspector + 32 * juror` without overflow iff it fits in `u128` (§6.4).** -/
theorem min_pool_most_says (inspector_pay juror_pay : U128) :
    admission_rules.min_pool_most inspector_pay juror_pay ⦃ r => match r with
      | none => U128.max < 6 * inspector_pay.val + 32 * juror_pay.val
      | some need => 6 * inspector_pay.val + 32 * juror_pay.val ≤ U128.max ∧
          need.val = 6 * inspector_pay.val + 32 * juror_pay.val ⦄ := by
  have hmax : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]
  have hm := max_u128_val
  have h6 := sixth_u128_val
  have h32 := thirtysecond_u128_val
  unfold admission_rules.min_pool_most
  split <;> rename_i hi
  · have hi' : 56713727820156410577229101238628035242 < inspector_pay.val := by
      rw [← h6]; scalar_tac
    simp only [WP.spec_ok]; rw [hmax]; omega
  have hi_le : inspector_pay.val ≤ 56713727820156410577229101238628035242 := by
    rw [← h6]; scalar_tac
  split <;> rename_i hj
  · have hj' : 10633823966279326983230456482242756607 < juror_pay.val := by
      rw [← h32]; scalar_tac
    simp only [WP.spec_ok]; rw [hmax]; omega
  have hj_le : juror_pay.val ≤ 10633823966279326983230456482242756607 := by
    rw [← h32]; scalar_tac
  have hins_fit : 6 * inspector_pay.val ≤ U128.max := by rw [hmax]; omega
  step as ⟨ins, hins⟩
  have hins' : ins.val = 6 * inspector_pay.val := by simpa using hins
  have hjur_fit : 32 * juror_pay.val ≤ U128.max := by rw [hmax]; omega
  step as ⟨jur, hjur⟩
  have hjur' : jur.val = 32 * juror_pay.val := by simpa using hjur
  have hjur_le : jur.val ≤ admission_rules.MAX_U128.val := by rw [hm]; scalar_tac
  step as ⟨rem, hrem⟩
  have hrem' : rem.val = U128.max - jur.val := by rw [hrem, hm]
  split <;> rename_i hov
  · have hov' : rem.val < ins.val := by scalar_tac
    simp only [WP.spec_ok]; omega
  · have hok : ins.val ≤ rem.val := by scalar_tac
    have hsum_fit : ins.val + jur.val ≤ U128.max := by omega
    step as ⟨need, hneed⟩
    exact ⟨by omega, by omega⟩

/-- **`pool_most_valid` holds iff `pool_most >= 6 * inspector + 32 * juror` (§6.4).** -/
theorem pool_most_valid_says (pool_most inspector_pay juror_pay : U128) :
    admission_rules.pool_most_valid pool_most inspector_pay juror_pay ⦃ b =>
      b = true ↔ 6 * inspector_pay.val + 32 * juror_pay.val ≤ pool_most.val ⦄ := by
  unfold admission_rules.pool_most_valid
  step with min_pool_most_says inspector_pay juror_pay as ⟨o, ho⟩
  cases o with
  | none =>
    have hpm : pool_most.val ≤ U128.max := by scalar_tac
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]; omega
  | some need =>
    obtain ⟨hfit, hneed⟩ := ho
    dsimp only
    split <;> rename_i hlt
    · have hlt' : pool_most.val < need.val := by scalar_tac
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]; omega
    · have hge : need.val ≤ pool_most.val := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨fun _ => by omega, fun _ => trivial⟩

/-- **`epoch_ms_valid` holds iff `epoch_ms` is in `[1 day, 56 days]` (§6.4).** -/
theorem epoch_ms_valid_says (epoch_ms : U64) :
    admission_rules.epoch_ms_valid epoch_ms ⦃ b =>
      b = true ↔ 86400000 ≤ epoch_ms.val ∧ epoch_ms.val ≤ 4838400000 ⦄ := by
  have hlo := min_epoch_ms_val
  have hhi := max_epoch_ms_val
  unfold admission_rules.epoch_ms_valid
  split <;> rename_i h1
  · have h1' : epoch_ms.val < 86400000 := by rw [← hlo]; scalar_tac
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]; omega
  · have h1' : 86400000 ≤ epoch_ms.val := by rw [← hlo]; scalar_tac
    split <;> rename_i h2
    · have h2' : 4838400000 < epoch_ms.val := by rw [← hhi]; scalar_tac
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]; omega
    · have h2' : epoch_ms.val ≤ 4838400000 := by rw [← hhi]; scalar_tac
      simp only [WP.spec_ok]
      exact ⟨fun _ => ⟨h1', h2'⟩, fun _ => trivial⟩

/-- **`config_notice_valid` holds iff `config_notice_ms` is in `[4 days, 28 days]` (§6.4).** -/
theorem config_notice_valid_says (notice_ms : U64) :
    admission_rules.config_notice_valid notice_ms ⦃ b =>
      b = true ↔ 345600000 ≤ notice_ms.val ∧ notice_ms.val ≤ 2419200000 ⦄ := by
  have hlo := min_config_notice_ms_val
  have hhi := max_config_notice_ms_val
  unfold admission_rules.config_notice_valid
  split <;> rename_i h1
  · have h1' : notice_ms.val < 345600000 := by rw [← hlo]; scalar_tac
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]; omega
  · have h1' : 345600000 ≤ notice_ms.val := by rw [← hlo]; scalar_tac
    split <;> rename_i h2
    · have h2' : 2419200000 < notice_ms.val := by rw [← hhi]; scalar_tac
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]; omega
    · have h2' : notice_ms.val ≤ 2419200000 := by rw [← hhi]; scalar_tac
      simp only [WP.spec_ok]
      exact ⟨fun _ => ⟨h1', h2'⟩, fun _ => trivial⟩

/-- **`zk_root_age_valid` holds iff `zk.max_root_age_ms` is in `[1 hour, 14 days]` (§6.4).** -/
theorem zk_root_age_valid_says (max_root_age_ms : U64) :
    admission_rules.zk_root_age_valid max_root_age_ms ⦃ b =>
      b = true ↔ 3600000 ≤ max_root_age_ms.val ∧ max_root_age_ms.val ≤ 1209600000 ⦄ := by
  have hlo := min_zk_root_age_ms_val
  have hhi := max_zk_root_age_ms_val
  unfold admission_rules.zk_root_age_valid
  split <;> rename_i h1
  · have h1' : max_root_age_ms.val < 3600000 := by rw [← hlo]; scalar_tac
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]; omega
  · have h1' : 3600000 ≤ max_root_age_ms.val := by rw [← hlo]; scalar_tac
    split <;> rename_i h2
    · have h2' : 1209600000 < max_root_age_ms.val := by rw [← hhi]; scalar_tac
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]; omega
    · have h2' : max_root_age_ms.val ≤ 1209600000 := by rw [← hhi]; scalar_tac
      simp only [WP.spec_ok]
      exact ⟨fun _ => ⟨h1', h2'⟩, fun _ => trivial⟩

end AdmissionRulesProof

#print axioms AdmissionRulesProof.price_says
#print axioms AdmissionRulesProof.price_monotone
#print axioms AdmissionRulesProof.price_refusal_upward_closed
#print axioms AdmissionRulesProof.price_total
#print axioms AdmissionRulesProof.total_cost_says
#print axioms AdmissionRulesProof.admission_bond_says
#print axioms AdmissionRulesProof.slash_says
#print axioms AdmissionRulesProof.slash_sums_to_bond
#print axioms AdmissionRulesProof.slash_held_says
#print axioms AdmissionRulesProof.slash_other_bond_says
#print axioms AdmissionRulesProof.complicit_parent_slash_says
#print axioms AdmissionRulesProof.deposit_says
#print axioms AdmissionRulesProof.deposit_sums_to_amount
#print axioms AdmissionRulesProof.epoch_of_says
#print axioms AdmissionRulesProof.transition_filling_consistent
#print axioms AdmissionRulesProof.struck_is_absorbing
#print axioms AdmissionRulesProof.leave_blocked_by_open_case
#print axioms AdmissionRulesProof.leave_blocked_while_dormant
#print axioms AdmissionRulesProof.lapsed_leave_stays_lapsed
#print axioms AdmissionRulesProof.left_stays_and_answered
#print axioms AdmissionRulesProof.left_silent_and_lapse
#print axioms AdmissionRulesProof.lapse_only_from_dormant_or_left
#print axioms AdmissionRulesProof.can_rekey_says
#print axioms AdmissionRulesProof.state_after_bond_end_says
#print axioms AdmissionRulesProof.return_place_says
#print axioms AdmissionRulesProof.return_refused_after_bond_end
#print axioms AdmissionRulesProof.voucher_penalty_monotone
#print axioms AdmissionRulesProof.double_earlier_penalty_monotone
#print axioms AdmissionRulesProof.can_challenge_says
#print axioms AdmissionRulesProof.bond_releasable_says
#print axioms AdmissionRulesProof.is_tenured_says
#print axioms AdmissionRulesProof.min_pool_most_says
#print axioms AdmissionRulesProof.pool_most_valid_says
#print axioms AdmissionRulesProof.epoch_ms_valid_says
#print axioms AdmissionRulesProof.config_notice_valid_says
#print axioms AdmissionRulesProof.zk_root_age_valid_says
