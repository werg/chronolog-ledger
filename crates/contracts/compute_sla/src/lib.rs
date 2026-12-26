//! Pure `#![no_std]` billing, latency SLA, collateral bond, slashing, and reputation math
//! for verifiable compute markets (Spec 23).
//!
//! All arithmetic is integer-only, overflow-safe, and Aeneas-friendly. Every settlement function preserves exact token
//! conservation: no value is created or destroyed by rounding, penalties, or slashing.
#![no_std]

/// Basis-point denominator (100% = 10,000 bps).
pub const BPS_DENOM: u128 = 10_000;
/// Token billing unit (prices are quoted per 1,000 tokens).
pub const TOKENS_UNIT: u128 = 1_000;
/// Neutral starting reputation for a newly registered provider with zero history (50%).
pub const INITIAL_REPUTATION_BPS: u64 = 5_000;
/// Reputation deduction per confirmed fraud slash (25%).
pub const SLASH_REPUTATION_PENALTY_BPS: u128 = 2_500;
/// Reputation deduction per failed statistical fingerprint audit (20%).
pub const FINGERPRINT_FAIL_REPUTATION_PENALTY_BPS: u128 = 2_000;
/// Additional collateral multiplier ratchet per slash (+50% of escrow).
pub const SLASH_BOND_RATCHET_BPS: u64 = 5_000;
/// Additional collateral multiplier ratchet per failed fingerprint audit (+25% of escrow).
pub const FINGERPRINT_FAIL_BOND_RATCHET_BPS: u64 = 2_500;

/// Overflow-safe floor(`amount * min(bps, 10_000) / 10_000`).
///
/// Decomposes `amount = q * 10_000 + r` so `q * clamped + (r * clamped) / 10_000` never overflows `u128`
/// and is always `<= amount`.
fn mul_div_floor_bps(amount: u128, bps: u64) -> u128 {
    let clamped = if bps > 10_000 { 10_000u128 } else { bps as u128 };
    let q = amount / BPS_DENOM;
    let r = amount % BPS_DENOM;
    q * clamped + (r * clamped) / BPS_DENOM
}

/// Computes `(provider_pay, buyer_refund)` for metered token execution.
///
/// Uses overflow-safe ceiling division `ceil(tokens_used * price_per_1k / 1_000)`.
/// Returns `None` if `tokens_used > max_tokens`, if `tokens_used * price_per_1k` overflows `u128`,
/// or if the billed `cost > escrow`.
///
/// Conservation invariant: whenever `Some((pay, refund))` is returned, `pay + refund == escrow`.
pub fn bill_tokens(tokens_used: u64, max_tokens: u64, price_per_1k: u128, escrow: u128) -> Option<(u128, u128)> {
    if tokens_used > max_tokens {
        return None;
    }
    let raw = (tokens_used as u128).checked_mul(price_per_1k)?;
    let cost = if raw == 0 {
        0
    } else {
        (raw - 1) / TOKENS_UNIT + 1
    };
    if cost > escrow {
        return None;
    }
    Some((cost, escrow - cost))
}

/// Applies a latency SLA penalty when `elapsed_ms > sla_ms`.
///
/// Deducts `floor(provider_pay * min(penalty_bps, 10_000) / 10_000)` from `provider_pay` and adds it to
/// `buyer_refund`. Strictly preserves `pay_out + refund_out == provider_pay + buyer_refund`.
pub fn apply_latency_sla(
    provider_pay: u128,
    buyer_refund: u128,
    elapsed_ms: u64,
    sla_ms: u64,
    penalty_bps: u64,
) -> (u128, u128) {
    if elapsed_ms <= sla_ms || penalty_bps == 0 || provider_pay == 0 {
        return (provider_pay, buyer_refund);
    }
    let raw_penalty = mul_div_floor_bps(provider_pay, penalty_bps);
    let max_add = u128::MAX - buyer_refund;
    let penalty = if raw_penalty < max_add { raw_penalty } else { max_add };
    (provider_pay - penalty, buyer_refund + penalty)
}

/// Computes required collateral bond `ceil(escrow * bond_multiplier_bps / 10_000)`.
///
/// Supports multipliers above 100% (e.g., `20_000` bps = 2x escrow). Returns `None` on `u128` overflow.
pub fn bond_required(escrow: u128, bond_multiplier_bps: u64) -> Option<u128> {
    if escrow == 0 || bond_multiplier_bps == 0 {
        return Some(0);
    }
    let bps = bond_multiplier_bps as u128;
    let q = escrow / BPS_DENOM;
    let r = escrow % BPS_DENOM;
    let hi = q.checked_mul(bps)?;
    let lo_prod = r.checked_mul(bps)?;
    let lo = if lo_prod == 0 {
        0
    } else {
        (lo_prod - 1) / BPS_DENOM + 1
    };
    hi.checked_add(lo)
}

/// Splits a slashed provider's locked bond and the buyer's escrow after a proven fraud verdict.
///
/// Returns `(buyer_refund_and_comp, challenger_reward, provider_remainder)` such that:
/// - `challenger_reward = floor(bond_locked * min(challenger_bps, 10_000) / 10_000)`
/// - `buyer_refund_and_comp = escrow + (bond_locked - challenger_reward)` (full refund + remainder of slashed bond)
/// - `provider_remainder = 0` for all sums `<= u128::MAX` (dishonest provider forfeits full locked bond)
/// - Exact conservation: `a + b + c == bond_locked + escrow`.
pub fn slash_split(bond_locked: u128, escrow: u128, challenger_bps: u64) -> (u128, u128, u128) {
    let challenger_reward = mul_div_floor_bps(bond_locked, challenger_bps);
    let buyer_comp = bond_locked - challenger_reward;
    let room = u128::MAX - escrow;
    if buyer_comp <= room {
        (escrow + buyer_comp, challenger_reward, 0)
    } else {
        (u128::MAX, challenger_reward, buyer_comp - room)
    }
}

/// Locks `need` units of bond against a provider's free collateral (`bond - locked_bond`).
/// Returns the updated `locked_bond` or `None` if free bond is insufficient.
pub fn lock_bond(bond: u128, locked_bond: u128, need: u128) -> Option<u128> {
    if locked_bond > bond {
        return None;
    }
    if need > bond - locked_bond {
        return None;
    }
    Some(locked_bond + need)
}

/// Checks whether a provider can withdraw `amount` from unlocked collateral (`bond - locked_bond`).
/// Returns the updated `bond` or `None` if free bond is insufficient.
pub fn can_withdraw(bond: u128, locked_bond: u128, amount: u128) -> Option<u128> {
    if locked_bond > bond {
        return None;
    }
    if amount > bond - locked_bond {
        return None;
    }
    Some(bond - amount)
}

/// Pure integer provider reputation score in basis points (`0..=10_000`, zero floats).
///
/// - A brand-new provider with zero completed jobs and zero audits starts at `5_000` bps (50%).
/// - Base reliability is `floor((on_time_jobs + fingerprint_passes) * 10_000 / (completed_jobs + fingerprint_passes + fingerprint_fails))`.
/// - Each confirmed slash deducts `2_500` bps and each failed fingerprint audit deducts `2_000` bps, saturating at `0`.
pub fn reputation_bps(
    completed_jobs: u64,
    sla_misses: u64,
    slashes: u64,
    fingerprint_passes: u64,
    fingerprint_fails: u64,
) -> u64 {
    let trials = (completed_jobs as u128) + (fingerprint_passes as u128) + (fingerprint_fails as u128);
    let base = if trials == 0 {
        INITIAL_REPUTATION_BPS as u128
    } else {
        let on_time = completed_jobs.saturating_sub(sla_misses) as u128;
        let good = on_time + (fingerprint_passes as u128);
        (good * BPS_DENOM) / trials
    };
    let slash_pen = (slashes as u128).saturating_mul(SLASH_REPUTATION_PENALTY_BPS);
    let fp_pen = (fingerprint_fails as u128).saturating_mul(FINGERPRINT_FAIL_REPUTATION_PENALTY_BPS);
    let penalty = slash_pen.saturating_add(fp_pen);
    let score = base.saturating_sub(penalty);
    if score > BPS_DENOM {
        10_000
    } else {
        score as u64
    }
}

/// Effective Tier 3 collateral multiplier in basis points after ratcheting for prior misconduct.
///
/// Each slash increases required bond by `+5_000` bps (+0.5x escrow) and each failed fingerprint audit
/// increases required bond by `+2_500` bps (+0.25x escrow), making repeat cheating progressively unprofitable.
pub fn effective_bond_bps(base_bond_bps: u64, slashes: u64, fingerprint_fails: u64) -> u64 {
    let slash_add = slashes.saturating_mul(SLASH_BOND_RATCHET_BPS);
    let fp_add = fingerprint_fails.saturating_mul(FINGERPRINT_FAIL_BOND_RATCHET_BPS);
    base_bond_bps.saturating_add(slash_add).saturating_add(fp_add)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bill_tokens_rounding_and_conservation() {
        assert_eq!(bill_tokens(0, 1_000, 500, 1_000), Some((0, 1_000)));
        assert_eq!(bill_tokens(2_000, 4_000, 300, 1_200), Some((600, 600)));
        assert_eq!(bill_tokens(1, 1_000, 1, 10), Some((1, 9)));
        let (pay, refund) = bill_tokens(1_001, 2_000, 100, 200).unwrap();
        assert_eq!((pay, refund), (101, 99));
        assert_eq!(pay + refund, 200);
        assert_eq!(bill_tokens(1_000, 1_000, 750, 750), Some((750, 0)));
    }

    #[test]
    fn bill_tokens_rejects_excess_and_overflow() {
        assert_eq!(bill_tokens(1_001, 1_000, 10, 100_000), None);
        assert_eq!(bill_tokens(1_000, 1_000, 500, 499), None);
        assert_eq!(bill_tokens(u64::MAX, u64::MAX, u128::MAX, u128::MAX), None);
        let max_price = u128::MAX / 2;
        let (pay, refund) = bill_tokens(2, 2, max_price, u128::MAX).unwrap();
        let expected_cost = (2u128 * max_price - 1) / 1_000 + 1;
        assert_eq!(pay, expected_cost);
        assert_eq!(pay + refund, u128::MAX);
    }

    #[test]
    fn latency_sla_preserves_conservation() {
        assert_eq!(apply_latency_sla(800, 200, 500, 500, 2_500), (800, 200));
        let (pay, refund) = apply_latency_sla(800, 200, 501, 500, 2_500);
        assert_eq!((pay, refund), (600, 400));
        assert_eq!(pay + refund, 1_000);
        assert_eq!(apply_latency_sla(777, 223, 999, 100, 25_000), (0, 1_000));
        let big = u128::MAX - 100;
        let (p2, r2) = apply_latency_sla(big, 100, 10, 5, 5_000);
        assert_eq!(p2 + r2, u128::MAX);
        assert_eq!(r2, 100 + big / 2);
    }

    #[test]
    fn bond_required_handles_multipliers_and_overflow() {
        assert_eq!(bond_required(0, 20_000), Some(0));
        assert_eq!(bond_required(1_000, 0), Some(0));
        assert_eq!(bond_required(1_000, 15_000), Some(1_500));
        assert_eq!(bond_required(1, 1), Some(1));
        assert_eq!(bond_required(10_001, 10_000), Some(10_001));
        assert_eq!(bond_required(333, 5_000), Some(167));
        assert_eq!(bond_required(u128::MAX, 20_000), None);
        assert_eq!(bond_required(u128::MAX, 10_000), Some(u128::MAX));
    }

    #[test]
    fn slash_split_conservation_and_edge_cases() {
        let (buyer, challenger, provider) = slash_split(2_000, 1_000, 5_000);
        assert_eq!((buyer, challenger, provider), (2_000, 1_000, 0));
        assert_eq!(buyer + challenger + provider, 3_000);

        let (b2, c2, p2) = slash_split(101, 500, 3_333);
        assert_eq!(c2, 33);
        assert_eq!(b2, 568);
        assert_eq!(p2, 0);
        assert_eq!(b2 + c2 + p2, 601);

        assert_eq!(slash_split(1_000, 500, 10_000), (500, 1_000, 0));
        assert_eq!(slash_split(1_000, 500, 99_999), (500, 1_000, 0));
        assert_eq!(slash_split(1_000, 500, 0), (1_500, 0, 0));
    }

    #[test]
    fn bond_locking_and_withdrawal_bounds() {
        assert_eq!(lock_bond(1_000, 200, 800), Some(1_000));
        assert_eq!(lock_bond(1_000, 200, 801), None);
        assert_eq!(can_withdraw(1_000, 400, 600), Some(400));
        assert_eq!(can_withdraw(1_000, 400, 601), None);
        assert_eq!(can_withdraw(400, 500, 1), None);
    }

    #[test]
    fn reputation_and_bond_ratchet_monotonicity() {
        // Fresh provider starts at 50%.
        assert_eq!(reputation_bps(0, 0, 0, 0, 0), 5_000);
        // Clean history reaches 100%.
        assert_eq!(reputation_bps(10, 0, 0, 2, 0), 10_000);
        // SLA misses reduce score proportionally.
        assert_eq!(reputation_bps(10, 2, 0, 0, 0), 8_000);
        // Slashes and fingerprint fails apply sticky penalties and saturate at 0.
        assert_eq!(reputation_bps(10, 0, 1, 0, 0), 7_500);
        assert_eq!(reputation_bps(10, 0, 0, 9, 1), 7_500);
        assert_eq!(reputation_bps(10, 0, 4, 0, 0), 0);
        // Overflow safety at u64::MAX.
        assert_eq!(reputation_bps(u64::MAX, 0, 0, u64::MAX, 0), 10_000);
        assert_eq!(reputation_bps(u64::MAX, 0, u64::MAX, 0, u64::MAX), 0);

        // Bond ratchet escalates collateral requirement monotonically.
        assert_eq!(effective_bond_bps(15_000, 0, 0), 15_000);
        assert_eq!(effective_bond_bps(15_000, 1, 0), 20_000);
        assert_eq!(effective_bond_bps(15_000, 1, 2), 25_000);
        assert_eq!(effective_bond_bps(15_000, u64::MAX, u64::MAX), u64::MAX);
    }
}
