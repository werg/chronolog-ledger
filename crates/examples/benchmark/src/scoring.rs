//! Pure fixed-point scoring, anti-overfitting query-budget accounting and milestone payout
//! conservation (Spec 25).
//!
//! Written in a `#![no_std]`-compatible, Aeneas-friendly pure Rust subset with zero floats and
//! zero external dependencies.

/// Maximum fixed-point score in parts per million (100.0000% = 1_000_000 ppm).
pub const MAX_SCORE_PPM: u64 = 1_000_000;

/// Monotonically consumes one evaluation query from a principal's per-benchmark cap.
/// Returns `None` when `used >= max_queries`.
pub fn consume_query_budget(used: u32, max_queries: u32) -> Option<u32> {
    if used >= max_queries {
        return None;
    }
    Some(used + 1)
}

/// Checks whether a ZK-verified evaluation score qualifies for bounty payout:
/// - `score_ppm <= MAX_SCORE_PPM` and `threshold_ppm <= MAX_SCORE_PPM`
/// - `fuel_used <= max_fuel`
/// - `score_ppm >= threshold_ppm`
/// - When a prior winner exists (`best_score_ppm > 0`), the score must strictly improve on
///   `best_score_ppm` and clear `best_score_ppm + min_improvement_ppm`.
pub fn qualifies_for_bounty(
    score_ppm: u64,
    threshold_ppm: u64,
    best_score_ppm: u64,
    min_improvement_ppm: u64,
    fuel_used: u64,
    max_fuel: u64,
) -> bool {
    if score_ppm > MAX_SCORE_PPM || threshold_ppm > MAX_SCORE_PPM || fuel_used > max_fuel {
        return false;
    }
    if score_ppm < threshold_ppm {
        return false;
    }
    if best_score_ppm > 0 {
        let floor = best_score_ppm.saturating_add(min_improvement_ppm);
        if score_ppm <= best_score_ppm || score_ppm < floor {
            return false;
        }
    }
    true
}

/// Computes the deterministic integer milestone payout (zero floats, overflow-free for all `u128`):
/// - Returns `0` if inputs are out of range or `score_ppm < threshold_ppm`.
/// - Returns full `remaining_bounty` when `score_ppm >= target_ppm`.
/// - Otherwise returns exact integer `floor(remaining_bounty * score_ppm / target_ppm)`,
///   which is strictly `<= remaining_bounty`.
pub fn milestone_payout(
    remaining_bounty: u128,
    score_ppm: u64,
    threshold_ppm: u64,
    target_ppm: u64,
) -> u128 {
    if remaining_bounty == 0
        || score_ppm > MAX_SCORE_PPM
        || threshold_ppm > target_ppm
        || target_ppm > MAX_SCORE_PPM
        || score_ppm < threshold_ppm
    {
        return 0;
    }
    if score_ppm >= target_ppm {
        return remaining_bounty;
    }
    let denom = target_ppm as u128;
    let numer = score_ppm as u128;
    let q = remaining_bounty / denom;
    let r = remaining_bounty % denom;
    q * numer + (r * numer) / denom
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn query_budget_is_monotonic_and_capped() {
        assert_eq!(consume_query_budget(0, 0), None);
        assert_eq!(consume_query_budget(0, 3), Some(1));
        assert_eq!(consume_query_budget(1, 3), Some(2));
        assert_eq!(consume_query_budget(2, 3), Some(3));
        assert_eq!(consume_query_budget(3, 3), None);
        assert_eq!(consume_query_budget(u32::MAX, u32::MAX), None);
    }

    #[test]
    fn bounty_qualification_gates_threshold_improvement_and_fuel() {
        // First winner: threshold & fuel must hold
        assert!(qualifies_for_bounty(700_000, 700_000, 0, 50_000, 100, 1_000));
        assert!(!qualifies_for_bounty(699_999, 700_000, 0, 50_000, 100, 1_000));
        assert!(!qualifies_for_bounty(700_000, 700_000, 0, 50_000, 1_001, 1_000));
        assert!(!qualifies_for_bounty(MAX_SCORE_PPM + 1, 700_000, 0, 50_000, 100, 1_000));

        // Subsequent winner: must strictly beat prior best by min_improvement_ppm
        assert!(!qualifies_for_bounty(749_999, 700_000, 700_000, 50_000, 100, 1_000));
        assert!(qualifies_for_bounty(750_000, 700_000, 700_000, 50_000, 100, 1_000));

        // Even with min_improvement_ppm = 0, equal score does NOT qualify
        assert!(!qualifies_for_bounty(700_000, 700_000, 700_000, 0, 100, 1_000));
        assert!(qualifies_for_bounty(700_001, 700_000, 700_000, 0, 100, 1_000));
    }

    #[test]
    fn milestone_payout_conserves_bounty_and_is_overflow_safe() {
        // Below threshold -> 0
        assert_eq!(milestone_payout(1_000, 699_999, 700_000, 900_000), 0);
        // Partial milestone -> floor(1_000 * 750_000 / 1_000_000) = 750
        assert_eq!(milestone_payout(1_000, 750_000, 700_000, 1_000_000), 750);
        // At or above target -> full remaining bounty
        assert_eq!(milestone_payout(1_000, 900_000, 700_000, 900_000), 1_000);
        assert_eq!(milestone_payout(1_000, 980_000, 700_000, 900_000), 1_000);
        // Invalid score > MAX_SCORE_PPM -> 0
        assert_eq!(milestone_payout(1_000, MAX_SCORE_PPM + 1, 700_000, 900_000), 0);
        // Monotonicity and conservation across scores
        let mut prev = 0u128;
        for score in (700_000..=1_000_000).step_by(25_000) {
            let p = milestone_payout(10_000, score, 700_000, 950_000);
            assert!(p >= prev);
            assert!(p <= 10_000);
            prev = p;
        }
        // Overflow safety at u128::MAX
        let huge = milestone_payout(u128::MAX, 999_999, 500_000, 1_000_000);
        assert!(huge < u128::MAX);
        assert!(huge > u128::MAX - (u128::MAX / 500_000));
    }
}
