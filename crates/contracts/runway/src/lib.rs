//! The pure `#![no_std]` economic core of an autonomous agent treasury (Spec 22).
//!
//! Every rule here is whole-number arithmetic without overflow or panics, structured so that its laws
//! (runway reserve conservation, bounded epoch drawdown, compute-lane isolation, monotonic epochs,
//! and unconditional unencumbered kill-switch payout) can be translated and proved in Lean via Aeneas.
#![no_std]

/// Constitutional spending bounds fixed for an agent treasury.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Constitution {
    /// Minimum free balance that non-compute economic spends can never breach.
    pub min_runway_reserve: u128,
    /// Maximum single economic spend or subtask encumbrance.
    pub max_per_tx: u128,
    /// Maximum cumulative economic spend (direct spends + posted subtasks) within one epoch.
    pub max_epoch_drawdown: u128,
    /// Maximum cumulative compute refill spend within one epoch.
    pub max_compute_per_epoch: u128,
    /// Length of an epoch in milliseconds. `0` means a single eternal epoch (`epoch == 0`).
    pub epoch_ms: u64,
}

/// Cumulative spend counters for the latest observed epoch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Usage {
    /// Monotonically non-decreasing epoch index.
    pub epoch: u64,
    /// Economic spend (including newly encumbered subtask budgets) in `epoch`.
    pub economic_spent: u128,
    /// Compute refills paid to allowlisted providers in `epoch`.
    pub compute_spent: u128,
}

/// Advances usage into the epoch containing `at_ms`.
///
/// A timestamp earlier than the latest recorded epoch counts against that latest epoch so a slow clock
/// never resets allowances or creates a retroactive budget window.
pub fn advance_epoch(epoch_ms: u64, u: &Usage, at_ms: u64) -> Usage {
    let now = if epoch_ms == 0 { 0 } else { at_ms / epoch_ms };
    if now > u.epoch {
        Usage { epoch: now, economic_spent: 0, compute_spent: 0 }
    } else {
        Usage { epoch: u.epoch, economic_spent: u.economic_spent, compute_spent: u.compute_spent }
    }
}

/// Checks whether a non-compute economic spend (or subtask encumbrance) of `amount` is allowed.
///
/// Enforces:
/// 1. `amount > 0` and `amount <= c.max_per_tx`.
/// 2. `balance >= encumbered`, and the remaining unencumbered balance `(balance - encumbered) - amount`
///    stays at least `c.min_runway_reserve` (Runway Reserve Conservation).
/// 3. Epoch rollover is monotonic, and `new_economic_spent <= c.max_epoch_drawdown`.
pub fn check_economic_spend(
    c: &Constitution,
    u: &Usage,
    balance: u128,
    encumbered: u128,
    at_ms: u64,
    amount: u128,
) -> Option<Usage> {
    if amount == 0 || amount > c.max_per_tx {
        return None;
    }
    if balance < encumbered {
        return None;
    }
    let free = balance - encumbered;
    if amount > free || free - amount < c.min_runway_reserve {
        return None;
    }
    let cur = advance_epoch(c.epoch_ms, u, at_ms);
    if amount > c.max_epoch_drawdown || cur.economic_spent > c.max_epoch_drawdown - amount {
        return None;
    }
    Some(Usage {
        epoch: cur.epoch,
        economic_spent: cur.economic_spent + amount,
        compute_spent: cur.compute_spent,
    })
}

/// Checks whether a compute-lane spend of `amount` to an allowlisted compute provider is allowed.
///
/// Compute spends may draw into `min_runway_reserve` (that is what the reserve exists for),
/// may never draw into `encumbered` subtask funds, and are bounded by `c.max_compute_per_epoch`
/// per monotonically advancing epoch.
pub fn check_compute_spend(
    c: &Constitution,
    u: &Usage,
    balance: u128,
    encumbered: u128,
    at_ms: u64,
    amount: u128,
) -> Option<Usage> {
    if amount == 0 || balance < encumbered {
        return None;
    }
    let free = balance - encumbered;
    if amount > free {
        return None;
    }
    let cur = advance_epoch(c.epoch_ms, u, at_ms);
    if amount > c.max_compute_per_epoch || cur.compute_spent > c.max_compute_per_epoch - amount {
        return None;
    }
    Some(Usage {
        epoch: cur.epoch,
        economic_spent: cur.economic_spent,
        compute_spent: cur.compute_spent + amount,
    })
}

/// Unconditional payout available to the owner on kill-switch: all unencumbered treasury funds,
/// saturating at zero so in-flight encumbered subtask obligations remain intact.
pub fn kill_switch_payout(balance: u128, encumbered: u128) -> u128 {
    if balance > encumbered {
        balance - encumbered
    } else {
        0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_constitution() -> Constitution {
        Constitution {
            min_runway_reserve: 200,
            max_per_tx: 150,
            max_epoch_drawdown: 300,
            max_compute_per_epoch: 250,
            epoch_ms: 1_000,
        }
    }

    fn zero_usage(epoch: u64) -> Usage {
        Usage { epoch, economic_spent: 0, compute_spent: 0 }
    }

    #[test]
    fn economic_spend_enforces_positive_and_per_tx_bound() {
        let c = sample_constitution();
        let u = zero_usage(1);
        assert_eq!(check_economic_spend(&c, &u, 1_000, 0, 1_500, 0), None);
        assert_eq!(check_economic_spend(&c, &u, 1_000, 0, 1_500, 151), None);
        assert_eq!(
            check_economic_spend(&c, &u, 1_000, 0, 1_500, 150),
            Some(Usage { epoch: 1, economic_spent: 150, compute_spent: 0 })
        );
    }

    #[test]
    fn economic_spend_conserves_runway_reserve_with_and_without_encumbrance() {
        let c = sample_constitution();
        let u = zero_usage(1);
        // Balance 300, reserve 200 -> max spendable is 100
        assert_eq!(check_economic_spend(&c, &u, 300, 0, 1_000, 101), None);
        assert_eq!(
            check_economic_spend(&c, &u, 300, 0, 1_000, 100),
            Some(Usage { epoch: 1, economic_spent: 100, compute_spent: 0 })
        );
        // Balance 500, encumbered 250 -> free 250, reserve 200 -> max spendable is 50
        assert_eq!(check_economic_spend(&c, &u, 500, 250, 1_000, 51), None);
        assert_eq!(
            check_economic_spend(&c, &u, 500, 250, 1_000, 50),
            Some(Usage { epoch: 1, economic_spent: 50, compute_spent: 0 })
        );
        // Encumbered exceeding balance fails closed
        assert_eq!(check_economic_spend(&c, &u, 100, 150, 1_000, 1), None);
    }

    #[test]
    fn economic_spend_bounds_epoch_drawdown_and_rolls_over_monotonically() {
        let c = sample_constitution();
        let u0 = zero_usage(1);
        let u1 = check_economic_spend(&c, &u0, 1_000, 0, 1_200, 150).unwrap();
        let u2 = check_economic_spend(&c, &u1, 850, 0, 1_999, 150).unwrap();
        assert_eq!(u2, Usage { epoch: 1, economic_spent: 300, compute_spent: 0 });
        // Drawdown exhausted in epoch 1
        assert_eq!(check_economic_spend(&c, &u2, 700, 0, 1_999, 1), None);
        // Slow clock in an earlier epoch does NOT reset allowance
        assert_eq!(check_economic_spend(&c, &u2, 700, 0, 500, 1), None);
        // Advancing to epoch 2 resets both counters
        let u3 = check_economic_spend(&c, &u2, 700, 0, 2_000, 100).unwrap();
        assert_eq!(u3, Usage { epoch: 2, economic_spent: 100, compute_spent: 0 });
    }

    #[test]
    fn zero_epoch_ms_keeps_single_epoch() {
        let mut c = sample_constitution();
        c.epoch_ms = 0;
        let u0 = zero_usage(0);
        let u1 = check_economic_spend(&c, &u0, 1_000, 0, 999_999, 150).unwrap();
        let u2 = check_economic_spend(&c, &u1, 850, 0, u64::MAX, 150).unwrap();
        assert_eq!(u2.epoch, 0);
        assert_eq!(check_economic_spend(&c, &u2, 700, 0, u64::MAX, 1), None);
    }

    #[test]
    fn compute_spend_may_use_runway_reserve_but_never_encumbered_or_over_cap() {
        let c = sample_constitution();
        let u0 = Usage { epoch: 1, economic_spent: 300, compute_spent: 0 };
        // Balance 200 (entirely in reserve), encumbered 0 -> economic spend blocked, compute allowed
        assert_eq!(check_economic_spend(&c, &zero_usage(1), 200, 0, 1_500, 1), None);
        let u1 = check_compute_spend(&c, &u0, 200, 0, 1_500, 120).unwrap();
        assert_eq!(u1, Usage { epoch: 1, economic_spent: 300, compute_spent: 120 });
        // Cannot touch encumbered balance: balance 200, encumbered 150 -> free 50
        assert_eq!(check_compute_spend(&c, &u1, 200, 150, 1_500, 51), None);
        let u2 = check_compute_spend(&c, &u1, 200, 150, 1_500, 50).unwrap();
        assert_eq!(u2.compute_spent, 170);
        // Exceeding max_compute_per_epoch (250) refused
        assert_eq!(check_compute_spend(&c, &u2, 500, 0, 1_500, 81), None);
        // Zero compute spend refused
        assert_eq!(check_compute_spend(&c, &u2, 500, 0, 1_500, 0), None);
        // New epoch resets both economic and compute usage
        let u3 = check_compute_spend(&c, &u2, 500, 0, 2_000, 250).unwrap();
        assert_eq!(u3, Usage { epoch: 2, economic_spent: 0, compute_spent: 250 });
    }

    #[test]
    fn kill_switch_payout_is_saturating_unencumbered_balance() {
        assert_eq!(kill_switch_payout(1_000, 300), 700);
        assert_eq!(kill_switch_payout(300, 300), 0);
        assert_eq!(kill_switch_payout(100, 300), 0);
        assert_eq!(kill_switch_payout(u128::MAX, 0), u128::MAX);
    }

    #[test]
    fn handles_u128_max_boundaries_without_overflow() {
        let c = Constitution {
            min_runway_reserve: u128::MAX - 10,
            max_per_tx: u128::MAX,
            max_epoch_drawdown: u128::MAX,
            max_compute_per_epoch: u128::MAX,
            epoch_ms: 1_000,
        };
        let u = Usage { epoch: 1, economic_spent: u128::MAX - 5, compute_spent: u128::MAX - 5 };
        assert_eq!(check_economic_spend(&c, &u, u128::MAX, 0, 1_000, 6), None);
        assert_eq!(
            check_economic_spend(&c, &u, u128::MAX, 0, 1_000, 5),
            Some(Usage { epoch: 1, economic_spent: u128::MAX, compute_spent: u128::MAX - 5 })
        );
        assert_eq!(check_compute_spend(&c, &u, u128::MAX, 0, 1_000, 6), None);
        assert_eq!(
            check_compute_spend(&c, &u, u128::MAX, 0, 1_000, 5),
            Some(Usage { epoch: 1, economic_spent: u128::MAX - 5, compute_spent: u128::MAX })
        );
    }
}
