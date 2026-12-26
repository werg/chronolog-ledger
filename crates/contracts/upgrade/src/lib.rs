//! Pure `#![no_std]` Aeneas-friendly state machine for Spec 12 protocol upgrades and Spec 07 §7.2 static worst-case step-size bounds.
//!
//! No heap allocation, no external dependencies, no floating point, and no clock or network access: every decision rests purely on its explicit inputs.
#![no_std]

/// Maximum size of a checkable step on a watched ledger (512 KiB, Spec 07 §7.2; matches `crates/ledger/src/size.rs::BOUND`).
pub const MAX_CHECKABLE_STEP_BYTES: u64 = 524_288;
/// Default maximum bit-prefix depth of Chronolog's `StateTree`.
pub const DEFAULT_MAX_TREE_DEPTH: u32 = 256;
/// Sibling hash size in bytes per tree level (BLAKE3 / SHA-256).
pub const HASH_BYTES: u64 = 32;
/// Fixed per-row witness framing and private place-key overhead (838 bytes, so `256 * 32 + 838 == 9_030 == size.rs::ROW`).
pub const ROW_FIXED_OVERHEAD_BYTES: u64 = 838;
/// Fixed per-topic witness framing, roots before/after, and topic top-key overhead (1,108 bytes, so `256 * 32 + 1_108 == 9_300 == size.rs::TOPIC`).
pub const TOPIC_FIXED_OVERHEAD_BYTES: u64 = 1_108;
/// Largest mutable row value in a state table (`MAX_VALUE_BYTES + 3`, matching `crates/ledger/src/size.rs`).
pub const MAX_ROW_VALUE_BYTES: u64 = 4_099;
/// Largest `once` mark row size (`Table::Marks` in `crates/ledger/src/size.rs`).
pub const ONCE_MARK_VALUE_BYTES: u64 = 40;
/// Largest thing-program binding value (`program || laws` + CBOR framing, matching `crates/ledger/src/size.rs`).
pub const THING_PROGRAM_VALUE_BYTES: u64 = 66;

/// Governance upgrade policy currently in force on a ledger domain (Spec 12 §3–§4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UpgradePolicy {
    /// Waiting time in milliseconds that every accepted change must wait before taking effect.
    pub notice_ms: u64,
    /// When `true`, the authority has permanently given up the right to change the program or policy.
    pub sealed: bool,
}

/// An accepted protocol upgrade waiting out its notice period (Spec 12 §4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PendingUpgrade {
    /// Content hash (`contentRef`) of the target WebAssembly ledger module.
    pub program: [u8; 32],
    /// Hash of the canonical target `LedgerConfig`.
    pub config_hash: [u8; 32],
    /// The `notice_ms` that will govern subsequent upgrades once this one activates.
    pub next_notice_ms: u64,
    /// Whether activating this upgrade permanently seals the ledger against further upgrades.
    pub seal_after: bool,
    /// Authoritative completion time (in milliseconds) at which this upgrade was accepted.
    pub announced_ms: u64,
    /// Authoritative time (in milliseconds) at or after which this upgrade takes effect.
    pub effective_ms: u64,
}

/// Reasons an upgrade transition is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UpgradeError {
    /// The ledger is permanently sealed; no further upgrades may be proposed or activated.
    Sealed,
    /// An existing pending upgrade has already reached its effective time and must activate first.
    PendingAlreadyEffective,
    /// The supplied timestamp moved earlier than the existing pending upgrade's announcement time.
    ClockRegressed,
    /// The pending upgrade's `effective_ms` is already reached, so withdrawal is too late.
    AlreadyEffective,
    /// The current time has not yet reached the pending upgrade's `effective_ms`.
    TooEarly,
    /// The pending upgrade's `effective_ms` violates the `notice_ms` in force when it was announced.
    NoticeNotHonored,
}

/// Result of a Spec 07 §7.2 neighbor-independent worst-case step-size bound calculation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StepBound {
    /// Worst-case step size in bytes (saturates to `u64::MAX` on arithmetic overflow).
    pub worst_case_bytes: u64,
    /// Maximum allowed checkable step size (`MAX_CHECKABLE_STEP_BYTES`).
    pub max_bytes: u64,
    /// `true` iff no overflow occurred and `worst_case_bytes <= max_bytes`.
    pub checkable: bool,
    /// `true` iff any intermediate calculation overflowed `u64`.
    pub overflowed: bool,
}

/// Propose a new protocol upgrade at authoritative time `now_ms`.
///
/// Enforces:
/// - `!policy.sealed` (seal irreversibility),
/// - if a prior `pending` exists, `now_ms >= pending.announced_ms` (no clock regression) and `now_ms < pending.effective_ms`
///   (if already effective, the switch precedes all acts in that batch and must activate first),
/// - self-covering notice: `effective_ms = now_ms.saturating_add(policy.notice_ms)` even when `next_notice_ms < policy.notice_ms`,
/// - replacing an active pending upgrade restarts the waiting period from `now_ms`.
pub fn propose_upgrade(
    policy: &UpgradePolicy,
    pending: Option<&PendingUpgrade>,
    now_ms: u64,
    program: [u8; 32],
    config_hash: [u8; 32],
    next_notice_ms: u64,
    seal_after: bool,
) -> Result<PendingUpgrade, UpgradeError> {
    if policy.sealed {
        return Err(UpgradeError::Sealed);
    }
    if let Some(prev) = pending {
        if now_ms < prev.announced_ms {
            return Err(UpgradeError::ClockRegressed);
        }
        if now_ms >= prev.effective_ms {
            return Err(UpgradeError::PendingAlreadyEffective);
        }
    }
    let effective_ms = now_ms.saturating_add(policy.notice_ms);
    Ok(PendingUpgrade {
        program,
        config_hash,
        next_notice_ms,
        seal_after,
        announced_ms: now_ms,
        effective_ms,
    })
}

/// Withdraw a pending protocol upgrade at authoritative time `now_ms`.
///
/// Succeeds if and only if `now_ms < pending.effective_ms`.
pub fn withdraw_upgrade(pending: &PendingUpgrade, now_ms: u64) -> Result<(), UpgradeError> {
    if now_ms < pending.effective_ms {
        Ok(())
    } else {
        Err(UpgradeError::AlreadyEffective)
    }
}

/// Activate a pending protocol upgrade at authoritative time `now_ms`, returning the new `UpgradePolicy`.
///
/// Succeeds iff `!policy.sealed`, the pending upgrade honors `policy.notice_ms`, and `now_ms >= pending.effective_ms`.
pub fn activate_upgrade(
    policy: &UpgradePolicy,
    pending: &PendingUpgrade,
    now_ms: u64,
) -> Result<UpgradePolicy, UpgradeError> {
    if policy.sealed {
        return Err(UpgradeError::Sealed);
    }
    let required_effective = pending.announced_ms.saturating_add(policy.notice_ms);
    if pending.effective_ms < required_effective {
        return Err(UpgradeError::NoticeNotHonored);
    }
    if now_ms < pending.effective_ms {
        return Err(UpgradeError::TooEarly);
    }
    Ok(UpgradePolicy {
        notice_ms: pending.next_notice_ms,
        sealed: policy.sealed || pending.seal_after,
    })
}

/// Compute the Spec 07 §7.2 neighbor-independent worst-case size of a step in bytes.
///
/// Uses checked `u64` arithmetic throughout so no combination of inputs can wrap or panic.
/// At `max_tree_depth == 256`, per-row and per-topic proof costs match `crates/ledger/src/size.rs` (`9_030` and `9_300`) exactly.
pub fn static_step_bound(
    reads_count: u64,
    writes_count: u64,
    asks_count: u64,
    payload_bytes: u64,
    max_tree_depth: u32,
) -> StepBound {
    let overflow = StepBound {
        worst_case_bytes: u64::MAX,
        max_bytes: MAX_CHECKABLE_STEP_BYTES,
        checkable: false,
        overflowed: true,
    };

    let depth_bytes = match (max_tree_depth as u64).checked_mul(HASH_BYTES) {
        Some(v) => v,
        None => return overflow,
    };
    let row_path = match depth_bytes.checked_add(ROW_FIXED_OVERHEAD_BYTES) {
        Some(v) => v,
        None => return overflow,
    };
    let topic_path = match depth_bytes.checked_add(TOPIC_FIXED_OVERHEAD_BYTES) {
        Some(v) => v,
        None => return overflow,
    };

    // Every transaction touches its `once` topic, the period-map root row, and its mark row.
    let two_rows = match row_path.checked_mul(2) {
        Some(v) => v,
        None => return overflow,
    };
    let once_overhead = match topic_path
        .checked_add(two_rows)
        .and_then(|v| v.checked_add(ONCE_MARK_VALUE_BYTES))
    {
        Some(v) => v,
        None => return overflow,
    };

    let read_unit = match row_path.checked_add(MAX_ROW_VALUE_BYTES) {
        Some(v) => v,
        None => return overflow,
    };
    let write_unit = match topic_path.checked_add(read_unit) {
        Some(v) => v,
        None => return overflow,
    };
    let two_topics = match topic_path.checked_mul(2) {
        Some(v) => v,
        None => return overflow,
    };
    let ask_unit = match two_topics
        .checked_add(two_rows)
        .and_then(|v| v.checked_add(THING_PROGRAM_VALUE_BYTES))
    {
        Some(v) => v,
        None => return overflow,
    };

    let reads_bytes = match reads_count.checked_mul(read_unit) {
        Some(v) => v,
        None => return overflow,
    };
    let writes_bytes = match writes_count.checked_mul(write_unit) {
        Some(v) => v,
        None => return overflow,
    };
    let asks_bytes = match asks_count.checked_mul(ask_unit) {
        Some(v) => v,
        None => return overflow,
    };

    let total = match payload_bytes
        .checked_add(once_overhead)
        .and_then(|v| v.checked_add(reads_bytes))
        .and_then(|v| v.checked_add(writes_bytes))
        .and_then(|v| v.checked_add(asks_bytes))
    {
        Some(v) => v,
        None => return overflow,
    };

    StepBound {
        worst_case_bytes: total,
        max_bytes: MAX_CHECKABLE_STEP_BYTES,
        checkable: total <= MAX_CHECKABLE_STEP_BYTES,
        overflowed: false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const DAY_MS: u64 = 86_400_000;
    const FOURTEEN_DAYS_MS: u64 = 14 * DAY_MS;

    fn hash(b: u8) -> [u8; 32] {
        [b; 32]
    }

    #[test]
    fn self_covering_notice_reduction_waits_old_notice() {
        let policy = UpgradePolicy {
            notice_ms: FOURTEEN_DAYS_MS,
            sealed: false,
        };
        let now = 1_000_000;
        // Attempt to shorten notice_ms from 14 days to 0 ms.
        let pending = propose_upgrade(&policy, None, now, hash(2), hash(3), 0, false).unwrap();
        assert_eq!(pending.announced_ms, now);
        assert_eq!(pending.effective_ms, now + FOURTEEN_DAYS_MS);
        assert_eq!(pending.next_notice_ms, 0);

        // Cannot activate 1 ms early.
        assert_eq!(
            activate_upgrade(&policy, &pending, pending.effective_ms - 1),
            Err(UpgradeError::TooEarly)
        );

        // Activates exactly at effective_ms and switches policy to 0 ms for future upgrades.
        let next_policy = activate_upgrade(&policy, &pending, pending.effective_ms).unwrap();
        assert_eq!(
            next_policy,
            UpgradePolicy {
                notice_ms: 0,
                sealed: false
            }
        );

        // A subsequent upgrade now takes effect immediately under the new 0 ms policy.
        let second_time = pending.effective_ms + 500;
        let second =
            propose_upgrade(&next_policy, None, second_time, hash(4), hash(5), DAY_MS, false)
                .unwrap();
        assert_eq!(second.effective_ms, second_time);
        assert_eq!(
            activate_upgrade(&next_policy, &second, second_time),
            Ok(UpgradePolicy {
                notice_ms: DAY_MS,
                sealed: false
            })
        );
    }

    #[test]
    fn replacement_restarts_wait_and_blocks_if_already_effective() {
        let policy = UpgradePolicy {
            notice_ms: FOURTEEN_DAYS_MS,
            sealed: false,
        };
        let t0 = 10_000;
        let first = propose_upgrade(&policy, None, t0, hash(1), hash(10), FOURTEEN_DAYS_MS, false)
            .unwrap();

        // Clock regression is refused.
        assert_eq!(
            propose_upgrade(
                &policy,
                Some(&first),
                t0 - 1,
                hash(2),
                hash(20),
                FOURTEEN_DAYS_MS,
                false
            ),
            Err(UpgradeError::ClockRegressed)
        );

        // Replacement at t0 + 5 days restarts the full 14-day wait from t0 + 5 days.
        let t1 = t0 + 5 * DAY_MS;
        let second = propose_upgrade(
            &policy,
            Some(&first),
            t1,
            hash(2),
            hash(20),
            FOURTEEN_DAYS_MS,
            false,
        )
        .unwrap();
        assert_eq!(second.announced_ms, t1);
        assert_eq!(second.effective_ms, t1 + FOURTEEN_DAYS_MS);
        assert!(second.effective_ms > first.effective_ms);

        // Replacement at or after effective_ms is refused (must activate first).
        assert_eq!(
            propose_upgrade(
                &policy,
                Some(&second),
                second.effective_ms,
                hash(3),
                hash(30),
                FOURTEEN_DAYS_MS,
                false
            ),
            Err(UpgradeError::PendingAlreadyEffective)
        );
    }

    #[test]
    fn withdrawal_boundary_is_strictly_before_effective_ms() {
        let policy = UpgradePolicy {
            notice_ms: DAY_MS,
            sealed: false,
        };
        let pending = propose_upgrade(&policy, None, 5_000, hash(7), hash(8), DAY_MS, false)
            .unwrap();

        assert_eq!(withdraw_upgrade(&pending, 5_000), Ok(()));
        assert_eq!(withdraw_upgrade(&pending, pending.effective_ms - 1), Ok(()));
        assert_eq!(
            withdraw_upgrade(&pending, pending.effective_ms),
            Err(UpgradeError::AlreadyEffective)
        );
        assert_eq!(
            withdraw_upgrade(&pending, pending.effective_ms + 1),
            Err(UpgradeError::AlreadyEffective)
        );
    }

    #[test]
    fn seal_is_irreversible_and_waits_full_notice() {
        let policy = UpgradePolicy {
            notice_ms: DAY_MS,
            sealed: false,
        };
        let pending = propose_upgrade(&policy, None, 1_000, hash(9), hash(10), 0, true).unwrap();
        assert_eq!(pending.effective_ms, 1_000 + DAY_MS);

        // Cannot activate before notice expires.
        assert_eq!(
            activate_upgrade(&policy, &pending, pending.effective_ms - 1),
            Err(UpgradeError::TooEarly)
        );

        let sealed_policy = activate_upgrade(&policy, &pending, pending.effective_ms).unwrap();
        assert!(sealed_policy.sealed);

        // No further proposal or activation can ever succeed once sealed.
        assert_eq!(
            propose_upgrade(
                &sealed_policy,
                None,
                pending.effective_ms + 1,
                hash(11),
                hash(12),
                DAY_MS,
                false
            ),
            Err(UpgradeError::Sealed)
        );
        assert_eq!(
            activate_upgrade(&sealed_policy, &pending, pending.effective_ms + 1),
            Err(UpgradeError::Sealed)
        );
    }

    #[test]
    fn tampered_pending_effective_ms_is_rejected_on_activation() {
        let policy = UpgradePolicy {
            notice_ms: FOURTEEN_DAYS_MS,
            sealed: false,
        };
        let forged = PendingUpgrade {
            program: hash(1),
            config_hash: hash(2),
            next_notice_ms: 0,
            seal_after: false,
            announced_ms: 10_000,
            effective_ms: 10_000 + DAY_MS, // illegally truncated
        };
        assert_eq!(
            activate_upgrade(&policy, &forged, forged.effective_ms),
            Err(UpgradeError::NoticeNotHonored)
        );
    }

    #[test]
    fn saturating_effective_ms_handles_u64_max_without_wrap() {
        let policy = UpgradePolicy {
            notice_ms: FOURTEEN_DAYS_MS,
            sealed: false,
        };
        let near_max = u64::MAX - 10;
        let pending =
            propose_upgrade(&policy, None, near_max, hash(1), hash(2), DAY_MS, false).unwrap();
        assert_eq!(pending.effective_ms, u64::MAX);
        assert_eq!(
            activate_upgrade(&policy, &pending, u64::MAX - 1),
            Err(UpgradeError::TooEarly)
        );
        assert!(activate_upgrade(&policy, &pending, u64::MAX).is_ok());
    }

    #[test]
    fn static_step_bound_matches_size_rs_constants_and_ceiling() {
        // Verify depth-256 constants match crates/ledger/src/size.rs exactly.
        assert_eq!(
            (DEFAULT_MAX_TREE_DEPTH as u64) * HASH_BYTES + ROW_FIXED_OVERHEAD_BYTES,
            9_030
        );
        assert_eq!(
            (DEFAULT_MAX_TREE_DEPTH as u64) * HASH_BYTES + TOPIC_FIXED_OVERHEAD_BYTES,
            9_300
        );

        // Plain transfer (1 read, 2 writes, 0 asks, 3.5 KB payload) fits well under 512 KiB.
        let plain = static_step_bound(1, 2, 0, 3_500, DEFAULT_MAX_TREE_DEPTH);
        assert!(!plain.overflowed);
        assert!(plain.checkable);
        assert_eq!(plain.max_bytes, MAX_CHECKABLE_STEP_BYTES);
        assert_eq!(plain.worst_case_bytes, 3_500 + 27_400 + 13_129 + 2 * 22_429);

        // 16 asks exceed 512 KiB (Spec 07 §7.2: checkable entry asks 2-3 things, not 16).
        let heavy_asks = static_step_bound(0, 0, 16, 4_000, DEFAULT_MAX_TREE_DEPTH);
        assert!(!heavy_asks.overflowed);
        assert!(!heavy_asks.checkable);
        assert!(heavy_asks.worst_case_bytes > MAX_CHECKABLE_STEP_BYTES);
    }

    #[test]
    fn static_step_bound_is_monotone_and_overflow_safe() {
        let base = static_step_bound(2, 2, 1, 4_000, 256);
        assert!(static_step_bound(3, 2, 1, 4_000, 256).worst_case_bytes >= base.worst_case_bytes);
        assert!(static_step_bound(2, 3, 1, 4_000, 256).worst_case_bytes >= base.worst_case_bytes);
        assert!(static_step_bound(2, 2, 2, 4_000, 256).worst_case_bytes >= base.worst_case_bytes);
        assert!(static_step_bound(2, 2, 1, 5_000, 256).worst_case_bytes >= base.worst_case_bytes);
        assert!(static_step_bound(2, 2, 1, 4_000, 300).worst_case_bytes >= base.worst_case_bytes);

        let ov_reads = static_step_bound(u64::MAX, 0, 0, 0, 256);
        assert!(ov_reads.overflowed);
        assert!(!ov_reads.checkable);
        assert_eq!(ov_reads.worst_case_bytes, u64::MAX);

        let ov_payload = static_step_bound(0, 0, 0, u64::MAX, 256);
        assert!(ov_payload.overflowed);
        assert!(!ov_payload.checkable);
    }
}
