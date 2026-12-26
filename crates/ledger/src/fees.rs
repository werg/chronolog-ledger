//! In-kernel per-period work allowance and fee schedule (`Config.fees`).
//!
//! Each account tracks its work consumed in the current period bucket (`at_ms / period_ms`) in a single
//! bounded 16-byte row (`Table::Work`, key `&[]`, little-endian `[bucket: u64, used: u64]`), so the state
//! tree never accumulates historical period keys (Spec 07 §7.2). Only work exceeding `free_work_per_period`
//! in the current bucket is billed at `base_fuel_price` per unit, either credited to `collector` or burned
//! from total supply when `collector` is `None`.
use crate::accounts::Touched;
use crate::ids::{Amount, Id};
use crate::record;
use crate::state::{require, Fault, OrRefuse, Rule, State, Stop, Topic};
use crate::topics::{How, Uses};
use crate::types::SupplyRecord;
use alloc::vec::Vec;

record! {
    /// Canonical fee schedule configured on a ledger (`Config.fees`).
    ///
    /// Canonical CBOR keys sorted length-first then lexicographically:
    /// `"asset"` (5), `"periodMs"` (8), `"collector"` (9), `"baseFuelPrice"` (13), `"freeWorkPerPeriod"` (17).
    FeeSchedule {
        /// Canonical asset id in which excess work fees are denominated.
        asset: Id = "asset",
        /// Period length in milliseconds (must be > 0).
        period_ms: u64 = "periodMs",
        /// Fee recipient (`None` = burn from total supply; `Some(actor)` = credit to `actor`'s balance).
        collector: Option<Id> = "collector",
        /// Price per unit of chargeable work above the free period allowance (must fit in `u128`).
        base_fuel_price: Amount = "baseFuelPrice",
        /// Work units granted free per account in each `period_ms` bucket.
        free_work_per_period: u64 = "freeWorkPerPeriod",
    }
}

impl FeeSchedule {
    pub fn is_valid(&self) -> bool {
        self.period_ms > 0 && self.base_fuel_price.is_u128()
    }
    /// Period bucket index for `at_ms`. Caller must ensure `self.period_ms > 0`.
    pub fn bucket(&self, at_ms: u64) -> u64 {
        at_ms / self.period_ms
    }
    /// Returns `(work_after_tx, chargeable_work)` for adding `fuel` on top of `work_before_tx`.
    pub fn chargeable_work(&self, work_before_tx: u64, fuel: u64) -> Rule<(u64, u64)> {
        let work_after_tx = work_before_tx.checked_add(fuel).or_refuse("fee:overflow")?;
        let chargeable = work_after_tx
            .saturating_sub(self.free_work_per_period)
            - work_before_tx.saturating_sub(self.free_work_per_period);
        Ok((work_after_tx, chargeable))
    }
    /// Total fee in `self.asset` for `chargeable_work` units, checked against `u128` overflow.
    pub fn fee_amount(&self, chargeable_work: u64) -> Rule<u128> {
        u128::from(chargeable_work)
            .checked_mul(self.base_fuel_price.low())
            .or_refuse("fee:overflow")
    }
}

/// Per-account period work counter stored at `(Topic::Account(who), Table::Work, &[])`:
/// 16 bytes little-endian (`bucket: u64` followed by `used: u64`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WorkUsage {
    pub bucket: u64,
    pub used: u64,
}

impl WorkUsage {
    pub fn read(row: Option<&[u8]>) -> Rule<Option<Self>> {
        let Some(row) = row else { return Ok(None) };
        let bytes: [u8; 16] = row.try_into().map_err(|_| Stop::Fault(Fault::State("work")))?;
        let bucket = u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ]);
        let used = u64::from_le_bytes([
            bytes[8], bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15],
        ]);
        Ok(Some(Self { bucket, used }))
    }
    pub fn row(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(16);
        out.extend_from_slice(&self.bucket.to_le_bytes());
        out.extend_from_slice(&self.used.to_le_bytes());
        out
    }
    pub fn used_in(&self, bucket: u64) -> u64 {
        if self.bucket == bucket { self.used } else { 0 }
    }
}

/// Settled fee writes for one accepted transition when `Config.fees` is enabled.
pub struct FeeSettlement {
    pub payer: Id,
    pub asset: Id,
    pub bucket: u64,
    pub work_after: u64,
    pub fee: u128,
    pub payer_balance_after: Option<Amount>,
    pub collector: Option<Id>,
    /// `Some(bal)` when collector was opened for write; `None` when collector is `How::Add` (emit `Add::Money`).
    pub collector_balance_after: Option<Amount>,
    /// Updated supply record when `collector` is `None`, `fee > 0`, and a supply record exists for `asset`.
    pub supply_after: Option<SupplyRecord>,
}

/// Settles period work accounting and excess-work fee deduction/collection/burn on post-deal balances.
#[allow(clippy::too_many_arguments)]
pub fn settle(
    state: &State,
    uses: &Uses,
    fees: Option<&FeeSchedule>,
    payer: &Id,
    at_ms: u64,
    fuel: u64,
    accounts: &[Touched],
    balances: &[Option<Amount>],
    supplies: &[(Id, SupplyRecord)],
) -> Rule<Option<FeeSettlement>> {
    let Some(f) = fees else { return Ok(None) };
    require(f.is_valid(), "fee:overflow")?;
    let bucket = f.bucket(at_ms);
    let work_before = state.work_usage(payer)?.map_or(0, |w| w.used_in(bucket));
    let (work_after, chargeable) = f.chargeable_work(work_before, fuel)?;
    let fee = f.fee_amount(chargeable)?;

    if fee == 0 {
        return Ok(Some(FeeSettlement {
            payer: *payer,
            asset: f.asset,
            bucket,
            work_after,
            fee: 0,
            payer_balance_after: None,
            collector: f.collector,
            collector_balance_after: None,
            supply_after: None,
        }));
    }

    let post_deal_balance = |who: &Id| -> Rule<Amount> {
        if let Some((_, bal)) = accounts
            .iter()
            .zip(balances)
            .find(|(a, _)| a.owner == *who && a.resource_id == f.asset)
        {
            match bal {
                Some(amt) => Ok(*amt),
                None => Err(Stop::Fault(Fault::State("balances"))),
            }
        } else {
            Ok(state.balance(who, &f.asset)?.amount)
        }
    };

    let fee_amt = Amount::from_u128(fee);
    let payer_before_fee = post_deal_balance(payer)?;
    let payer_after_deduct = payer_before_fee.minus(fee_amt).or_refuse("fee:insufficient_balance")?;

    let (payer_balance_after, collector_balance_after, supply_after) = match f.collector {
        Some(collector) if collector == *payer => {
            // Self-collection still required payer_before_fee >= fee_amt above; net balance is unchanged.
            (Some(payer_before_fee), None, None)
        }
        Some(collector) => {
            let col_bal = if uses.how(&Topic::Account(collector)) == Some(How::Write) {
                let before = post_deal_balance(&collector)?;
                let after = before.plus(fee_amt).filter(Amount::is_u128).or_refuse("fee:overflow")?;
                Some(after)
            } else {
                None
            };
            (Some(payer_after_deduct), col_bal, None)
        }
        None => {
            let current_supply = match supplies.iter().find(|(id, _)| *id == f.asset) {
                Some((_, sr)) => Some(sr.clone()),
                None => state.supply(&f.asset)?,
            };
            let next_supply = match current_supply {
                Some(mut sr) => {
                    sr.circulating = sr.circulating.minus(fee_amt).or_refuse("fee:insufficient_balance")?;
                    sr.total_burned = sr.total_burned.plus(fee_amt).filter(Amount::is_u128).or_refuse("fee:overflow")?;
                    Some(sr)
                }
                None => None,
            };
            (Some(payer_after_deduct), None, next_supply)
        }
    };

    Ok(Some(FeeSettlement {
        payer: *payer,
        asset: f.asset,
        bucket,
        work_after,
        fee,
        payer_balance_after,
        collector: f.collector,
        collector_balance_after,
        supply_after,
    }))
}
