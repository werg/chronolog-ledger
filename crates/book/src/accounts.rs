//! Accounts: what somebody has free of an asset is a row that nothing is attached to, kept with all others of theirs.
use crate::ids::{Amount, Id};
use crate::rows::{Go, Row, To};
use crate::state::{Fault, Rule, State, Stop, Topic};
use crate::topics::{How, Uses};
use alloc::vec::Vec;

/// An account the transition touches: what leaves and enters.
pub struct Touched {
    pub owner: Id,
    pub resource_id: Id,
    /// What it had before. None if nothing but this payment goes there, so that payments to one account need not wait for each other.
    pub balance: Option<Amount>,
    pub taken_out: Amount,
    pub paid_in: Amount,
}

/// Every account the transition touches, in the order in which its takes first take from one and give to one.
pub fn touched(state: &State, uses: &Uses, rows: &[Row], takes: &[Go]) -> Rule<Vec<Touched>> {
    let mut all: Vec<Touched> = Vec::new();
    let mut touch = |owner: &Id, resource: &Id, taken_out: u128, paid_in: u128| -> Rule<()> {
        let (taken_out, paid_in) = (Amount::from_u128(taken_out), Amount::from_u128(paid_in));
        if let Some(a) = all.iter_mut().find(|a| a.owner == *owner && a.resource_id == *resource) {
            // At most some hundreds of them, each below 2^128
            a.taken_out = a.taken_out.plus(taken_out).unwrap_or(Amount([255; 32]));
            a.paid_in = a.paid_in.plus(paid_in).unwrap_or(Amount([255; 32]));
            return Ok(());
        }
        let balance = if uses.how(&Topic::Account(*owner)) == Some(How::Write) { Some(state.balance(owner, resource)?.amount) } else { None };
        all.push(Touched { owner: *owner, resource_id: *resource, balance, taken_out, paid_in });
        Ok(())
    };
    for (t, r) in takes.iter().filter_map(|t| Some((t, rows.get(t.row)?))) {
        if r.laid.is_none() && t.mints.is_none() {
            touch(&r.owner, &r.what, t.n, 0)?;
        }
        if let (To::One(to), None) = (&t.to, &t.laid) {
            touch(to, &r.what, 0, t.n)?;
        }
    }
    Ok(all)
}

impl Touched {
    /// What a deal that goes through leaves there, and nothing where it only adds. There is never more of an asset than fits.
    pub fn left(&self) -> Rule<Option<Amount>> {
        let left = |balance: Amount| {
            if !balance.is_u128() || !self.taken_out.is_u128() || !self.paid_in.is_u128() {
                return None;
            }
            book_strike::settle_balance(balance.low(), self.taken_out.low(), self.paid_in.low()).map(Amount::from_u128)
        };
        self.balance.map(|n| left(n).ok_or(Stop::Fault(Fault::State("balances")))).transpose()
    }
}
