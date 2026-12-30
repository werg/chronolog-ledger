//! Accounts: what somebody has of each asset, kept with all else of theirs.
use crate::ids::{Amount, Id};
use crate::gives::{Give, Held, Source, To};
use crate::state::{Fault, Rule, State, Stop};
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

/// Every account the transition touches, in the order in which its gives first take from one and give to one.
pub fn touched(state: &State, is_written: impl Fn(&Id) -> bool, from: &[Source], held: &[Held], gives: &[Give]) -> Rule<Vec<Touched>> {
    let mut all: Vec<Touched> = Vec::new();
    let mut touch = |owner: &Id, resource: &Id, taken_out: u128, paid_in: u128| -> Rule<()> {
        let (taken_out, paid_in) = (Amount::from_u128(taken_out), Amount::from_u128(paid_in));
        if let Some(a) = all.iter_mut().find(|a| a.owner == *owner && a.resource_id == *resource) {
            // At most some hundreds of them, each below 2^128
            a.taken_out = a.taken_out.plus(taken_out).unwrap_or(Amount([255; 32]));
            a.paid_in = a.paid_in.plus(paid_in).unwrap_or(Amount([255; 32]));
            return Ok(());
        }
        let balance = if is_written(owner) {
            // Reuse the balance already loaded for `from` instead of issuing a second host read.
            let known = from
                .iter()
                .zip(held)
                .find_map(|(s, h)| matches!(s, Source::Account { owner: o, resource_id: r } if o == owner && r == resource).then_some(Amount::from_u128(h.n)));
            Some(match known {
                Some(amount) => amount,
                None => state.balance(owner, resource)?.amount,
            })
        } else {
            None
        };
        all.push(Touched { owner: *owner, resource_id: *resource, balance, taken_out, paid_in });
        Ok(())
    };
    for g in gives {
        let (Some(source), Some(lot)) = (from.get(g.from as usize), held.get(g.from as usize)) else { continue };
        if source.supply().is_none() {
            touch(&lot.owner, &lot.what, g.amount.low(), 0)?;
        }
        if let To::Account { owner } = &g.to {
            touch(owner, &lot.what, 0, g.amount.low())?;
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
