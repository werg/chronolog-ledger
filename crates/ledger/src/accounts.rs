//! Accounts: what somebody has free of an asset is a row that nothing is attached to, kept with all others of theirs.
use crate::ids::{object_principal, Amount, Id};
use crate::rows::{Go, Row, To};
use crate::state::{Fault, Rule, State, Stop, Topic};
use crate::topics::{How, Uses};
use crate::types::VersionedObject;
use alloc::vec::Vec;

/// An account the transition touches: what leaves and enters, and the guarded object it belongs to if the transition reads or consumes that.
pub struct Touched<'a> {
    pub owner: Id,
    pub resource_id: Id,
    pub object: Option<&'a VersionedObject>,
    /// What it had before. None if nothing but this payment goes there, so that payments to one account need not wait for each other.
    pub balance: Option<Amount>,
    pub taken_out: Amount,
    pub paid_in: Amount,
}

/// The guarded objects a transition reads or consumes, by the principal of their accounts. The predicate of
/// such an object answers for that principal.
pub struct Guarded<'a>(Vec<(Id, &'a VersionedObject)>);
impl<'a> Guarded<'a> {
    pub fn new(loaded: impl Iterator<Item = &'a VersionedObject>) -> Self {
        Self(loaded.filter(|o| o.ownership.program().is_some()).map(|o| (object_principal(&o.object_id), o)).collect())
    }
    pub fn by(&self, principal: &Id) -> Option<&'a VersionedObject> {
        self.0.iter().find(|(p, _)| p == principal).map(|(_, o)| *o)
    }
}

/// Every account the transition touches, in the order in which its takes first take from one and give to one.
pub fn touched<'a>(state: &State, uses: &Uses, guarded: &Guarded<'a>, rows: &[Row], takes: &[Go]) -> Rule<Vec<Touched<'a>>> {
    let mut all: Vec<Touched<'a>> = Vec::new();
    let mut touch = |owner: &Id, resource: &Id, taken_out: u128, paid_in: u128| -> Rule<()> {
        let (taken_out, paid_in) = (Amount::from_u128(taken_out), Amount::from_u128(paid_in));
        if let Some(a) = all.iter_mut().find(|a| a.owner == *owner && a.resource_id == *resource) {
            // At most 32 of them, each below 2^128
            a.taken_out = a.taken_out.plus(taken_out).unwrap_or(Amount([255; 32]));
            a.paid_in = a.paid_in.plus(paid_in).unwrap_or(Amount([255; 32]));
            return Ok(());
        }
        let balance = if uses.how(&Topic::Account(*owner)) == Some(How::Write) { Some(state.balance(owner, resource)?.amount) } else { None };
        all.push(Touched { owner: *owner, resource_id: *resource, object: guarded.by(owner), balance, taken_out, paid_in });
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

impl Touched<'_> {
    /// What a predicate is shown of the balance: only where money goes out, or where the account is its own object's. If it saw what others have, each payment
    /// to them would rest on all payments before.
    pub fn shown(&self) -> Option<Amount> {
        self.balance.filter(|_| self.object.is_some() || self.taken_out > Amount::ZERO)
    }
    /// What a deal that goes through leaves there, and nothing where it only adds. There is never more of an asset than fits.
    pub fn left(&self) -> Rule<Option<Amount>> {
        let left = |balance: Amount| balance.minus(self.taken_out)?.plus(self.paid_in).filter(Amount::is_u128);
        self.balance.map(|n| left(n).ok_or(Stop::Fault(Fault::State("balances")))).transpose()
    }
}
