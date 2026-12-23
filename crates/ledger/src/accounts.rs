//! Accounts: value a principal, or a guarded object, has outside objects.
use crate::ids::{object_principal, Amount, Id};
use crate::rows::Row;
use crate::state::{require, OrRefuse, Rule, State, Topic};
use crate::topics::{How, Uses};
use crate::types::{Held, IntentBody, VersionedObject};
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

/// Payments carry amounts to a principal and nothing else; withdrawals are sorted, one for each account.
pub fn check_shapes(b: &IntentBody) -> Rule<()> {
    let name = |i: usize| (&b.withdrawals[i].principal, &b.withdrawals[i].resource_id);
    let withdrawals = b.withdrawals.iter().enumerate().all(|(i, w)| w.amount > Amount::ZERO && (i == 0 || name(i - 1) < name(i)));
    let payments = b.outputs.iter().filter(|o| o.is_payment()).all(|o| {
        o.ownership.principal().is_some()
            && o.capability.is_none()
            && o.datum[..] == [0xf6]
            && !o.resources.is_empty()
            && !o.resources.iter().any(|r| r.is_units())
    });
    require(withdrawals && payments, "account:malformed")
}

/// Every account the transition touches: first each withdrawal's, in order, then the others in the order
/// outputs first pay into them, then those that takes take from and give to.
pub fn touched<'a>(state: &State, b: &IntentBody, uses: &Uses, guarded: &Guarded<'a>, lying: &[Row]) -> Rule<Vec<Touched<'a>>> {
    let mut rows: Vec<Touched<'a>> = Vec::new();
    let mut touch = |owner: &Id, resource: &Id, taken_out: Amount, paid_in: Amount| -> Rule<()> {
        if let Some(row) = rows.iter_mut().find(|r| r.owner == *owner && r.resource_id == *resource) {
            // Conservation refuses outputs that add up to more, before anyone looks at this
            row.taken_out = row.taken_out.plus(taken_out).unwrap_or(Amount([255; 32]));
            row.paid_in = row.paid_in.plus(paid_in).unwrap_or(Amount([255; 32]));
            return Ok(());
        }
        let balance = if uses.how(&Topic::Account(*owner)) == Some(How::Write) { Some(state.balance(owner, resource)?.amount) } else { None };
        rows.push(Touched { owner: *owner, resource_id: *resource, object: guarded.by(owner), balance, taken_out, paid_in });
        Ok(())
    };
    for w in &b.withdrawals {
        touch(&w.principal, &w.resource_id, w.amount, Amount::ZERO)?;
    }
    for o in b.outputs.iter().filter(|o| o.is_payment()) {
        let Some(owner) = o.ownership.principal() else { continue };
        for r in &o.resources {
            if let Held::Amount(n) = r.held {
                touch(owner, &r.resource_id, Amount::ZERO, n)?;
            }
        }
    }
    for (t, r) in b.takes.iter().filter_map(|t| Some((t, lying.get(t.row as usize)?))) {
        if r.laid.is_none() {
            touch(&r.owner, &r.what, t.n, Amount::ZERO)?;
        }
        if t.laid.is_none() {
            touch(&t.to, &r.what, Amount::ZERO, t.n)?;
        }
    }
    Ok(rows)
}

impl Touched<'_> {
    /// What a predicate is shown of the balance: only where money goes out, or where the account is its own object's. If it saw what others have, each payment
    /// to them would rest on all payments before.
    pub fn shown(&self) -> Option<Amount> {
        self.balance.filter(|_| self.object.is_some() || self.taken_out > Amount::ZERO)
    }
}

/// The balances the transition leaves, in the order of `accounts`, and none where it only adds. Withdrawals come first, from what the
/// accounts held before: a transition cannot spend what it pays in.
pub fn settle(accounts: &[Touched]) -> Rule<Vec<Option<Amount>>> {
    let lacks = |a: &Touched| a.taken_out > a.balance.unwrap_or(Amount::ZERO);
    require(!accounts.iter().any(lacks), "account:insufficient")?;
    let left = |a: &Touched, balance: Amount| balance.minus(a.taken_out)?.plus(a.paid_in);
    accounts.iter().map(|a| a.balance.map(|n| left(a, n).or_refuse("conservation:u256_overflow")).transpose()).collect()
}
