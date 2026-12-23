//! Rows: so much of something that belongs to somebody, and under which terms it may leave them (Spec 17 §2). A deal is a list of takes from rows,
//! said by those who sign and by the contracts that were asked. All takes are carried out, or none.
//!
//! What is decided here is `Rows.Ok` of `formal/lean/ChronologLedger/Rows.lean`, about which the laws are proved: nothing is made or lost, nobody gets
//! less than their rows say, and everybody can take their own back. `conformance/row-scenarios.ts` compares the two.
use crate::cbor::{Cbor, Malformed, Read, Reader};
use crate::ids::{asset_principal, object_principal, Amount, Id};
use crate::kernel::ref_of_output;
use crate::state::{require, OrRefuse, Rule, State};
use crate::supply::{self, Definitions, Supply};
use crate::types::{IntentBody, Redeemer};
use crate::{choice, record};
use alloc::{collections::BTreeMap, vec::Vec};

pub const MAX_ROWS: usize = 32;
pub const MAX_TAKES: usize = 32;
pub const MAX_WANTS: usize = 16;
/// The longest that a row can be written to stay open, in days: a hundred years.
pub const MAX_DAYS: u32 = 36_525;
const DAY_MS: u64 = 86_400_000;

choice! {
    /// Somebody a row's terms name: one by their principal, whoever lays the row, or the contract that output `index` of the same transition makes. The
    /// last two are filled in when it is laid.
    Named { One = "one" { id: Id = "principalId" }, Layer = "layer" {}, Output = "output" { index: u32 = "index" }, }
}
choice! {
    /// From when on only the owner may touch a row: a day, or so many days after the one on which it is laid.
    Until { Day = "day" { day: u64 = "number" }, Days = "days" { days: Days = "number" }, }
}
/// How many days, at least one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Days(pub u32);
impl Cbor for Days {
    fn read(r: &mut Reader) -> Read<Self> {
        Some(u32::read(r)?).filter(|n| (1..=MAX_DAYS).contains(n)).map(Self).ok_or(Malformed)
    }
    fn write(&self, out: &mut Vec<u8>) {
        self.0.write(out);
    }
}
/// The size of a piece, which is not nothing: "at least 5 for each 0" would be a price of nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Piece(pub Amount);
impl Cbor for Piece {
    fn read(r: &mut Reader) -> Read<Self> {
        Some(Amount::read(r)?).filter(|n| *n > Amount::ZERO).map(Self).ok_or(Malformed)
    }
    fn write(&self, out: &mut Vec<u8>) {
        self.0.write(out);
    }
}
record! {
    /// How a row may leave its owner without them.
    Terms {
        /// Who may let it go. None: anybody.
        by: Option<Named> = "by",
        /// What the owner is paid in.
        of: Id = "of",
        /// The size of a piece. Whoever takes less pays for a whole one. None: the whole row is one piece.
        per: Option<Piece> = "per",
        /// The first day on which it may leave.
        from: u64 = "from",
        /// To whom alone, besides the owner.
        only: Option<Named> = "only",
        /// Whether the owner has to wait for `until` too.
        bound: bool = "bound",
        /// How much of `of` the owner gets for each begun piece, from others and in the same deal.
        least: Amount = "least",
        until: Until = "until",
    }
}
record! {
    /// What an owner attaches when they lay a row.
    Laid {
        /// Under which terms the owner takes what they are paid. None: free of any. Written as whoever pays has to write it.
        form: Option<Terms> = "form",
        terms: Terms = "terms",
    }
}
choice! {
    /// A row that a transition takes from: what somebody has free of an asset, one that was laid, or what there isn't yet of an asset, or of one unit
    /// of a collection. A take from that makes it.
    Source {
        Balance = "balance" { owner: Id = "owner", resource_id: Id = "resourceId" },
        Row = "row" { id: Id = "rowId" },
        Supply = "supply" { unit: Option<Id> = "unit", resource_id: Id = "resourceId" },
    }
}
impl Source {
    pub fn supply(&self) -> Option<Supply> {
        match self {
            Self::Supply { unit, resource_id } => Some(Supply { resource_id: *resource_id, unit: *unit }),
            _ => None,
        }
    }
}
choice! {
    /// Where a take goes: to somebody, to the contract that an output of the same transition makes, or back to the supply, which destroys it.
    Goes {
        One = "one" { id: Id = "principalId" },
        Output = "output" { index: u32 = "index" },
        Supply = "supply" { unit: Option<Id> = "unit", resource_id: Id = "resourceId" },
    }
}
impl Goes {
    pub fn supply(&self) -> Option<Supply> {
        match self {
            Self::Supply { unit, resource_id } => Some(Supply { resource_id: *resource_id, unit: *unit }),
            _ => None,
        }
    }
}
record! {
    /// A row that was laid, as its topic keeps it. One with nothing left in it is gone, and never comes back, since its id comes from the
    /// transition that laid it.
    Lying { laid: Laid = "laid", owner: Id = "owner", amount: Amount = "amount", resource_id: Id = "resourceId", }
}
/// A row as it lies there. Without `laid` it is somebody's own with nothing attached.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row {
    pub owner: Id,
    pub what: Id,
    pub n: u128,
    pub laid: Option<Laid>,
}
record! {
    /// So much of a row goes to somebody.
    Take {
        /// Whose word this is: somebody who signs, a contract, whose program is asked, or an asset, for what is made of it.
        by: Id = "by",
        to: Goes = "to",
        /// The row, by its place among those the transition names.
        row: u32 = "row",
        /// What is attached to it there. Only the owner of the row it comes from may say this.
        laid: Option<Laid> = "laid",
        n: Amount = "amount",
        /// For the program of the asset, where some of it is made or destroyed.
        supply: Option<Redeemer> = "supply",
        /// For the contract's program.
        redeemer: Option<Redeemer> = "redeemer",
    }
}
record! {
    /// What somebody who signs has to get from others in all, beside what their rows say.
    Want { of: Id = "of", to: Id = "to", form: Option<Terms> = "form", n: Amount = "amount", }
}

/// Stage 1: every source once, and every take and want of something.
pub fn check_shapes(b: &IntentBody) -> Rule<()> {
    let some = |n: &Amount| *n > Amount::ZERO && n.is_u128();
    // Only a contract is somebody whom a transition can make
    let made = |i: u32| b.outputs.get(i as usize).is_some_and(|o| o.ownership.program().is_some());
    let named = |n: &Option<Named>| !matches!(n, Some(Named::Output { index }) if !made(*index));
    let fixed = |t: &Terms| ![&t.by, &t.only].into_iter().any(|n| matches!(n, Some(Named::Output { .. })));
    let laid = |l: &Laid| named(&l.terms.by) && named(&l.terms.only) && l.form.as_ref().is_none_or(fixed);
    let take = |t: &Take| {
        let from = b.rows.get(t.row as usize);
        let goes = match &t.to {
            Goes::One { .. } => true,
            Goes::Output { index } => made(*index),
            Goes::Supply { .. } => t.laid.is_none() && from.is_some_and(|r| r.supply().is_none()),
        };
        some(&t.n) && from.is_some() && goes && t.laid.as_ref().is_none_or(laid)
    };
    let ok = !b.rows.iter().enumerate().any(|(i, r)| b.rows[..i].contains(r))
        && b.takes.iter().all(take)
        && b.wants.iter().all(|w| some(&w.n) && w.form.as_ref().is_none_or(fixed));
    require(ok, "row:malformed")
}
/// A take with everybody it names.
pub struct Go {
    pub by: Id,
    pub to: To,
    pub row: usize,
    pub n: u128,
    pub laid: Option<Laid>,
    /// What it makes some of.
    pub mints: Option<Supply>,
}
impl Go {
    /// What it makes or destroys some of. It never does both.
    pub fn supply(&self) -> Option<Supply> {
        self.mints.or(match self.to {
            To::Supply(of) => Some(of),
            To::One(_) => None,
        })
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum To {
    One(Id),
    Supply(Supply),
}
impl To {
    /// Whose it is then. What went back to a supply is nobody's any more.
    fn owner(&self) -> Id {
        match self {
            Self::One(id) => *id,
            Self::Supply(of) => asset_principal(&of.resource_id),
        }
    }
}
/// Its takes, once their form is right.
pub fn takes(b: &IntentBody, tx: &Id) -> Rule<Vec<Go>> {
    let made = |i: u32| -> Rule<Id> { Ok(object_principal(&ref_of_output(b, tx, i as usize)?.object_id)) };
    let named = |n: &Option<Named>| -> Rule<Option<Named>> {
        Ok(match n {
            Some(Named::Output { index }) => Some(Named::One { id: made(*index)? }),
            n => n.clone(),
        })
    };
    let laid = |l: &Laid| -> Rule<Laid> {
        Ok(Laid { terms: Terms { by: named(&l.terms.by)?, only: named(&l.terms.only)?, ..l.terms.clone() }, form: l.form.clone() })
    };
    let go = |t: &Take| {
        Ok(Go {
            by: t.by,
            to: match &t.to {
                Goes::One { id } => To::One(*id),
                Goes::Output { index } => To::One(made(*index)?),
                Goes::Supply { unit, resource_id } => To::Supply(Supply { resource_id: *resource_id, unit: *unit }),
            },
            row: t.row as usize,
            n: t.n.low(),
            laid: t.laid.as_ref().map(laid).transpose()?,
            mints: b.rows.get(t.row as usize).and_then(Source::supply),
        })
    };
    b.takes.iter().map(go).collect()
}
/// The rows a transition takes from, as they are.
pub fn load(state: &State, definitions: &Definitions, b: &IntentBody, takes: &[Go]) -> Rule<Vec<Row>> {
    let of = |source: &Source| match source {
        Source::Supply { unit, resource_id } => supply::unmade(state, definitions, &Supply { resource_id: *resource_id, unit: *unit }),
        Source::Balance { owner, resource_id } => Ok(Row { owner: *owner, what: *resource_id, n: state.balance(owner, resource_id)?.amount.low(), laid: None }),
        Source::Row { id } => {
            let Lying { laid, owner, amount, resource_id } = state.row(id)?.or_refuse("row:absent")?;
            Ok(Row { owner, what: resource_id, n: amount.low(), laid: Some(laid) })
        }
    };
    let rows: Vec<Row> = b.rows.iter().map(of).collect::<Rule<_>>()?;
    for t in takes {
        if let (To::Supply(of), Some(row)) = (&t.to, rows.get(t.row)) {
            supply::check(definitions, of)?;
            require(row.what == of.what(), "supply:wrong_asset")?;
        }
    }
    Ok(rows)
}
/// The day of a time, on which all devices agree.
pub fn day(at_ms: u64) -> u64 {
    at_ms / DAY_MS
}

/// What a deal leaves: how much is still in each row, and the rows that its takes lay, in their order.
#[derive(Debug, PartialEq, Eq)]
pub struct Dealt {
    pub left: Vec<u128>,
    pub rows: Vec<Row>,
}

/// Judges a deal on the day `today`. That everybody in whose name something is taken said so, somebody else has looked at.
pub fn deal(today: u64, rows: &[Row], wants: &[Want], takes: &[Go]) -> Rule<Dealt> {
    let mut left: Vec<u128> = rows.iter().map(|r| r.n).collect();
    let mut used = alloc::vec![0u128; rows.len()];
    let (mut landed, mut paid) = (Vec::with_capacity(takes.len()), Paid::default());
    for t in takes {
        let (at, n, to) = (t.row, t.n, t.to.owner());
        let row = rows.get(at).or_refuse("row:malformed")?;
        let own = row.owned_by(today, &t.by);
        require(own || row.lets(today, t, &to), "row:not_allowed")?;
        left[at] = left[at].checked_sub(n).or_refuse("row:too_little")?;
        if to != row.owner {
            if !own {
                used[at] += n; // no more than was in the row
            }
            if let Some(form) = form_of(t.laid.as_ref()) {
                paid.add(to, row.what, form, Some(n));
            }
        }
        let laid = t.laid.as_ref().map(|l| l.filled(today, &row.owner, n));
        landed.push(Row { owner: to, what: row.what, n, laid });
    }
    let mut due = Paid::default();
    for (row, used) in rows.iter().zip(&used).filter(|(_, used)| **used > 0) {
        if let Some(l) = &row.laid {
            due.add(row.owner, l.terms.of, l.form.as_ref(), l.terms.price(row.n, *used));
        }
    }
    for w in wants {
        due.add(w.to, w.of, w.form.as_ref(), Some(w.n.low()));
    }
    let covered = |(what, n): (_, &Option<u128>)| *n == Some(0) || n.is_some_and(|n| paid.0.get(what).is_some_and(|got| got.is_some_and(|got| got >= n)));
    require(due.0.iter().all(covered), "row:underpaid")?;
    Ok(Dealt { left, rows: landed })
}

/// By who gets it, of what, and in which form: nothing counts for two of them. None is more than there can be of anything.
#[derive(Default)]
struct Paid(BTreeMap<(Id, Id, Option<Vec<u8>>), Option<u128>>);
impl Paid {
    fn add(&mut self, to: Id, of: Id, form: Option<&Terms>, n: Option<u128>) {
        let sum = self.0.entry((to, of, form.map(crate::cbor::encode))).or_insert(Some(0));
        *sum = sum.zip(n).and_then(|(sum, n)| sum.checked_add(n));
    }
}
/// The form in which something arrives. What itself asks for a form when it is taken back has none that anybody could write.
fn form_of(laid: Option<&Laid>) -> Option<Option<&Terms>> {
    match laid {
        None => Some(None),
        Some(Laid { form: None, terms }) => Some(Some(terms)),
        Some(_) => None,
    }
}

impl Row {
    /// As its topic keeps it with so much in it, if it was laid.
    pub fn lying(&self, n: u128) -> Option<Lying> {
        self.laid.clone().map(|laid| Lying { laid, owner: self.owner, amount: Amount::from_u128(n), resource_id: self.what })
    }
    /// Whether they take it as its owner: at any time, or once the day has come up to which they bound it. No terms hold them.
    fn owned_by(&self, today: u64, who: &Id) -> bool {
        self.owner == *who && self.laid.as_ref().is_none_or(|l| !l.terms.bound || l.terms.until.reached(today))
    }
    /// Whether its terms let a take go. Whoever they name may also hand it back early; who isn't named may not, or any stranger could take down
    /// everybody's offers.
    fn lets(&self, today: u64, t: &Go, to: &Id) -> bool {
        let Some(Laid { terms, .. }) = &self.laid else { return false };
        let back = *to == self.owner;
        let by = match &terms.by {
            None => !back,
            Some(named) => named.is(&t.by),
        };
        let only = terms.only.as_ref().is_none_or(|named| named.is(to)) || back;
        t.laid.is_none() && by && only && terms.from <= today && !terms.until.reached(today)
    }
}
impl Named {
    fn is(&self, who: &Id) -> bool {
        matches!(self, Self::One { id } if id == who)
    }
    fn filled(&self, layer: &Id) -> Self {
        match self {
            Self::Layer {} => Self::One { id: *layer },
            one => one.clone(),
        }
    }
}
impl Until {
    /// What lies there has its day filled in. Without one it would be open to its owner alone.
    fn reached(&self, today: u64) -> bool {
        match self {
            Self::Day { day } => *day <= today,
            Self::Days { .. } => true,
        }
    }
}
impl Terms {
    /// What the owner is due for `n` of a row of `all`: `least` for each piece, and for a begun one too.
    fn price(&self, all: u128, n: u128) -> Option<u128> {
        // A piece larger than all there can be is begun and never whole
        let pieces = match self.per {
            Some(Piece(per)) if per.is_u128() => n.div_ceil(per.low()),
            Some(_) => u128::from(n > 0),
            None => n.div_ceil(all),
        };
        if pieces == 0 || self.least == Amount::ZERO {
            return Some(0);
        }
        Some(self.least).filter(Amount::is_u128)?.low().checked_mul(pieces)
    }
}
impl Laid {
    /// What was written, once it is laid: by whom, how much, until which day. The form stays as written, since that is how payments are compared.
    fn filled(&self, today: u64, layer: &Id, n: u128) -> Self {
        let t = &self.terms;
        let day = match t.until {
            Until::Day { day } => day,
            Until::Days { days } => today.saturating_add(u64::from(days.0)),
        };
        let named = |x: &Option<Named>| x.as_ref().map(|x| x.filled(layer));
        let terms = Terms { by: named(&t.by), only: named(&t.only), per: Some(t.per.unwrap_or(Piece(Amount::from_u128(n)))), until: Until::Day { day }, ..t.clone() };
        Self { form: self.form.clone(), terms }
    }
}
