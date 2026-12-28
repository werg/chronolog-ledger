//! Rows: so much of something that belongs to somebody, and under which terms it may leave them (Spec 17 §2). A deal is a list of takes from rows,
//! said by those who sign and by the contracts that were asked. All takes are carried out, or none.
//!
//! What is decided here is `Rows.Ok` of `formal/lean/ChronologLedger/Rows.lean`, about which the laws are proved: nothing is made or lost, nobody gets
//! less than their rows say, and everybody can take their own back. `conformance/row-scenarios.ts` compares the two.
use crate::cbor::{Cbor, Malformed, Read, Reader};
use crate::ids::{asset_principal, thing_id, Amount, Id};
use crate::state::{refuse, require, OrRefuse, Rule, State};
use crate::supply::{self, Definitions, Supply};
use crate::types::Deal;
use crate::{choice, record};
use alloc::{collections::BTreeMap, vec::Vec};
use book_strike::{Lot, Move, Struck};

pub const MAX_ROWS: usize = 32;
pub const MAX_TAKES: usize = 32;
pub const MAX_WANTS: usize = 16;
/// The longest that a row can be written to stay open, in days: a hundred years.
pub const MAX_DAYS: u32 = 36_525;
/// Valid multi-lane split count range for a laid row (`lanes`).
pub const MIN_LANES: u32 = 2;
pub const MAX_LANES: u32 = 64;
/// Minimum period length (in milliseconds) for a standing-order row (`standing`).
pub const MIN_STANDING_PERIOD_MS: u64 = 60_000;
const DAY_MS: u64 = 86_400_000;

choice! {
    /// Somebody a row's terms name: one by their principal, whoever lays the row, or the thing that begins with ask `index` of the same transition. The
    /// last two are filled in when it is laid.
    Named { Ask = "ask" { index: u32 = "index" }, One = "one" { id: Id = "principalId" }, Layer = "layer" {}, }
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
    /// How much others may draw from a row in each period (Spec 17 §2, `CORE.md`). They draw once in a period, and one that has passed is gone.
    StandingSpec {
        /// From when on they may draw next. The periods are counted from the first.
        next_ms: u64 = "nextMs",
        /// Length of each period in milliseconds (`>= 60_000`).
        period_ms: u64 = "periodMs",
        /// The most that one entry may draw (`> 0`, `< 2^128`).
        per_period: Amount = "perPeriod",
    }
}
record! {
    /// What an owner attaches when they lay a row.
    Laid {
        /// Under which terms the owner takes what they are paid. None: free of any. Written as whoever pays has to write it.
        form: Option<Terms> = "form",
        /// In how many lanes it is laid (`2..=64`), each a row of its own with whole pieces of it: never more lanes than pieces. What lies there says `None`.
        lanes: Option<u32> = "lanes",
        terms: Terms = "terms",
        /// Optional standing-order periodic draw limit for non-owners.
        standing: Option<StandingSpec> = "standing",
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
    /// Where a take goes: to somebody, to the thing that begins with ask `index` of the same transition, or back to the supply, which destroys it.
    Goes {
        Ask = "ask" { index: u32 = "index" },
        One = "one" { id: Id = "principalId" },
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
        /// Whose word this is: somebody who signs, or an asset, for what its issuer makes of it.
        by: Id = "by",
        to: Goes = "to",
        /// The row, by its place among those the transition names.
        row: u32 = "row",
        /// What is attached to it there. Only the owner of the row it comes from may say this.
        laid: Option<Laid> = "laid",
        /// Whether it is theirs already, such as what comes back to them: it arrives like any other money, and pays for nothing that is asked for them here.
        owed: bool = "owed",
        n: Amount = "amount",
    }
}
record! {
    /// What somebody has to get from others in all, beside what rows say. Anybody may be wanted for: all that it can do is to refuse.
    Want { of: Id = "of", to: Id = "to", form: Option<Terms> = "form", n: Amount = "amount", }
}

/// Whether a standing-order specification is well formed.
pub fn standing_ok(st: &StandingSpec) -> bool {
    st.period_ms >= MIN_STANDING_PERIOD_MS && st.per_period > Amount::ZERO && st.per_period.is_u128()
}
impl StandingSpec {
    /// Once somebody has drawn at `now`: next at the start of the period after the one `now` is in.
    pub fn after(&self, now: u64) -> Self {
        Self { next_ms: book_strike::standing_after(self.next_ms, self.period_ms, now), ..self.clone() }
    }
}
/// Whether an optional lane count is well formed (`None`, or `2..=64`).
pub fn lanes_ok(lanes: Option<u32>) -> bool {
    lanes.is_none_or(|k| (MIN_LANES..=MAX_LANES).contains(&k))
}
/// What lies in each lane of `n` with pieces of `per`: whole pieces, the first lanes one more, and a begun piece only in the last. So the lanes together cost
/// what the row would have cost, and hold what it would have held. A lane without a piece isn't laid. Without `per` the row is one piece.
pub fn lane_amounts(n: u128, per: Option<Piece>, lanes: u32) -> Vec<(u32, u128)> {
    let k = u128::from(lanes.max(1));
    let per = per.filter(|p| p.0.is_u128()).map_or(n, |p| p.0.low()).max(1);
    let pieces = n.div_ceil(per);
    let end = |lane: u128| per.saturating_mul(lane * (pieces / k) + lane.min(pieces % k)).min(n);
    (0..lanes.max(1)).map(|lane| (lane, end(u128::from(lane) + 1) - end(u128::from(lane)))).filter(|(_, n)| *n > 0).collect()
}

/// Stage 1: every source once, and every take and want of something.
pub fn check_shapes(b: &Deal) -> Rule<()> {
    let some = |n: &Amount| *n > Amount::ZERO && n.is_u128();
    let begins = |i: u32| b.asks.get(i as usize).is_some_and(|x| x.thing.is_none());
    let named = |n: &Option<Named>| match n {
        Some(Named::Ask { index }) => begins(*index),
        _ => true,
    };
    let laid = |l: &Laid| {
        named(&l.terms.by)
            && named(&l.terms.only)
            && l.form.as_ref().is_none_or(fixed)
            && lanes_ok(l.lanes)
            // Each lane would have the whole limit
            && (l.lanes.is_none() || l.standing.is_none())
            && l.standing.as_ref().is_none_or(standing_ok)
    };
    let take = |t: &Take| {
        let from = b.rows.get(t.row as usize);
        let goes = match &t.to {
            Goes::One { .. } => true,
            Goes::Ask { index } => begins(*index),
            Goes::Supply { .. } => t.laid.is_none() && from.is_some_and(|r| r.supply().is_none()),
        };
        let owed = !t.owed || t.to.supply().is_none();
        some(&t.n) && from.is_some() && goes && owed && t.laid.as_ref().is_none_or(laid)
    };
    let ok = !b.rows.iter().enumerate().any(|(i, r)| b.rows[..i].contains(r))
        && b.takes.iter().all(take)
        && b.wants.iter().all(|w| some(&w.n) && w.form.as_ref().is_none_or(fixed));
    require(ok, "row:malformed")
}
/// Terms that name nobody by a place in the transition.
pub fn fixed(t: &Terms) -> bool {
    ![&t.by, &t.only].into_iter().any(|n| matches!(n, Some(Named::Ask { .. })))
}
/// A take with everybody it names.
#[derive(Clone, Debug)]
pub struct Go {
    pub by: Id,
    pub to: To,
    pub row: usize,
    pub n: u128,
    pub laid: Option<Laid>,
    pub owed: bool,
    /// What it makes some of.
    pub mints: Option<Supply>,
    /// The number of the row that it lays.
    pub place: u32,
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
pub fn takes(b: &Deal, tx: &Id) -> Vec<Go> {
    let named = |n: &Option<Named>| match n {
        Some(Named::Ask { index }) => Some(Named::One { id: thing_id(tx, *index) }),
        n => n.clone(),
    };
    let laid = |l: &Laid| Laid {
        terms: Terms { by: named(&l.terms.by), only: named(&l.terms.only), ..l.terms.clone() },
        form: l.form.clone(),
        lanes: l.lanes,
        standing: l.standing.clone(),
    };
    let go = |(i, t): (usize, &Take)| Go {
        by: t.by,
        to: match &t.to {
            Goes::One { id } => To::One(*id),
            Goes::Ask { index } => To::One(thing_id(tx, *index)),
            Goes::Supply { unit, resource_id } => To::Supply(Supply { resource_id: *resource_id, unit: *unit }),
        },
        row: t.row as usize,
        n: t.n.low(),
        laid: t.laid.as_ref().map(laid),
        owed: t.owed,
        mints: b.rows.get(t.row as usize).and_then(Source::supply),
        place: crate::cbor::place(i),
    };
    b.takes.iter().enumerate().map(go).collect()
}
/// The rows a transition takes from, as they are.
pub fn load(state: &State, definitions: &Definitions, b: &Deal, takes: &[Go]) -> Rule<Vec<Row>> {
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

/// What a deal leaves: how much is still in each row, whether others drew from it, which uses up the period of a standing order, and the rows that its takes lay, in their order.
#[derive(Debug, PartialEq, Eq)]
pub struct Dealt {
    pub left: Vec<u128>,
    pub advanced: Vec<bool>,
    pub rows: Vec<Row>,
}

/// Judges a deal at `effective_time_ms`. That everybody in whose name something is taken said so, somebody else has looked at.
pub fn deal(effective_time_ms: u64, rows: &[Row], wants: &[Want], takes: &[Go]) -> Rule<Dealt> {
    let today = day(effective_time_ms);
    let lots: Vec<Lot> = rows.iter().map(|r| Lot { n: r.n, limit: r.standing().map(|s| s.per_period.low()) }).collect();
    let mut moves = Vec::with_capacity(takes.len());
    for t in takes {
        let to = t.to.owner();
        let row = rows.get(t.row).or_refuse("row:malformed")?;
        let (own, to_owner) = (row.owned_by(today, &t.by), to == row.owner);
        // A standing order isn't drawn from before its time, though it may be handed back
        let due = to_owner || row.standing().is_none_or(|s| s.next_ms <= effective_time_ms);
        moves.push(Move { row: t.row, n: t.n, own, to_owner, allowed: own || due && row.lets(today, t, &to) });
    }
    let (left, used) = match book_strike::strike_moves(&lots, &moves) {
        Struck::Done(left, used) => (left, used),
        Struck::NotAllowed => return refuse("row:not_allowed"),
        Struck::TooLittle => return refuse("row:too_little"),
    };
    let (mut landed, mut paid) = (Vec::with_capacity(takes.len()), Paid::default());
    for t in takes {
        let (row, to) = (&rows[t.row], t.to.owner());
        if let Some(form) = form_of(t.laid.as_ref()).filter(|_| book_strike::counts(to == row.owner, t.owed, row.is_theirs(t, &to))) {
            paid.add(to, row.what, form, Some(t.n));
        }
        let laid = t.laid.as_ref().map(|l| l.filled(today, &row.owner, t.n));
        landed.push(Row { owner: to, what: row.what, n: t.n, laid });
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
    let obligations: Vec<book_strike::Obligation> = due
        .0
        .iter()
        .map(|(what, d)| {
            let p = paid.0.get(what).copied().unwrap_or(Some(0));
            book_strike::Obligation { due_ok: d.is_some(), due: d.unwrap_or(0), paid_ok: p.is_some(), paid: p.unwrap_or(0) }
        })
        .collect();
    require(book_strike::all_covered(&obligations), "row:underpaid")?;
    let advanced = used.into_iter().map(|u| u > 0).collect();
    Ok(Dealt { left, advanced, rows: landed })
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
/// The form in which something arrives. What itself asks for a form, splits into lanes, or carries a standing limit when taken back has none that anybody could write.
fn form_of(laid: Option<&Laid>) -> Option<Option<&Terms>> {
    match laid {
        None => Some(None),
        Some(Laid { form: None, lanes: None, standing: None, terms }) => Some(Some(terms)),
        Some(_) => None,
    }
}

impl Row {
    fn standing(&self) -> Option<&StandingSpec> {
        self.laid.as_ref()?.standing.as_ref()
    }
    /// As its topic keeps it with so much in it, if it was laid.
    pub fn lying(&self, n: u128) -> Option<Lying> {
        self.lying_drawn(n, None)
    }
    /// As its topic keeps it with so much in it, if others drew from it at `drawn`.
    pub fn lying_drawn(&self, n: u128, drawn: Option<u64>) -> Option<Lying> {
        self.laid.clone().map(|mut laid| {
            if let (Some(now), Some(st)) = (drawn, &mut laid.standing) {
                *st = st.after(now);
            }
            Lying { laid, owner: self.owner, amount: Amount::from_u128(n), resource_id: self.what }
        })
    }
    /// Whether somebody else delivers to them what its terms give them for nothing: it is theirs already, whoever carries it there.
    fn is_theirs(&self, t: &Go, to: &Id) -> bool {
        self.laid.as_ref().is_some_and(|Laid { terms, .. }| {
            t.by != self.owner && terms.least == Amount::ZERO && (terms.by.is_none() || terms.only.as_ref().is_some_and(|named| named.is(to)))
        })
    }
    /// Whether they take it as its owner: at any time, or once the day has come up to which they bound it. No terms hold them.
    fn owned_by(&self, today: u64, who: &Id) -> bool {
        let (bound, reached) = self.laid.as_ref().map_or((false, true), |l| (l.terms.bound, l.terms.until.reached(today)));
        book_strike::owned_by(self.owner == *who, bound, reached)
    }
    /// Whether its owner gave it out of their hands until a day that hasn't come: only those whom its terms name can take it.
    pub fn is_bound(&self, today: u64) -> bool {
        self.laid.as_ref().is_some_and(|l| l.terms.bound && !l.terms.until.reached(today))
    }
    /// Whether its terms let a take go. Whoever they name may also hand it back early; who isn't named may not, or any stranger could take down
    /// everybody's offers.
    fn lets(&self, today: u64, t: &Go, to: &Id) -> bool {
        let Some(Laid { terms, .. }) = &self.laid else { return false };
        let back = *to == self.owner;
        let (by_any, by_matches) = match &terms.by {
            None => (true, false),
            Some(named) => (false, named.is(&t.by)),
        };
        let only_ok = terms.only.as_ref().is_none_or(|named| named.is(to));
        book_strike::lets_take(today, terms.from, terms.until.reached(today), by_matches, by_any, only_ok, back, t.laid.is_some())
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
        let per = match self.per {
            Some(Piece(per)) if per.is_u128() => Some(per.low()),
            Some(_) => return Some(self.least).filter(Amount::is_u128).map(|l| if n > 0 { l.low() } else { 0 }),
            None => None,
        };
        let least = Some(self.least).filter(Amount::is_u128)?.low();
        book_strike::piece_price(all, per, least, n)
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
        Self { form: self.form.clone(), lanes: None, terms, standing: self.standing.clone() }
    }
}
