//! Who pays for the work of an entry, where the ledger's config asks for it (Spec 20 §2.5).
//!
//! Every member of the log may cause so much work in each window for nothing. Whatever is beyond that costs its price, out of the money of whoever wrote
//! the entry, or of somebody who signed for just that, once (`Agreed`). So being a member may make work free, and never decides whose money moves.
//!
//! What this refuses costs nothing and leaves nothing. Once it has taken what is due, the transaction is judged on what is left, and a refusal then
//! undoes all but this. It knows nothing of what a transaction does, and the kernel knows nothing of this.
use crate::cbor::{decode, ensure, Read};
use crate::ids::{can_freeze, fee_payload, member_id, sha256, Amount, Id, Signature};
use crate::imports::{PathStep, Right};
use crate::kernel::{for_home, lasts, opens, transition, Call, Outcome};
use crate::record;
use crate::state::{refuse, require, Add, Balance, Code, Fault, Host, Key, OrRefuse, Rule, State, Stop, Table, Tables, Topic, Writes};
use crate::topics::Uses;
use crate::types::TransitionIntent;
use crate::work;
use alloc::{collections::BTreeMap, rc::Rc, string::ToString, vec::Vec};
use chronolog_tree::{allowance, seat};

record! {
    /// What work costs, of a ledger's config.
    Fees {
        /// The account that gets what is paid.
        to: Id = "to",
        /// What is paid with.
        asset: Id = "asset",
        /// For each unit that is not free.
        price: Amount = "price",
        share: Option<Share> = "share",
    }
}
record! {
    /// What every member of the log may cause for nothing. It counts for the person, whichever of their devices writes. What is not used is gone.
    Share {
        /// In each window.
        units: u64 = "units",
        /// For how long the ledger goes by what the log said of a member. Whoever left the log has their share for no longer than that.
        lasts_ms: u64 = "lastsMs",
        /// Which of the log's audiences are its members (Chronolog's docs/AUTHORITY_MODEL.md §2.10).
        audience: Rc<str> = "audience",
        window_ms: u64 = "windowMs",
    }
}
record! {
    /// How an entry pays. It lies beside the transaction, under the signature of the entry alone: nobody else who signs the transaction has to do with it.
    Pays {
        /// Who wrote the entry. Its bytes have to say so, since whose account it touches follows from them.
        by: Id = "by",
        /// More than this it never costs.
        most: Amount = "most",
        /// Whose share it uses first. It has to be that of whoever wrote the entry.
        seat: Option<Seat> = "seat",
        /// Who pays what is beyond the share. None: whoever wrote the entry.
        agreed: Option<Agreed> = "agreed",
    }
}
record! {
    /// Somebody who pays for this one transaction, in an entry that another key writes: such as a passkey, for the entries of a page.
    Agreed {
        by: Id = "by",
        /// Each is good for one payment. What was paid for once and refused has to be agreed to anew.
        number: u64 = "number",
        /// Over the transaction, the most it may cost and the number (`fee_payload`).
        signature: Signature = "signature",
    }
}
record! {
    /// A member, by the number of their seat in the log.
    Seat {
        /// What shows that this device is theirs. Not needed while the ledger still goes by what it was shown before.
        opens: Option<Opens> = "opens",
        number: u32 = "number",
    }
}
record! {
    /// Two slots of the seat that the entry shows: that of the device, and that of the cohort which makes somebody a member.
    Opens { slots: Rc<[u8]> = "slots", until: u32 = "until", cohort: u32 = "cohort", }
}

/// The log's list of its people, and those of them who may do something.
const SEATS: &str = "seats";
const AUDIENCE: &str = "audience";
const COHORTS: &str = "cohorts";
/// How a seat names a device that somebody only signed in on.
const ON_SIGN_IN: &[u8] = b"chronolog/seat/on-a-sign-in/v1";
const MINUTE: u64 = 60_000;
/// The most that Chronolog counts of anything, and so of work.
const MAX_UNITS: u64 = (1 << 53) - 1;
/// Two slots at the end of the longest way.
const MAX_SLOTS_BYTES: usize = 1 + 2 * (36 + 32 * (seat::MAX_STEPS - 1));
/// The rows that paying can reach: what there is of the payer's money, and of whoever gets it, which seat the device has, what is used of its share, and the numbers of the payer's fees.
pub const ROWS: usize = 5;
/// For at least so long a ledger goes by what the log said of a member: its signers say it anew once a day, and some of them may be away for one or two.
pub const LEAST_LASTS_MS: u64 = 3 * 24 * 60 * 60 * 1000;
/// How far the number of a fee may be from the highest one used, ahead of it or before it. Within that they come in any order, and one may never come.
pub const NUMBERS_APART: u64 = 64;

impl Fees {
    /// No entry costs more than an amount can say, and nobody can keep people from writing by freezing what they pay with.
    pub fn is_valid(&self, max_fuel: u64) -> bool {
        !can_freeze(&self.asset)
            && self.price > Amount::ZERO
            && self.price.is_u128()
            && self.price.low().checked_mul(u128::from(max_fuel)).is_some()
            && self.share.as_ref().is_none_or(|s| {
                max_fuel <= MAX_UNITS
                    && (1..=MAX_UNITS).contains(&s.units)
                    && (1..=allowance::MAX_WINDOW).contains(&s.window_ms)
                    && (LEAST_LASTS_MS..=allowance::MAX_WINDOW).contains(&s.lasts_ms)
            })
    }
}
impl Pays {
    pub fn is_formed(&self) -> Read<()> {
        let opens = self.seat.as_ref().and_then(|s| s.opens.as_ref());
        ensure(self.most.is_u128() && opens.is_none_or(|o| o.slots.len() <= MAX_SLOTS_BYTES) && self.agreed.as_ref().is_none_or(|a| a.by != self.by))
    }
    /// Whose money pays what is beyond the share.
    pub fn payer(&self) -> &Id {
        self.agreed.as_ref().map_or(&self.by, |a| &a.by)
    }
    /// What it counts beside the transaction.
    pub fn work(&self) -> u64 {
        (if self.shows() { work::RIGHT } else { 0 }) + if self.agreed.is_some() { work::AGREED } else { 0 }
    }
    /// Whether the entry brings rows of the log that every device has to check first.
    pub fn shows(&self) -> bool {
        self.seat.as_ref().is_some_and(|s| s.opens.is_some())
    }
    /// The topic of whose share it uses, where the ledger gives any.
    pub fn member(&self, fees: &Fees) -> Option<Topic> {
        self.seat.as_ref().filter(|_| fees.share.is_some()).map(|s| Topic::Member(member_id(s.number)))
    }
}
impl Agreed {
    pub fn message(&self, log: &Id, domain: &str, tx: &Id, pays: &Pays) -> Id {
        fee_payload(log, domain, tx, &pays.most, self.number)
    }
}
/// All that paying may read.
pub fn rows(fees: &Fees, pays: &Pays, uses: &Uses) -> Vec<Key> {
    let money = |who: Id| (Topic::Account(who), Table::Balances, fees.asset.to_vec());
    let mut rows = Vec::from([money(*pays.payer())]);
    if uses.sees(&Topic::Account(fees.to)) {
        rows.push(money(fees.to));
    }
    if let Some(member) = pays.member(fees) {
        rows.extend([Known::key(&pays.by), (member, Table::Work, Vec::new())]);
    }
    if let Some(agreed) = &pays.agreed {
        rows.push(number_key(&agreed.by));
    }
    rows
}

/// A state once something was paid.
struct After<'a> {
    before: &'a dyn Tables,
    paid: &'a BTreeMap<Key, Option<Vec<u8>>>,
}
impl Tables for After<'_> {
    fn get(&self, key: &Key) -> Rule<Option<Vec<u8>>> {
        self.paid.get(key).map_or_else(|| self.before.get(key), |row| Ok(row.clone()))
    }
    fn size_of(&self, key: &Key) -> Rule<Option<usize>> {
        self.paid.get(key).map_or_else(|| self.before.size_of(key), |row| Ok(row.as_ref().map(Vec::len)))
    }
}

/// Until when the log says that the holder of the key `by` is a member. None if it does not say so by this.
fn member_until(share: &Share, number: u32, opens: &Opens, right: &Right, by: &Id) -> Option<u64> {
    let [seat_row, cohort_row] = &right.rows[..] else { return None };
    let [PathStep::Text { value: seats }, PathStep::Index { value: at }] = &seat_row.path[..] else { return None };
    let [PathStep::Text { value: audience }, PathStep::Text { value: name }, PathStep::Text { value: cohorts }, PathStep::Text { value: cohort }] = &cohort_row.path[..] else {
        return None;
    };
    let named = &**seats == SEATS
        && *at == u64::from(number)
        && &**audience == AUDIENCE
        && *name == share.audience
        && &**cohorts == COHORTS
        && **cohort == *opens.cohort.to_string();
    let record: &[u8; 64] = seat_row.value.as_deref()?.try_into().ok()?;
    let root: Id = record[32..].try_into().ok()?;
    let (slots, signed_in) = (seat::read_slots(&opens.slots)?, sha256(&[ON_SIGN_IN, by].concat()));
    let theirs = |device: &Id| seat::in_slots(&root, &slots, device, opens.cohort, opens.until);
    if !named || !(theirs(by) || theirs(&signed_in)) {
        return None;
    }
    let end = |minute: u32| if minute == seat::NO_END { u64::MAX } else { u64::from(minute) * MINUTE };
    Some(right.through_ms.saturating_add(share.lasts_ms).min(end(opens.until)).min(end(decode(cohort_row.value.as_deref()?).ok()?)))
}
/// The seat that the key of an account was shown to have. It stands in that account, so that whoever names the seat of somebody else gets no further than their own.
/// 12 bytes, each number the lowest first.
struct Known {
    seat: u32,
    until: u64,
}
impl Known {
    fn key(who: &Id) -> Key {
        (Topic::Account(*who), Table::Seat, Vec::new())
    }
    fn row(&self) -> Vec<u8> {
        [&self.seat.to_le_bytes()[..], &self.until.to_le_bytes()].concat()
    }
    /// Until when this key is known to have that seat.
    fn until(state: &State, who: &Id, seat: u32) -> Rule<Option<u64>> {
        let Some(row) = state.tables.get(&Self::key(who))? else { return Ok(None) };
        let row: [u8; 12] = row.try_into().map_err(|_| Stop::Fault(Fault::State("seat")))?;
        let [a, b, c, d, until @ ..] = row;
        Ok((u32::from_le_bytes([a, b, c, d]) == seat).then(|| u64::from_le_bytes(until)))
    }
}
fn number_key(who: &Id) -> Key {
    (Topic::Account(*who), Table::Agreed, Vec::new())
}
/// The numbers of the fees that somebody signed for entries of others and that were taken: the one after the highest, and which of the 64 before it they are,
/// the lowest bit for the highest. All before those are gone. 16 bytes, each part the lowest first.
#[derive(Default)]
pub struct Used {
    pub next: u64,
    marks: u64,
}
impl Used {
    pub fn by(state: &State, who: &Id) -> Rule<Self> {
        let Some(row) = state.tables.get(&number_key(who))? else { return Ok(Self::default()) };
        let row: [u8; 16] = row.try_into().map_err(|_| Stop::Fault(Fault::State("agreed")))?;
        let [next, marks] = [0, 8].map(|at| u64::from_le_bytes(core::array::from_fn(|i| row[at + i])));
        Ok(Self { next, marks })
    }
    /// With this one too. None if it was used, is gone or lies too far ahead.
    fn with(&self, number: u64) -> Option<Self> {
        let after = number.checked_add(1)?;
        if after > self.next {
            let ahead = after - self.next;
            let marks = u32::try_from(ahead).ok().and_then(|n| self.marks.checked_shl(n)).unwrap_or(0) | 1;
            return (ahead <= NUMBERS_APART).then_some(Self { next: after, marks });
        }
        let mark = 1u64.checked_shl(u32::try_from(self.next - after).ok()?)?;
        (self.marks & mark == 0).then_some(Self { next: self.next, marks: self.marks | mark })
    }
    fn row(&self) -> Vec<u8> {
        [self.next.to_le_bytes(), self.marks.to_le_bytes()].concat()
    }
}

/// Takes what an entry owes that counts `fuel`: first of the share, then of the money.
fn pay(state: &State, fees: &Fees, pays: &Pays, right: Option<&Right>, uses: &Uses, at_ms: u64, fuel: u64) -> Rule<Writes> {
    let mut paid = Writes::default();
    let mut free = 0;
    if let (Some(share), Some(seat), Some(member)) = (&fees.share, &pays.seat, pays.member(fees)) {
        let until = match (&seat.opens, right) {
            (Some(opens), Some(right)) => {
                let until = member_until(share, seat.number, opens, right, &pays.by).or_refuse("fee:right_not_shown")?;
                paid.rows.insert(Known::key(&pays.by), Some(Known { seat: seat.number, until }.row()));
                Some(until)
            }
            _ => Known::until(state, &pays.by, seat.number)?,
        };
        // Nothing of a member is looked at before the seat is known to be theirs
        require(until.is_some_and(|until| at_ms <= until), "fee:not_a_member")?;
        let work = (member, Table::Work, Vec::new());
        let row = state.tables.get(&work)?.map(|row| row.try_into().map_err(|_| Stop::Fault(Fault::State("work")))).transpose()?;
        let spent = allowance::spend(row.as_ref(), at_ms, fuel, share.window_ms, share.units).ok_or(Stop::Fault(Fault::Time))?;
        free = spent.free;
        if let Some(row) = spent.row.filter(|_| free > 0) {
            paid.rows.insert(work, Some(row.to_vec()));
        }
    }
    // It fits, by the config (`is_valid`)
    let due = u128::from(fuel - free).checked_mul(fees.price.low()).map(Amount::from_u128).ok_or(Stop::Fault(Fault::State("fees")))?;
    require(due <= pays.most, "fee:above_most")?;
    if due > Amount::ZERO {
        let (money, payer) = (|who: Id| (Topic::Account(who), Table::Balances, fees.asset.to_vec()), *pays.payer());
        let left = state.balance(&payer, &fees.asset)?.amount.minus(due).or_refuse("fee:not_covered")?;
        if let Some(agreed) = &pays.agreed {
            let used = Used::by(state, &payer)?.with(agreed.number).or_refuse("fee:other_number")?;
            paid.rows.insert(number_key(&payer), Some(used.row()));
        }
        paid.rows.insert(money(payer), Balance { amount: left }.row());
        if uses.sees(&Topic::Account(fees.to)) {
            let before = if fees.to == payer { left } else { state.balance(&fees.to, &fees.asset)?.amount };
            let after = before.plus(due).filter(Amount::is_u128).ok_or(Stop::Fault(Fault::State("balances")))?;
            paid.rows.insert(money(fees.to), Balance { amount: after }.row());
        } else {
            paid.adds.insert(Topic::Account(fees.to), Vec::from([Add::Money(fees.asset, due)]));
        }
    }
    Ok(paid)
}

/// What an entry comes to with what it paid.
pub struct Entered {
    pub code: Code,
    pub stage: u8,
    pub fuel: u64,
    /// The hash of the transaction's body, where it was accepted.
    pub tx_id: Option<Id>,
    /// Whether it is refused for good, and nothing rests on it.
    pub lasts: bool,
    /// Of a refused one, what it paid.
    pub writes: Writes,
}
pub const ACCEPTED: &str = "accepted";
impl Entered {
    fn refused(code: Code, stage: u8, fuel: u64, paid: Writes) -> Self {
        Self { lasts: lasts(&code, stage) && paid == Writes::default(), code, stage, fuel, tx_id: None, writes: paid }
    }
}
/// What is due, if the entry says right how it pays.
fn due<'a>(fees: Option<&'a Fees>, pays: Option<&'a Pays>, right: Option<&Right>, author: Option<&Id>) -> Rule<Option<(&'a Fees, &'a Pays)>> {
    let Some(fees) = fees else {
        require(pays.is_none() && right.is_none(), "fee:not_taken")?;
        return Ok(None);
    };
    let Some(pays) = pays else { return refuse("fee:not_offered") };
    require(author == Some(&pays.by), "fee:not_by_author")?;
    require(pays.shows() == right.is_some(), "fee:right_not_shown")?;
    Ok(Some((fees, pays)))
}
/// Judges an entry: what costs nothing to refuse, then what it pays, then its transaction.
pub fn enter(state: &State, intent: &TransitionIntent, call: &Call, fees: Option<&Fees>, pays: Option<&Pays>, right: Option<&Right>, host: &impl Host) -> Result<Entered, Fault> {
    let taken = || match for_home(call).and_then(|()| due(fees, pays, right, call.author))? {
        Some((fees, pays)) => {
            opens(state, intent, call)?;
            if let Some(agreed) = &pays.agreed {
                require(host.verify(&agreed.by, &agreed.message(state.log_id, state.domain_id, &call.named.tx_id, pays), &agreed.signature)?, "fee:not_agreed")?;
            }
            pay(state, fees, pays, right, &call.named.uses, call.effective_time_ms, call.fuel)
        }
        None => Ok(Writes::default()),
    };
    let mut paid = match taken() {
        Ok(paid) => paid,
        Err(Stop::Refused(code)) => return Ok(Entered::refused(code, 1, call.fuel, Writes::default())),
        Err(Stop::Fault(fault)) => return Err(fault),
    };
    Ok(match transition(&State { tables: &After { before: state.tables, paid: &paid.rows }, ..*state }, intent, call, host)? {
        Outcome::Refused { code, stage } => Entered::refused(code, stage, call.fuel, paid),
        Outcome::Accepted(a) => {
            // It read what the payment had left, so where both wrote, its row counts
            paid.rows.extend(a.writes.rows);
            paid.emptied.extend(a.writes.emptied);
            for (topic, adds) in a.writes.adds {
                paid.adds.entry(topic).or_default().extend(adds);
            }
            Entered { code: ACCEPTED.into(), stage: 6, fuel: call.fuel, tx_id: Some(a.tx_id), lasts: false, writes: paid }
        }
    })
}

record! {
    /// What a member still has for nothing.
    Standing {
        left: u64 = "left",
        /// When the next window begins.
        again: u64 = "again",
        /// Until when the ledger goes by what it was shown of this device; none if it was never shown.
        until: Option<u64> = "until",
    }
}
/// What the holder of the key `device` in this seat has at `at_ms`. None where the ledger gives nobody a share.
pub fn standing(state: &State, fees: Option<&Fees>, seat: u32, device: &Id, at_ms: u64) -> Rule<Option<Standing>> {
    let Some(share) = fees.and_then(|f| f.share.as_ref()) else { return Ok(None) };
    let member = Topic::Member(member_id(seat));
    let until = Known::until(state, device, seat)?;
    let row = state.tables.get(&(member, Table::Work, Vec::new()))?.map(|row| row.try_into().map_err(|_| Stop::Fault(Fault::State("work")))).transpose()?;
    let spent = allowance::spend(row.as_ref(), at_ms, 0, share.window_ms, share.units).ok_or(Stop::Fault(Fault::Time))?;
    Ok(Some(Standing { left: spent.left, again: spent.again, until }))
}
