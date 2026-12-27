//! Somebody has one asset and wants another, and doesn't care by which way (Spec 26 §4). Each such job is a thing of its own, which has the money until it is over.
//!
//! 1. The owner puts in what they have, and says what they want at the least.
//! 2. Until `offers_end_ms`, solvers lay down a bond, and say only the hash of how much they offer.
//! 3. Until `open_end_ms`, they say how much it was.
//! 4. Then whoever offered most has a turn of `turn_ms` to pay in just that, and gets what the owner put in. After it comes the next one's turn.
//! 5. Once it was done, or all turns went by, anybody ends the job. The owner has what was paid in, or their own back, and the bond of each who didn't open their offer or let
//!    their turn go by. All others have their bonds back.
//!
//! Whose turn it is and who loses a bond is decided in `offers`, and proved there.
use contract::account::says;
use contract::{choice, decode, prefixed, record, Amount, Goes, Id, Look, No, Question, Yes, MALFORMED};
use offers::{lost, place, turns};

/// One ask may name 16 to pay: each solver their bond, and the owner in three assets.
pub const MAX_OFFERS: usize = 12;
/// To how many what the owner put in can go, such as several pools.
pub const MAX_PARTS: usize = 8;
const OFFER_TAG: &str = "chronolog-ledger/offer/v1";
const JOB: &[u8] = b"job";

const NOT_AUTHORIZED: No = No(3);
const BAD_PHASE: No = No(4);
const NO_JOB: No = No(5);
const FULL: No = No(6);
const ALREADY_OFFERED: No = No(7);
const NO_OFFER: No = No(8);
const BAD_COMMITMENT: No = No(9);
const BELOW_LEAST: No = No(10);
const SMALL_BOND: No = No(11);
const NOT_YOUR_TURN: No = No(12);
const ALREADY_DONE: No = No(13);

record! {
    /// `amount`: none until it is opened.
    Offered {
        bond: Amount = "bond",
        amount: Option<Amount> = "amount",
        solver: Id = "solver",
        commit_hash: Id = "commitHash",
    }
}
record! {
    Terms {
        /// What the owner puts in, all of which goes to whoever does it.
        sell: Id = "sell",
        want: Id = "want",
        least: Amount = "least",
        amount: Amount = "amount",
        bond_of: Id = "bondOf",
        turn_ms: u64 = "turnMs",
        /// The smallest bond. In a full job a larger one takes the place of the smallest.
        least_bond: Amount = "leastBond",
        open_end_ms: u64 = "openEndMs",
        offers_end_ms: u64 = "offersEndMs",
    }
}
record! {
    Job {
        /// By whose offer it was done.
        done: Option<Id> = "done",
        owner: Id = "owner",
        terms: Terms = "terms",
        offers: Vec<Offered> = "offers",
    }
}
record! { Part { to: Id = "to", amount: Amount = "amount", } }

choice! { Wish {
    Begin = "begin" { owner: Id = "owner", terms: Terms = "terms" },
    Offer = "offer" { stake: Amount = "stake", solver: Id = "solver", commit_hash: Id = "commitHash" },
    Open = "open" { salt: Id = "salt", amount: Amount = "amount", solver: Id = "solver" },
    /// `parts`: to whom what the owner put in goes, all of it.
    Settle = "settle" { parts: Vec<Part> = "parts", solver: Id = "solver" },
    End = "end" {},
} }

fn commitment(job: &Id, solver: &Id, amount: u128, salt: &Id) -> Id {
    prefixed(OFFER_TAG, &[&job[..], solver, &amount.to_be_bytes(), salt].concat())
}
/// How much it is, if there can be so much of anything.
fn some(n: &Amount) -> Result<u128, No> {
    Some(n).filter(|n| n.is_u128() && n.low() > 0).map(|n| n.low()).ok_or(MALFORMED)
}
fn sums(job: &Job) -> Vec<offers::Offer> {
    job.offers.iter().map(|o| offers::Offer { amount: o.amount.map_or(0, |n| n.low()), bond: o.bond.low(), opened: o.amount.is_some() }).collect()
}
fn standing(q: &Question) -> Result<(u32, Job), No> {
    let (at, job) = q.own(JOB)?;
    Ok((at, job.ok_or(NO_JOB)?))
}
/// How many turns are over.
fn over(q: &Question, terms: &Terms) -> Result<usize, No> {
    let since = q.at_ms.checked_sub(terms.open_end_ms).ok_or(BAD_PHASE)?;
    Ok(usize::try_from(since / terms.turn_ms.max(1)).unwrap_or(usize::MAX))
}

contract::program!(answer);
fn answer(q: &Question) -> Result<Yes, No> {
    let wish: Wish = decode(q.input()).map_err(|_| MALFORMED)?;
    let mut yes = Yes::default();
    match wish {
        Wish::Begin { owner, terms } => {
            if !says(q, &owner) {
                return Err(NOT_AUTHORIZED);
            }
            let (at, None) = q.own::<Job>(JOB)? else { return Err(MALFORMED) };
            let amount = some(&terms.amount)?;
            some(&terms.least)?;
            some(&terms.least_bond)?;
            if terms.sell == terms.want || q.at_ms >= terms.offers_end_ms || terms.offers_end_ms >= terms.open_end_ms || terms.turn_ms == 0 {
                return Err(MALFORMED);
            }
            yes.want(terms.sell, amount);
            yes.put(at, &Job { done: None, owner, terms, offers: Vec::new() });
        }
        Wish::Offer { stake: bond, solver, commit_hash } => {
            if !says(q, &solver) {
                return Err(NOT_AUTHORIZED);
            }
            let (at, mut job) = standing(q)?;
            if q.at_ms >= job.terms.offers_end_ms {
                return Err(BAD_PHASE);
            }
            if some(&bond)? < job.terms.least_bond.low() {
                return Err(SMALL_BOND);
            }
            if job.offers.iter().any(|o| o.solver == solver) {
                return Err(ALREADY_OFFERED);
            }
            if job.offers.len() >= MAX_OFFERS {
                let least = (0..job.offers.len()).min_by_key(|i| job.offers[*i].bond.low()).ok_or(FULL)?;
                if job.offers[least].bond.low() >= bond.low() {
                    return Err(FULL);
                }
                let gone = job.offers.remove(least);
                yes.give(q.mine(&job.terms.bond_of)?, gone.bond.low(), Goes::One { id: gone.solver });
            }
            yes.want(job.terms.bond_of, bond.low());
            job.offers.push(Offered { bond, amount: None, solver, commit_hash });
            yes.put(at, &job);
        }
        Wish::Open { salt, amount, solver } => {
            if !says(q, &solver) {
                return Err(NOT_AUTHORIZED);
            }
            let (at, mut job) = standing(q)?;
            if q.at_ms < job.terms.offers_end_ms || q.at_ms >= job.terms.open_end_ms {
                return Err(BAD_PHASE);
            }
            if some(&amount)? < job.terms.least.low() {
                return Err(BELOW_LEAST);
            }
            let offer = job.offers.iter_mut().find(|o| o.solver == solver).ok_or(NO_OFFER)?;
            if offer.amount.is_some() {
                return Err(ALREADY_OFFERED);
            }
            if commitment(&q.me, &solver, amount.low(), &salt) != offer.commit_hash {
                return Err(BAD_COMMITMENT);
            }
            offer.amount = Some(amount);
            yes.put(at, &job);
        }
        Wish::Settle { parts, solver } => {
            if !says(q, &solver) {
                return Err(NOT_AUTHORIZED);
            }
            let (at, mut job) = standing(q)?;
            if job.done.is_some() {
                return Err(ALREADY_DONE);
            }
            let (all, least) = (sums(&job), job.terms.least.low());
            let i = job.offers.iter().position(|o| o.solver == solver).ok_or(NO_OFFER)?;
            if !offers::stands(&all[i], least) || place(&all, i, least) != over(q, &job.terms)? {
                return Err(NOT_YOUR_TURN);
            }
            if parts.len() > MAX_PARTS {
                return Err(MALFORMED);
            }
            let lot = q.mine(&job.terms.sell)?;
            let mut left = job.terms.amount.low();
            for part in &parts {
                let n = some(&part.amount)?;
                left = left.checked_sub(n).ok_or(MALFORMED)?;
                yes.give(lot, n, Goes::One { id: part.to });
            }
            if left > 0 {
                return Err(MALFORMED);
            }
            yes.want(job.terms.want, all[i].amount);
            job.done = Some(solver);
            yes.put(at, &job);
        }
        Wish::End {} => {
            let (at, job) = standing(q)?;
            let (all, least) = (sums(&job), job.terms.least.low());
            let unused = match &job.done {
                Some(by) => place(&all, job.offers.iter().position(|o| o.solver == *by).ok_or(NO_OFFER)?, least),
                // Nobody offered yet, and the owner thought better of it
                None if job.offers.is_empty() && says(q, &job.owner) => 0,
                None => Some(over(q, &job.terms)?).filter(|n| *n >= turns(&all, least)).ok_or(BAD_PHASE)?,
            };
            let mut left: Vec<(u32, u128)> = Vec::new();
            for of in [job.terms.sell, job.terms.want, job.terms.bond_of] {
                // Whoever ends it has to name all three, or what they left out would lie for good in a thing that is over
                let row = q.mine(&of)?;
                if left.iter().all(|(at, _)| *at != row) {
                    left.push((row, q.rows[row as usize].amount.low()));
                }
            }
            for (i, o) in job.offers.iter().enumerate() {
                let back = o.bond.low() - lost(&all, i, least, unused);
                if back > 0 {
                    let row = q.mine(&job.terms.bond_of)?;
                    let there = left.iter_mut().find(|(at, _)| *at == row).ok_or(MALFORMED)?;
                    there.1 = there.1.checked_sub(back).ok_or(MALFORMED)?;
                    yes.give(row, back, Goes::One { id: o.solver });
                }
            }
            // All else is the owner's, so nothing is left in a thing that is over
            for (row, n) in left {
                yes.give(row, n, Goes::One { id: job.owner });
            }
            yes.drop(at);
            yes.over = true;
        }
    }
    Ok(yes)
}
