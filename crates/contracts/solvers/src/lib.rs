//! Solver auction for arbitrary asset swaps (`offers` has the proved arithmetic).
//! Once ended, the job drops its state and writes a closed marker (no kernel `over` flag, Spec 04 §6).
use contract::{choice, prefixed, record, yes, Amount, To, Id, Look, Mine, Needs, No, Question, State, Word, WordExt, MALFORMED};
use offers::{lost, place, turns};

pub const MAX_OFFERS: usize = 12;
pub const MAX_PARTS: usize = 8;
const OFFER_TAG: &str = "chronolog-ledger/offer/v1";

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
    Offered {
        bond: Amount = "bond",
        amount: Option<Amount> = "amount",
        solver: Id = "solver",
        commit_hash: Id = "commitHash" as "The seal on the offer",
    }
}
record! {
    Terms {
        sell: Id = "sell" as "The asset that is given" (asset),
        want: Id = "want" as "The asset that is wanted" (asset),
        least: Amount = "least" as "At least so much of it" (sum "want"),
        amount: Amount = "amount" as "How much is given" (sum "sell"),
        bond_of: Id = "bondOf" as "The asset of the bonds" (asset),
        turn_ms: u64 = "turnMs" as "How long each winner has to deliver" (span),
        least_bond: Amount = "leastBond" as "The least bond" (sum "bondOf"),
        open_end_ms: u64 = "openEndMs" as "Offers are opened until" (time),
        offers_end_ms: u64 = "offersEndMs" as "Offers are taken until" (time),
    }
}
record! {
    Job {
        done: Option<Id> = "done" as "Who delivered",
        owner: Id = "owner",
        terms: Terms = "terms",
        offers: Vec<Offered> = "offers",
    }
}
record! { Part { to: Id = "to", amount: Amount = "amount" (sum "job:terms.sell"), } }

record! {
    /// What one begins with, and so what its id stands for.
    Opening { owner: Id = "owner" as "Whose order it is", terms: Terms = "terms", }
}
choice! { Wish {
    Offer = "offer" as "Make a sealed offer, with a bond" { stake: Amount = "stake" as "The bond, which is lost if the winner does not deliver" (sum "job:terms.bondOf"), solver: Id = "solver" as "Who offers", commit_hash: Id = "commitHash" as "The seal on the offer" },
    Open = "open" as "Open a sealed offer" { salt: Id = "salt", amount: Amount = "amount" as "So much is offered" (sum "job:terms.want"), solver: Id = "solver" as "Who offered" },
    Settle = "settle" as "Deliver what was offered and take what is given" { parts: Vec<Part> = "parts" as "Where it goes", solver: Id = "solver" as "Who offered" },
    End = "end" as "End it and give back what is left" {},
} }

fn commitment(job: &Id, solver: &Id, amount: u128, salt: &Id) -> Id {
    prefixed(OFFER_TAG, &[&job[..], solver, &amount.to_be_bytes(), salt].concat())
}
fn some(n: &Amount) -> Result<u128, No> {
    Some(n).filter(|n| n.is_u128() && n.low() > 0).map(|n| n.low()).ok_or(MALFORMED)
}
fn sums(job: &Job) -> Vec<offers::Offer> {
    job.offers.iter().map(|o| offers::Offer { amount: o.amount.map_or(0, |n| n.low()), bond: o.bond.low(), opened: o.amount.is_some() }).collect()
}
fn standing(state: &State) -> Result<Job, No> {
    state.get::<Job>(JOB)?.ok_or(NO_JOB)
}
fn over(q: &Question, terms: &Terms) -> Result<usize, No> {
    let since = q.at_ms.checked_sub(terms.open_end_ms).ok_or(BAD_PHASE)?;
    Ok(usize::try_from(since / terms.turn_ms.max(1)).unwrap_or(usize::MAX))
}

contract::rows! { ROWS;
    JOB = "job": Job,
    CLOSED = "closed": bool as "It has ended",
}
contract::program! { needs, begin, run, first: Opening, input: Wish, rows: ROWS }
fn needs(first: Option<&[u8]>, input: Option<&[u8]>) -> Needs {
    Needs::of(650, first, input)
}
fn begin(Opening { owner, terms }: Opening, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let mut said = yes();
    let amount = some(&terms.amount)?;
    some(&terms.least)?;
    some(&terms.least_bond)?;
    if terms.sell == terms.want || q.at_ms >= terms.offers_end_ms || terms.offers_end_ms >= terms.open_end_ms || terms.turn_ms == 0 {
        return Err(MALFORMED);
    }
    said.want(mine.me, terms.sell, amount);
    state.set(JOB, &Job { done: None, owner, terms, offers: Vec::new() })?;
    Ok(said)
}
fn run(wish: Wish, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    if state.has(CLOSED) {
        return Err(ALREADY_DONE);
    }
    let mut said = yes();
    match wish {
        Wish::Offer { stake: bond, solver, commit_hash } => {
            if !q.speaks(&solver, mine, &mut said) { return Err(NOT_AUTHORIZED); }
            let mut job = standing(state)?;
            if q.at_ms >= job.terms.offers_end_ms { return Err(BAD_PHASE); }
            if some(&bond)? < job.terms.least_bond.low() { return Err(SMALL_BOND); }
            if job.offers.iter().any(|o| o.solver == solver) { return Err(ALREADY_OFFERED); }
            if job.offers.len() >= MAX_OFFERS {
                let least = (0..job.offers.len()).min_by_key(|i| job.offers[*i].bond.low()).ok_or(FULL)?;
                if job.offers[least].bond.low() >= bond.low() { return Err(FULL); }
                let gone = job.offers.remove(least);
                said.pays_out(q.mine(&mine.me, &job.terms.bond_of)?, gone.bond.low(), To::Account { owner: gone.solver });
            }
            said.want(mine.me, job.terms.bond_of, bond.low());
            job.offers.push(Offered { bond, amount: None, solver, commit_hash });
            state.set(JOB, &job)?;
        }
        Wish::Open { salt, amount, solver } => {
            if !q.speaks(&solver, mine, &mut said) { return Err(NOT_AUTHORIZED); }
            let mut job = standing(state)?;
            if q.at_ms < job.terms.offers_end_ms || q.at_ms >= job.terms.open_end_ms { return Err(BAD_PHASE); }
            if some(&amount)? < job.terms.least.low() { return Err(BELOW_LEAST); }
            let offer = job.offers.iter_mut().find(|o| o.solver == solver).ok_or(NO_OFFER)?;
            if offer.amount.is_some() { return Err(ALREADY_OFFERED); }
            if commitment(&mine.me, &solver, amount.low(), &salt) != offer.commit_hash { return Err(BAD_COMMITMENT); }
            offer.amount = Some(amount);
            state.set(JOB, &job)?;
        }
        Wish::Settle { parts, solver } => {
            if !q.speaks(&solver, mine, &mut said) { return Err(NOT_AUTHORIZED); }
            let mut job = standing(state)?;
            if job.done.is_some() { return Err(ALREADY_DONE); }
            let (all, least) = (sums(&job), job.terms.least.low());
            let i = job.offers.iter().position(|o| o.solver == solver).ok_or(NO_OFFER)?;
            if !offers::stands(&all[i], least) || place(&all, i, least) != over(q, &job.terms)? {
                return Err(NOT_YOUR_TURN);
            }
            if parts.len() > MAX_PARTS { return Err(MALFORMED); }
            let lot = q.mine(&mine.me, &job.terms.sell)?;
            let mut left = job.terms.amount.low();
            for part in &parts {
                let n = some(&part.amount)?;
                left = left.checked_sub(n).ok_or(MALFORMED)?;
                said.spends(lot, n, To::Account { owner: part.to });
            }
            if left > 0 { return Err(MALFORMED); }
            said.want(mine.me, job.terms.want, all[i].amount);
            job.done = Some(solver);
            state.set(JOB, &job)?;
        }
        Wish::End {} => {
            let job = standing(state)?;
            let (all, least) = (sums(&job), job.terms.least.low());
            let unused = match &job.done {
                Some(by) => place(&all, job.offers.iter().position(|o| o.solver == *by).ok_or(NO_OFFER)?, least),
                None => match over(q, &job.terms) {
                    Ok(n) if n >= turns(&all, least) => n,
                    _ if job.offers.is_empty() && q.speaks(&job.owner, mine, &mut said) => 0,
                    _ => return Err(BAD_PHASE),
                },
            };
            // What it has taken in and not let out: the lot or what was paid for it, and the bonds
            let lot = match &job.done {
                None => (job.terms.sell, job.terms.amount.low()),
                Some(by) => (job.terms.want, job.offers.iter().find(|o| o.solver == *by).and_then(|o| o.amount).ok_or(MALFORMED)?.low()),
            };
            let bonds = job.offers.iter().try_fold(0u128, |sum, o| sum.checked_add(o.bond.low())).ok_or(MALFORMED)?;
            let mut left: Vec<(Id, u128)> = vec![lot];
            match left.iter_mut().find(|(of, _)| *of == job.terms.bond_of) {
                Some((_, n)) => *n = n.checked_add(bonds).ok_or(MALFORMED)?,
                None => left.push((job.terms.bond_of, bonds)),
            }
            for (i, o) in job.offers.iter().enumerate() {
                let back = o.bond.low() - lost(&all, i, least, unused);
                if back > 0 {
                    let there = left.iter_mut().find(|(of, _)| *of == job.terms.bond_of).ok_or(MALFORMED)?;
                    there.1 = there.1.checked_sub(back).ok_or(MALFORMED)?;
                    said.pays_out(q.mine(&mine.me, &job.terms.bond_of)?, back, To::Account { owner: o.solver });
                }
            }
            for (of, n) in left {
                if n > 0 {
                    said.pays_out(q.mine(&mine.me, &of)?, n, To::Account { owner: job.owner });
                }
            }
            state.drop(JOB);
            state.set(CLOSED, &true)?;
        }
    }
    Ok(said)
}
