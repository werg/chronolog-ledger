//! The base of a fund that many pay into and others trade for (README.md): purses, price lists, mandates with a loss limit, pledges and spending by plan. No contract
//! uses it yet. Somebody's own terms propose a step, and nothing is known of them. It passes only if one share isn't worth less afterwards.
#![no_std]
extern crate alloc;
use alloc::vec::Vec;

/// How much the pool has of each asset, and how many shares are out. `lost`: how far a mandate is below the most it was ever worth. Elsewhere 0.
pub struct Pool { pub has: Vec<u64>, pub shares: u64, pub lost: u64 }
/// What "worth less" means. `Each`: of every asset there is no less for a share, for a purse or a fund.
/// `List`: what one of each asset counts. `Product`: a market maker in two assets.
/// `Mandate`: a strategy trades with a fund's money. It has a pool of its own, whose shares belong to the fund, and its terms are the strategy. Its list says what one of
/// each approved asset counts, and its number how far a share may ever be below the most it was worth. If the list counts only ku, no price is needed from anybody.
pub enum Kind { Each, List(Vec<u64>), Product, Mandate(Vec<u64>, u64) }
/// What somebody brings, the shares they give back, and what they'd like. `kind` and `n` mean what the terms say they mean.
/// If `days` isn't 0, what they bring of asset `pledge` is a pledge: it's the pool's, and until then they alone may have it again for `back` of the first asset.
/// That is an account under `terms`. The pool isn't asked when they take it, and is told later (`settle`).
pub struct Ask { pub signer: usize, pub puts: Vec<u64>, pub burns: u64, pub kind: u64, pub n: u64, pub pledge: usize, pub back: u64, pub days: u64 }
/// What they get, what the pool's keeper gets, and new shares for them.
pub struct Answer { pub gets: Vec<u64>, pub keeper: Vec<u64>, pub shares: u64 }
/// Anybody's terms.
pub trait Terms { fn answer(&self, pool: &Pool, ask: &Ask) -> Option<Answer>; }

const HALF: u128 = 1 << 64;
/// `a * m` for up to 192 bits: the upper part, and the lower 64 bits.
fn wide(a: u128, m: u64) -> (u128, u128) {
    let low = (a % HALF) * m as u128;
    ((a / HALF) * m as u128 + low / HALF, low % HALF)
}
fn at_most(a: u128, m: u64, b: u128, n: u64) -> bool {
    let (x, y) = (wide(a, m), wide(b, n));
    x.0 < y.0 || (x.0 == y.0 && x.1 <= y.1)
}
fn worth(list: &[u64], has: &[u64]) -> Option<u128> {
    if list.len() != has.len() { return None }
    let (mut sum, mut i) = (0u128, 0);
    while i < has.len() {
        let one = list[i] as u128 * has[i] as u128;
        if one > u128::MAX - sum { return None }
        sum += one; i += 1
    }
    Some(sum)
}
/// Of each single asset there is no less for a share.
fn all_parts(a: &Pool, b: &Pool) -> bool {
    if a.has.len() != b.has.len() { return false }
    let mut i = 0;
    while i < a.has.len() {
        if b.shares as u128 * a.has[i] as u128 > a.shares as u128 * b.has[i] as u128 { return false }
        i += 1
    }
    true
}
pub fn fair(kind: &Kind, a: &Pool, b: &Pool) -> bool {
    if a.shares == 0 || all_parts(a, b) { return true }
    match kind {
        Kind::Each | Kind::Mandate(..) => false,
        Kind::List(list) => match worth(list, &a.has) { None => false, Some(x) => match worth(list, &b.has) { None => false, Some(y) => at_most(x, b.shares, y, a.shares) } },
        Kind::Product => a.shares == b.shares && a.has.len() == 2 && b.has.len() == 2
            && a.has[0] as u128 * a.has[1] as u128 <= b.has[0] as u128 * b.has[1] as u128,
    }
}
/// `b` may be shorter. What is missing counts 0.
fn add(a: &[u64], b: &[u64]) -> Option<Vec<u64>> {
    if b.len() > a.len() { return None }
    let (mut out, mut i) = (Vec::new(), 0);
    while i < a.len() {
        let more = if i < b.len() { b[i] } else { 0 };
        if more > u64::MAX - a[i] { return None }
        out.push(a[i] + more); i += 1
    }
    Some(out)
}
fn after(has: &[u64], puts: &[u64], gets: &[u64], keeper: &[u64]) -> Option<Vec<u64>> {
    if puts.len() != has.len() || gets.len() != has.len() || keeper.len() != has.len() { return None }
    let (mut out, mut i) = (Vec::new(), 0);
    while i < has.len() {
        let (more, less) = (has[i] as u128 + puts[i] as u128, gets[i] as u128 + keeper[i] as u128);
        if less > more || more - less > u64::MAX as u128 { return None }
        out.push((more - less) as u64); i += 1
    }
    Some(out)
}
/// A pledge counts by the list exactly what it's bought back for. So a share is worth the same whether the pool has been told of it yet or not.
fn covered(kind: &Kind, ask: &Ask) -> bool {
    if ask.days == 0 { return true }
    match kind {
        Kind::List(list) => ask.pledge != 0 && ask.pledge < ask.puts.len() && ask.pledge < list.len()
            && list[ask.pledge] as u128 * ask.puts[ask.pledge] as u128 == list[0] as u128 * ask.back as u128,
        _ => false,
    }
}
/// Opening a mandate: with ku, and a share for each. The strategy isn't asked.
pub fn open(puts: Vec<u64>) -> Option<Pool> {
    if puts.len() == 0 || puts[0] == 0 { return None }
    let shares = puts[0];
    Some(Pool { has: puts, shares, lost: 0 })
}
/// A trade by a mandate. It gives out no shares. What it's worth less is written down, and what it's worth more makes up for that.
fn traded(list: &[u64], risk: u64, a: &Pool, mut b: Pool) -> Option<Pool> {
    if a.shares != b.shares { return None }
    match worth(list, &a.has) { None => None, Some(x) => match worth(list, &b.has) { None => None, Some(y) => {
        if x > u128::MAX - b.lost as u128 { return None }
        let most = x + b.lost as u128;
        let lost = if most > y { most - y } else { 0 };
        if lost > u64::MAX as u128 || lost > risk as u128 * b.shares as u128 { return None }
        b.lost = lost as u64;
        Some(b)
    } } }
}
/// `until`: from that day on the terms aren't asked any more, only what needs no terms.
pub fn step<T: Terms>(kind: &Kind, until: u64, day: u64, terms: &T, pool: Pool, ask: &Ask) -> Option<(Pool, Answer)> {
    if day >= until || !covered(kind, ask) { return None }
    match terms.answer(&pool, ask) {
        None => None,
        Some(answer) => {
            if ask.burns > pool.shares || answer.shares > u64::MAX - (pool.shares - ask.burns) { return None }
            let shares = pool.shares - ask.burns + answer.shares;
            match after(&pool.has, &ask.puts, &answer.gets, &answer.keeper) {
                None => None,
                Some(has) => {
                    let next = Pool { has, shares, lost: pool.lost };
                    if let Kind::Mandate(list, risk) = kind { return match traded(list, *risk, &pool, next) { None => None, Some(next) => Some((next, answer)) } }
                    if fair(kind, &pool, &next) { Some((next, answer)) } else { None }
                }
            }
        }
    }
}
/// The way out. No terms are asked. The part of everything, rounded down.
pub fn leave(pool: Pool, m: u64) -> Option<(Pool, Vec<u64>)> {
    if m > pool.shares || pool.shares == 0 { return None }
    let (mut left, mut out, mut i) = (Vec::new(), Vec::new(), 0);
    while i < pool.has.len() {
        let part = (m as u128 * pool.has[i] as u128 / pool.shares as u128) as u64;
        left.push(pool.has[i] - part); out.push(part); i += 1
    }
    let gone = (m as u128 * pool.lost as u128 / pool.shares as u128) as u64;
    Some((Pool { has: left, shares: pool.shares - m, lost: pool.lost - gone }, out))
}
/// The other way out, for a price list: with the first asset alone, as far as there is enough. For a pool whose pledges are still out.
pub fn leave_with_cash(kind: &Kind, pool: Pool, m: u64) -> Option<(Pool, u64)> {
    if m == 0 || m > pool.shares || pool.has.len() == 0 { return None }
    match kind {
        Kind::List(list) => match worth(list, &pool.has) {
            None => None,
            Some(all) => {
                if list[0] == 0 || all > u128::MAX / m as u128 { return None }
                let c = m as u128 * all / (pool.shares as u128 * list[0] as u128);
                if c > pool.has[0] as u128 { return None }
                let mut has = pool.has; has[0] -= c as u64;
                Some((Pool { has, shares: pool.shares - m, lost: pool.lost }, c as u64))
            }
        },
        _ => None,
    }
}
/// A pledge went home: `k` of it went out and `q` of the first asset came in. No terms are asked, and anybody may tell it.
pub fn settle(kind: &Kind, pool: Pool, pledge: usize, k: u64, q: u64) -> Option<Pool> {
    if pledge == 0 || pledge >= pool.has.len() || k > pool.has[pledge] || q > u64::MAX - pool.has[0] { return None }
    match kind {
        Kind::List(list) => {
            if pledge >= list.len() || list[pledge] as u128 * k as u128 > list[0] as u128 * q as u128 { return None }
            let mut has = pool.has; has[pledge] -= k; has[0] += q;
            Some(Pool { has, shares: pool.shares, lost: pool.lost })
        }
        _ => None,
    }
}
/// The list of a fund begins with the assets of its mandates, in the same order.
/// The end of a mandate: the fund gives back its shares of it, number `at` among its assets, and gets their part of everything, sold or not. Nobody's leave is asked.
pub fn close(fund: Pool, mandate: Pool, at: usize) -> Option<(Pool, Pool)> {
    if at >= fund.has.len() { return None }
    let n = fund.has[at];
    let (mut has, shares, lost) = (fund.has, fund.shares, fund.lost);
    has[at] = 0;
    match leave(mandate, n) {
        None => None,
        Some((left, out)) => match add(&has, &out) { None => None, Some(has) => Some((Pool { has, shares, lost }, left)) },
    }
}
/// Losing: only what was announced, `notice` days before, and with more than `percent` of a hundred shares for it.
pub struct Rules { pub notice: u64, pub percent: u64 }
/// Known `since` that day: what goes out, and what comes in for it. For a trip that's nothing, and for a round of trading it's the shares of the mandates.
pub struct Plan { pub since: u64, pub out: Vec<u64>, pub into: Vec<u64> }
/// `yes`: the shares whose owners have bound them to this plan. The contract counts those accounts.
pub fn spend(rules: &Rules, day: u64, yes: u64, pool: Pool, plan: &Plan) -> Option<Pool> {
    if day < plan.since || day - plan.since < rules.notice || pool.shares as u128 * rules.percent as u128 >= 100 * yes as u128 { return None }
    if plan.out.len() != pool.has.len() { return None }
    let (mut left, mut i) = (Vec::new(), 0);
    while i < pool.has.len() { if plan.out[i] > pool.has[i] { return None } left.push(pool.has[i] - plan.out[i]); i += 1 }
    match add(&left, &plan.into) { None => None, Some(has) => Some(Pool { has, shares: pool.shares, lost: pool.lost }) }
}
