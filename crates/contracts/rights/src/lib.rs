//! What an account goes by: who has decided, how much a right still lets its holder take, and how much of a sum nobody can have yet. What is proved about these functions stands in `proof/`.
#![no_std]

/// The weight of those who said yes, by their places in both lists.
pub fn weight(weights: &[u64], said: &[bool]) -> u128 {
    let (mut sum, mut i) = (0u128, 0);
    while i < weights.len() && i < said.len() {
        if said[i] { sum += weights[i] as u128 }
        i += 1
    }
    sum
}
/// Nobody decides by a threshold of nothing.
pub fn decided(weights: &[u64], said: &[bool], threshold: u64) -> bool {
    threshold > 0 && weight(weights, said) >= threshold as u128
}

/// How much may be taken in all, at once, and in each period of so many ms. Without a period that is 0. What has no limit has the greatest number.
pub struct Limit { pub total: u128, pub once: u128, pub each: u128, pub period_ms: u64 }
/// What was taken so far: in all, and in the latest period in which something was.
pub struct Used { pub all: u128, pub period: u64, pub latest: u128 }
/// Taking `n` at a time. A time before the latest period counts for that one, so nobody gains by a clock that is slow.
pub fn take(l: &Limit, u: &Used, at_ms: u64, n: u128) -> Option<Used> {
    if n > l.once || n > l.total || u.all > l.total - n { return None }
    let now = if l.period_ms == 0 { 0 } else { at_ms / l.period_ms };
    let (period, latest) = if now > u.period { (now, 0) } else { (u.period, u.latest) };
    if n > l.each || latest > l.each - n { return None }
    Some(Used { all: u.all + n, period, latest: latest + n })
}

/// How much of `total` nobody can have yet at `now`: all of it before the cliff, nothing from the end on, and between them less by as much each ms from the
/// start on. Worked out in two parts, so that it has room for any total.
pub fn unvested(total: u128, start: u64, cliff: u64, end: u64, now: u64) -> u128 {
    if now >= end { return 0 }
    if now < cliff || now <= start { return total }
    let (gone, span) = ((now - start) as u128, (end - start) as u128);
    total - (total / span * gone + total % span * gone / span)
}

/// How much of `total` may return to the canceller when `paid` has already been paid out:
/// never more than what has not been paid, even if a later clock is slower than an earlier claim.
pub fn cancel_rest(total: u128, paid: u128, rest: u128) -> u128 {
    let unpaid = if paid <= total { total - paid } else { 0 };
    if rest < unpaid { rest } else { unpaid }
}

/// Whether a right allows a give: without `buys`, nothing it gives may count as a price (`owed`, reserved aside, or burned).
pub fn may_give(buys: bool, owed: bool, aside: bool, burns: bool) -> bool {
    buys || owed || aside || burns
}

/// A child right may never widen `buys` or keep the same depth as its parent.
pub fn pass_allowed(parent_buys: bool, child_buys: bool, parent_depth: u32, child_depth: u32) -> bool {
    (!child_buys || parent_buys) && child_depth < parent_depth
}
