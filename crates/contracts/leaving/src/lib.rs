//! How what several have put together leaves again, when only so much may leave in a day (Spec 17 §9). Whoever leaves says so, and stands behind all who said so before.
//! One part in `days` leaves each day, by the most that was in there today and in the `days` before. So everybody is through `days` days later at the latest,
//! whatever others do. What is proved about it stands in `proof/`.
#![no_std]
extern crate alloc;
use alloc::vec::Vec;

/// The most days that somebody can be made to wait.
pub const MAX_DAYS: u64 = 30;

/// One asset, and who waits for it. A place in the queue is a number: how much had been announced when its owner stood in it, their own included.
pub struct Queue {
    /// All that was ever announced, and how much of that is through: whoever's place isn't above it can have theirs.
    pub announced: u128,
    pub through: u128,
    /// All that is in there, but for what is through.
    pub within: u64,
    /// How much of today's part nobody has taken yet.
    pub left: u64,
    pub day: u64,
    /// The most that was in there on each of the last days. A day's place is its number modulo how many there are, one more than the days that somebody can wait.
    pub most: Vec<u64>,
}

/// One part in so many, rounded up.
pub fn part(n: u64, of: u64) -> u64 {
    if n % of == 0 { n / of } else { n / of + 1 }
}
fn highest(most: &Vec<u64>) -> u64 {
    let (mut top, mut i) = (0, 0);
    while i < most.len() {
        if most[i] > top { top = most[i] }
        i += 1
    }
    top
}
/// Nobody waits, and it was no more on any day before.
fn quiet(len: u64, day: u64, within: u64, announced: u128) -> Queue {
    let (mut most, mut i) = (Vec::new(), 0);
    while i < len { most.push(within); i += 1 }
    Queue { announced, through: announced, within, left: part(within, len - 1), day, most }
}
pub fn begin(days: u64, day: u64, within: u64) -> Option<Queue> {
    if days == 0 || days > MAX_DAYS { return None }
    Some(quiet(days + 1, day, within, 0))
}
fn waits(q: &Queue) -> u64 {
    (q.announced - q.through) as u64
}
fn next_day(q: Queue) -> Queue {
    let (day, len, wait) = (q.day + 1, q.most.len() as u64, waits(&q));
    let mut most = q.most;
    most[(day % len) as usize] = q.within;
    let part = part(highest(&most), len - 1);
    let goes = if wait < part { wait } else { part };
    Queue { announced: q.announced, through: q.through + goes as u128, within: q.within - goes, left: part - goes, day, most }
}
fn forward(q: Queue, day: u64) -> Queue {
    let mut q = q;
    while q.day < day { q = next_day(q) }
    q
}
/// What it is on that day, if nobody did anything since. A day before the last one counts as that one, so nobody's slow clock gives a second part.
pub fn on(q: Queue, day: u64) -> Queue {
    let len = q.most.len() as u64;
    if day <= q.day { return q }
    if day - q.day >= len { quiet(len, day, q.within - waits(&q), q.announced) } else { forward(q, day) }
}
/// Somebody puts so much in.
pub fn bring(q: Queue, n: u64) -> Option<Queue> {
    if n > u64::MAX - q.within { return None }
    let (within, at) = (q.within + n, (q.day % q.most.len() as u64) as usize);
    let mut most = q.most;
    if most[at] < within { most[at] = within }
    Some(Queue { announced: q.announced, through: q.through, within, left: q.left, day: q.day, most })
}
/// So much goes out by another way, such as a trade. Never what somebody waits for.
pub fn take(q: Queue, n: u64) -> Option<Queue> {
    if n > q.within - waits(&q) { return None }
    Some(Queue { announced: q.announced, through: q.through, within: q.within - n, left: q.left, day: q.day, most: q.most })
}
/// Somebody wants so much out, and gets their place.
pub fn announce(q: Queue, n: u64) -> Option<(Queue, u128)> {
    if n > q.within - waits(&q) || n as u128 > u128::MAX - q.announced { return None }
    let (goes, place) = (if n < q.left { n } else { q.left }, q.announced + n as u128);
    Some((Queue { announced: place, through: q.through + goes as u128, within: q.within - goes, left: q.left - goes, day: q.day, most: q.most }, place))
}

/// Shares that somebody has laid down to have a say, and from when on they count.
#[derive(Clone, Copy)]
pub struct Kept { pub amount: u64, pub from: u64 }
/// Whether these may stop it: every one of them counts by now, and together they are at least one part in so many of all shares.
pub fn may_stop(kept: &[Kept], at: u64, shares: u64, one_in: u64) -> bool {
    let (mut sum, mut i) = (0u128, 0);
    while i < kept.len() {
        if kept[i].from > at { return false }
        sum += kept[i].amount as u128;
        i += 1
    }
    one_in > 0 && shares > 0 && sum >= part(shares, one_in) as u128
}

#[cfg(test)]
mod tests {
    use super::*;
    extern crate std;
    #[test]
    fn everybody_is_through_in_time() {
        // Sums that come and go on random days. Whoever stands in the queue is through `days` days later
        let mut seed = 7u64;
        let mut next = |n: u64| { seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); (seed >> 33) % n };
        for days in [1, 3, 10, MAX_DAYS] {
            let mut q = begin(days, 5, 10_000).unwrap();
            let mut places = std::vec::Vec::new();
            for _ in 0..3_000 {
                let day = q.day + if next(3) == 0 { next(4) } else if next(50) == 0 { next(60) } else { 0 };
                let free = q.within - waits(&q);
                q = match next(3) {
                    0 => bring(on(q, day), next(5_000)).unwrap(),
                    1 => take(on(q, day), next(free + 1)).unwrap(),
                    _ => { let (q, place) = announce(on(q, day), next(free + 1)).unwrap(); places.push((q.day, place)); q }
                };
                assert!(places.iter().all(|(since, place)| q.day < since + days || *place <= q.through));
            }
        }
    }
    #[test]
    fn a_tenth_a_day() {
        let q = begin(10, 0, 1_000).unwrap();
        let (q, first) = announce(q, 250).unwrap();
        let (q, second) = announce(q, 750).unwrap();
        assert!(announce(on(Queue { most: q.most.clone(), ..q }, 0), 1).is_none());
        let then = |day| on(Queue { most: q.most.clone(), ..q }, day);
        assert_eq!((0..11).map(|d| then(d).through).collect::<std::vec::Vec<_>>(), [100, 200, 300, 400, 500, 600, 700, 800, 900, 1_000, 1_000]);
        assert!(then(1).through < first && then(2).through >= first && then(9).through >= second);
    }
    #[test]
    fn who_may_stop_it() {
        let k = |amount, from| Kept { amount, from };
        assert!(may_stop(&[k(60, 5), k(40, 9)], 9, 1_000, 10));
        assert!(!may_stop(&[k(60, 5), k(40, 9)], 8, 1_000, 10) && !may_stop(&[k(99, 0)], 9, 1_000, 10) && !may_stop(&[], 9, 0, 10));
    }
}
