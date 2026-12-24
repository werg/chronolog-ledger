//! The base of every bridge: which state of another ledger counts, and when a vault is closed. Nothing here knows what a ledger is; times are what
//! ledgers say of themselves, in ms. `proof/PassageProof.lean` proves its laws about this very source.
#![no_std]

/// Whether a state through `t` counts. `base`: the last one of the committee before the one that is believed now, which `same` says this is. So nothing else
/// that an earlier committee ever signed counts, even with its keys leaked.
pub fn counts(base: Option<u64>, t: u64, same: bool, signed: bool) -> bool {
    match base {
        None => signed,
        Some(b) => same || signed && b < t,
    }
}

/// What a vault knows of the time over there: the latest state it was shown, and since when it is closing.
pub struct Clock {
    pub latest: Option<u64>,
    pub closing: Option<u64>,
}
/// Whether it closed: nobody showed a state from after closing began for as long as they had.
pub fn is_closed(c: &Clock, wait: u64, now: u64) -> bool {
    match c.closing {
        None => false,
        Some(since) => since <= now && wait <= now - since,
    }
}
/// It is shown a state through `t`, and keeps the latest. One from after closing began shows that the other ledger is alive, and opens it again. None: too
/// late, or from the future, which no true one is.
pub fn show(c: Clock, wait: u64, now: u64, t: u64) -> Option<Clock> {
    if now < t || is_closed(&c, wait, now) {
        return None;
    }
    let latest = match c.latest {
        Some(l) if t < l => l,
        _ => t,
    };
    let closing = match c.closing {
        Some(since) if t < since => Some(since),
        _ => None,
    };
    Some(Clock { latest: Some(latest), closing })
}
/// Whether `n` more fit where at most `limit` may be.
pub fn fits(limit: u128, has: u128, n: u128) -> bool {
    n > 0 && has <= limit && n <= limit - has
}
