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

/// Whether an open waiting word still holds at `at_ms`.
pub fn word_holds(at_ms: u64, until_ms: u64, body_matches: bool) -> bool {
    at_ms < until_ms && body_matches
}

/// Whether a direct voice is present for a member (direct signer, approval statement, open word, or bearer key-asset show).
pub fn direct_voice(is_signer: bool, has_statement: bool, in_word: bool, has_bearer: bool) -> bool {
    is_signer || has_statement || in_word || has_bearer
}

/// Group decision status: `0` = not decided, `1` = decided directly (no upstream reliance), `2` = decided with upstream contract reliance.
pub fn decide_group(weights: &[u64], direct: &[bool], combined: &[bool], threshold: u64) -> u8 {
    if decided(weights, direct, threshold) {
        1
    } else if decided(weights, combined, threshold) {
        2
    } else {
        0
    }
}

/// Whether a right's active time window `[from_ms, until_ms)` contains `at_ms`.
pub fn right_window_active(from_ms: u64, has_until: bool, until_ms: u64, at_ms: u64) -> bool {
    if at_ms < from_ms {
        return false;
    }
    if has_until && until_ms <= at_ms {
        return false;
    }
    true
}

/// Whether a `terms` reservation satisfies a right's `holds` time bound at `now`.
pub fn reserves_window_ok(now: u64, max_ms: u64, is_at: bool, until_ms: u64, from_ms: u64) -> bool {
    if from_ms > now {
        return false;
    }
    if is_at {
        let cap = if u64::MAX - now < max_ms { u64::MAX } else { now + max_ms };
        until_ms <= cap
    } else {
        until_ms <= max_ms
    }
}

/// Which wish an `account` contract was asked to carry out.
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum WishKind {
    Act,
    Take,
    Pass,
    End,
    Join,
    Change,
    Propose,
    Stop,
    Finish,
    Say,
    Unsay,
}

/// What the account's wish-dispatch gate permits for a single ask.
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct DispatchDecision {
    pub allowed: bool,
    pub agrees_deal: bool,
    pub emits_wish_gives: bool,
    pub drops_word: bool,
    pub drops_all_words: bool,
}

/// Pure authorization and spend-emission gate for `crates/contracts/account`.
/// Proved in `RightsProof.lean` so that:
/// - `Act` emits outgoing gives and drops its open word iff `own_ok` holds (closing `Obeys` for `Wish::Act`);
/// - Only `Act` (under `own_ok`) or `Take` (under `right_ok`) may ever emit outgoing gives;
/// - Helpers alone can only `Propose` or `Stop` and never agree to a deal or emit gives;
/// - `Change` enforces the timelock (`wait_ms == 0 || helpers_ok`) alongside `own_ok`, and drops its open word
///   and every open word of the account iff allowed;
/// - `Finish` installs pending rules when `pending_ready` holds and drops every open word of the account iff allowed.
pub fn dispatch_wish(
    kind: WishKind,
    own_direct: bool,
    own_ok: bool,
    helpers_direct: bool,
    helpers_ok: bool,
    wait_ms: u64,
    pending_ready: bool,
    right_ok: bool,
    say_ok: bool,
) -> DispatchDecision {
    match kind {
        WishKind::Act => DispatchDecision {
            allowed: own_ok,
            agrees_deal: own_ok,
            emits_wish_gives: own_ok,
            drops_word: own_ok,
            drops_all_words: false,
        },
        WishKind::Take => DispatchDecision {
            allowed: right_ok,
            agrees_deal: false,
            emits_wish_gives: right_ok,
            drops_word: false,
            drops_all_words: false,
        },
        WishKind::Pass | WishKind::End => DispatchDecision {
            allowed: right_ok,
            agrees_deal: false,
            emits_wish_gives: false,
            drops_word: false,
            drops_all_words: false,
        },
        WishKind::Join => DispatchDecision {
            allowed: own_ok,
            agrees_deal: own_ok,
            emits_wish_gives: false,
            drops_word: false,
            drops_all_words: false,
        },
        WishKind::Change => {
            let ok = own_ok && (wait_ms == 0 || helpers_ok);
            DispatchDecision {
                allowed: ok,
                agrees_deal: ok,
                emits_wish_gives: false,
                drops_word: ok,
                drops_all_words: ok,
            }
        }
        WishKind::Propose | WishKind::Stop => {
            if own_direct {
                DispatchDecision { allowed: true, agrees_deal: true, emits_wish_gives: false, drops_word: false, drops_all_words: false }
            } else if helpers_direct {
                DispatchDecision { allowed: true, agrees_deal: false, emits_wish_gives: false, drops_word: false, drops_all_words: false }
            } else if own_ok {
                DispatchDecision { allowed: true, agrees_deal: true, emits_wish_gives: false, drops_word: false, drops_all_words: false }
            } else if helpers_ok {
                DispatchDecision { allowed: true, agrees_deal: false, emits_wish_gives: false, drops_word: false, drops_all_words: false }
            } else {
                DispatchDecision { allowed: false, agrees_deal: false, emits_wish_gives: false, drops_word: false, drops_all_words: false }
            }
        }
        WishKind::Finish => DispatchDecision {
            allowed: pending_ready,
            agrees_deal: own_direct,
            emits_wish_gives: false,
            drops_word: false,
            drops_all_words: pending_ready,
        },
        WishKind::Say | WishKind::Unsay => DispatchDecision {
            allowed: say_ok,
            agrees_deal: own_direct,
            emits_wish_gives: false,
            drops_word: false,
            drops_all_words: false,
        },
    }
}
