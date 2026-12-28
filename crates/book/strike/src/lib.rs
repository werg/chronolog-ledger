//! What the book reckons when it strikes a deal, by itself: who may take, how much is left, what is due and whether it was paid.
//!
//! `crates/book` calls all of it. Charon and Aeneas turn this very source into Lean, where `proof/` proves that it reckons as `Rows` of the kernel does
//! (`formal/lean/ChronologLedger/Rows.lean`).
#![no_std]
extern crate alloc;
use alloc::vec::Vec;

/// Whether the owner takes freely: either not bound, or the `until` day has been reached.
pub fn owned_by(owner_matches: bool, bound: bool, until_reached: bool) -> bool {
    owner_matches && (!bound || until_reached)
}

/// Whether a take pays for what is asked for whoever gets it: not what goes back to whose it was, nor what is theirs already, by the word of who gives it
/// (`owed`) or by the terms under which it lay (`theirs`). So a payout can't be made to count as the price of something else.
pub fn counts(to_owner: bool, owed: bool, theirs: bool) -> bool {
    !to_owner && !owed && !theirs
}

/// Whether a laid row's terms allow a non-owner take (`Rows.may`).
pub fn lets_take(
    today: u64,
    from: u64,
    until_reached: bool,
    by_matches: bool,
    by_any: bool,
    only_ok: bool,
    back_to_owner: bool,
    lays_new: bool,
) -> bool {
    let by_ok = if by_any { !back_to_owner } else { by_matches };
    !lays_new && by_ok && (only_ok || back_to_owner) && from <= today && !until_reached
}

/// What the owner is due for `n` taken of a row of total `all`, with piece size `per` (`None` = whole row)
/// and minimum price `least` per begun piece (`Rows.price`). Returns `None` on overflow.
pub fn piece_price(all: u128, per: Option<u128>, least: u128, n: u128) -> Option<u128> {
    if n == 0 || least == 0 {
        return Some(0);
    }
    let piece = match per {
        Some(p) => {
            if p == 0 {
                return None;
            }
            p
        }
        None => {
            if all == 0 {
                return None;
            }
            all
        }
    };
    let pieces = 1u128 + (n - 1u128) / piece;
    least.checked_mul(pieces)
}

/// Next period start for a standing-order row after a draw at `now_ms` (`Rows.Standing.after`).
pub fn standing_after(next_ms: u64, period_ms: u64, now_ms: u64) -> u64 {
    let p = if period_ms == 0 { 1u64 } else { period_ms };
    let diff = if now_ms >= next_ms { now_ms - next_ms } else { 0u64 };
    let begun = diff / p;
    let steps = match begun.checked_add(1u64) {
        Some(v) => v,
        None => u64::MAX,
    };
    let span = match p.checked_mul(steps) {
        Some(v) => v,
        None => u64::MAX,
    };
    match next_ms.checked_add(span) {
        Some(v) => v,
        None => u64::MAX,
    }
}

/// Deduct `n` from a row's remaining amount (`Rows.move`). Returns `None` if `n > left`.
pub fn deduct(left: u128, n: u128) -> Option<u128> {
    left.checked_sub(n)
}

/// Account balance settlement (`Touched::left`): `balance - taken_out + paid_in`.
pub fn settle_balance(balance: u128, taken_out: u128, paid_in: u128) -> Option<u128> {
    match balance.checked_sub(taken_out) {
        Some(after) => after.checked_add(paid_in),
        None => None,
    }
}

/// A row that a deal takes from: what is in it, and the most that others may draw from it in this deal (`StandingSpec`).
#[derive(Clone, Copy)]
pub struct Lot {
    pub n: u128,
    pub limit: Option<u128>,
}

/// One take. `allowed`: whoever takes is its owner, or the row's terms let them.
#[derive(Clone, Copy)]
pub struct Move {
    pub row: usize,
    pub n: u128,
    pub own: bool,
    pub to_owner: bool,
    pub allowed: bool,
}

/// What all takes come to, or why the first that doesn't hold doesn't.
pub enum Struck {
    /// What is left in each row, and how much of it others drew for somebody else than its owner.
    Done(Vec<u128>, Vec<u128>),
    NotAllowed,
    TooLittle,
}

/// Whether so much may be drawn under a limit, if there is one.
pub fn within(limit: Option<u128>, drawn: u128) -> bool {
    match limit {
        Some(most) => drawn <= most,
        None => true,
    }
}

/// Carries out all takes in their order (`Rows.moves`).
pub fn strike_moves(lots: &[Lot], moves: &[Move]) -> Struck {
    let mut left = Vec::new();
    let mut used = Vec::new();
    let mut i = 0usize;
    while i < lots.len() {
        left.push(lots[i].n);
        used.push(0u128);
        i += 1;
    }
    let mut j = 0usize;
    while j < moves.len() {
        let m = moves[j];
        if !m.allowed || m.row >= lots.len() {
            return Struck::NotAllowed;
        }
        let limit = lots[m.row].limit;
        let drawn = if m.own || m.to_owner { 0u128 } else { m.n };
        let next = match used[m.row].checked_add(drawn) {
            Some(next) => next,
            // More than there can be of anything, so over any limit too
            None => {
                return match limit {
                    Some(_) => Struck::NotAllowed,
                    None => Struck::TooLittle,
                }
            }
        };
        if !within(limit, next) {
            return Struck::NotAllowed;
        }
        let rem = match deduct(left[m.row], m.n) {
            Some(rem) => rem,
            None => return Struck::TooLittle,
        };
        left[m.row] = rem;
        used[m.row] = next;
        j += 1;
    }
    Struck::Done(left, used)
}

/// One due/paid obligation pair (with `ok == false` representing overflow).
#[derive(Clone, Copy)]
pub struct Obligation {
    pub due_ok: bool,
    pub due: u128,
    pub paid_ok: bool,
    pub paid: u128,
}

/// Check that every obligation is well-formed and covered (`due <= paid`, `Rows.Ok.paid`).
pub fn all_covered(items: &[Obligation]) -> bool {
    let mut i = 0usize;
    while i < items.len() {
        let item = items[i];
        if !item.due_ok {
            return false;
        }
        if item.due > 0u128 {
            if !item.paid_ok || item.paid < item.due {
                return false;
            }
        }
        i += 1;
    }
    true
}
