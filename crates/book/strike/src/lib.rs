//! What the book reckons when it strikes a deal, by itself: how much is left where the deal gives from, what counts as payment and whether all that is due was paid.
//!
//! `crates/book` calls all of it. Charon and Aeneas turn this very source into Lean, where `proof/` proves that it reckons as `Strike` of the kernel does
//! (`formal/lean/ChronologLedger/Strike.lean`).
#![no_std]
extern crate alloc;
use alloc::vec::Vec;

/// Whether a give pays for what is asked for whoever gets it: not what comes out of their own account, nor what is theirs already, by the word of who gives
/// it (`owed`). So a payout can't be made to count as the price of something else.
pub fn counts(to_own: bool, owed: bool) -> bool {
    !to_own && !owed
}

/// Account balance settlement (`Touched::left`): `balance - taken_out + paid_in`.
pub fn settle_balance(balance: u128, taken_out: u128, paid_in: u128) -> Option<u128> {
    match balance.checked_sub(taken_out) {
        Some(after) => after.checked_add(paid_in),
        None => None,
    }
}

/// So much out of the `from`th of those that the deal gives from.
#[derive(Clone, Copy)]
pub struct Move {
    pub from: usize,
    pub n: u128,
}

/// What is left in each once all is given. None: something is given that isn't there.
pub fn strike_moves(lots: &[u128], moves: &[Move]) -> Option<Vec<u128>> {
    let mut left = Vec::new();
    let mut i = 0usize;
    while i < lots.len() {
        left.push(lots[i]);
        i += 1;
    }
    let mut j = 0usize;
    while j < moves.len() {
        let m = moves[j];
        if m.from >= lots.len() {
            return None;
        }
        let rem = match left[m.from].checked_sub(m.n) {
            Some(rem) => rem,
            None => return None,
        };
        left[m.from] = rem;
        j += 1;
    }
    Some(left)
}

/// One due/paid obligation pair (with `ok == false` representing overflow).
#[derive(Clone, Copy)]
pub struct Obligation {
    pub due_ok: bool,
    pub due: u128,
    pub paid_ok: bool,
    pub paid: u128,
}

/// Check that every obligation is well-formed and covered (`due <= paid`, `Strike.Ok.paid`).
/// When `due_ok` holds (`due < 2^128`) and `paid_ok` is `false` (`paid >= 2^128`), `paid > due` so the obligation is covered.
pub fn all_covered(items: &[Obligation]) -> bool {
    let mut i = 0usize;
    while i < items.len() {
        let item = items[i];
        if !item.due_ok {
            return false;
        }
        if item.due > 0u128 {
            if item.paid_ok && item.paid < item.due {
                return false;
            }
        }
        i += 1;
    }
    true
}
