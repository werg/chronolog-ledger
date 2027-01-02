//! Identity tree admission contract (Spec 31, Design T).
//!
//! Keeps the public tree of places (one place per person for life, with `leave` and `return`),
//! difficulty-adjusted admission fees and exact `pays` refundable bonds (`spill` for pool overflow,
//! `fund` for uncounted balance), membership sets (`sets/admitted`, `sets/counted`, `sets/tenured`),
//! challenges (named and zero-knowledge Z2) with paid `appeal`, governance-shown inspections,
//! verdicts, payouts, strictly ordered non-locking decisions (`decide`), offered judges
//! (`seat_judge`), self-signed founders (`found`), and key recovery (`rekey`). The contract has no
//! succession mechanism of its own: its program can be exchanged in place by the ledger's rules
//! (Spec 04 §6). All curve arithmetic, epoch/bucket turns, share conservation, config bounds, and
//! place-state transitions delegate to the Lean-proved `admission_rules` crate.
#![forbid(unsafe_code)]

pub mod asks;
pub mod state;

pub use state::*;

use contract::{decode, Mine, Needs, No, Question, State, Word};

/// Base fuel units (`10_000` instructions each) for ordinary contract calls.
const BASE_FUEL: u64 = 1_500;
/// Extra fuel for `begin`, `admit`, `turn`, `leave`, `return`, `decide`, and `found`.
const HEAVY_FUEL: u64 = 3_500;

#[cfg(target_arch = "wasm32")]
contract::program! { needs, begin, run, first: Opening, input: Wish, rows: ROWS }

pub fn needs(first: Option<&[u8]>, input: Option<&[u8]>) -> Needs {
    let base = if first.is_some() {
        HEAVY_FUEL
    } else {
        match input.map_or(Err(contract::Malformed), decode::<Wish>) {
            Ok(
                Wish::Admit { .. }
                | Wish::Turn {}
                | Wish::Leave { .. }
                | Wish::Return { .. }
                | Wish::Decide { .. }
                | Wish::Found { .. },
            ) => HEAVY_FUEL,
            _ => BASE_FUEL,
        }
    };
    Needs::of(base, first, input)
}

pub fn begin(first: Opening, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    asks::begin(first, q, mine, state)
}

pub fn run(wish: Wish, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    asks::run(wish, q, mine, state)
}
