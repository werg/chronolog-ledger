//! Fuel accounting for the money book (Spec 03 §2.2, Spec 07 §7.2).
//!
//! Chronolog's runner bills evidence directly at 125 instructions/byte (1 fuel = 80 bytes), so a step's
//! witness size is bounded by `9,300 * topics + 80 * fuel` without any separate row-size counter.
use crate::ids::Id;
use crate::types::{BookInput, Deal};
use alloc::collections::BTreeSet;

/// One unit of fuel, in instructions. All prices here are in these, and `conformance/work.test.ts` holds them against what the runner counts.
///
/// Most of each is the evidence: 113 units for a step of a path that this program hasn't gone before in the same entry, and an account's balance or a mark is two
/// steps away, everything else one.
pub const UNIT: u64 = 10_000;
/// An entry by itself, also one that can't be read: its message, and the mark of what it carries out once.
pub const ENTRY: u64 = 450 * UNIT;
/// Reading and hashing a byte.
pub const BYTE: u64 = 1_000;
/// Somewhere that the deal gives from, with the definition and the supply of what lies there.
pub const SOURCE: u64 = 420 * UNIT;
/// A give: the balance it goes to.
pub const GIVE: u64 = 300 * UNIT;
/// A row of another program's state that is read (up to `MAX_VALUE_BYTES = 18 KiB`).
pub const READ: u64 = 600 * UNIT;
/// What a deal has to give somebody, and what is made of it in the ledger's own words: a want, a statement, a contract that is asked.
pub const PART: u64 = 130 * UNIT;
/// An asset that is new.
pub const DEFINITION: u64 = 260 * UNIT;
/// Somebody a contract may pay.
pub const PAY: u64 = 300 * UNIT;
/// A signature that is looked at, with the key of whoever gave it.
pub const SIGNER: u64 = 230 * UNIT;
/// Maximum evidence bytes per topic + per unit of fuel (Spec 07 §7.2, Spec 03 §6).
pub const EVIDENCE_PER_TOPIC: u64 = 9_300;
pub const EVIDENCE_PER_FUEL: u64 = 80;
/// Maximum total step evidence size for checkable vaults (512 KiB).
pub const MAX_STEP_BYTES: u64 = 512 * 1024;

pub const fn fuel(instructions: u64) -> u64 {
    instructions.div_ceil(UNIT)
}

/// All whose signatures the book may look at, or that a contract wants to see among the signers.
pub fn looked_at(input: &BookInput) -> BTreeSet<&Id> {
    input.deal.signers.iter().chain(input.statements.iter().flat_map(|s| &s.core.signers)).chain(input.needs.iter().flat_map(|t| &t.signers)).collect()
}

/// What the book itself takes for an entry that brings `bytes` in all, beside what those it asks take (`total_book_fuel`).
pub fn book_fuel(input: &BookInput, bytes: usize) -> u64 {
    let d = &input.deal;
    let asked: u64 = d.asks.iter().map(|x| PART + READ * x.reads.len() as u64 + PAY * x.pays.len() as u64).sum();
    fuel(
        ENTRY
            + BYTE * (bytes as u64 + u64::from(d.shows))
            + SOURCE * d.from.len() as u64
            + GIVE * d.gives.len() as u64
            + PART * (d.wants.len() + input.statements.len()) as u64
            + DEFINITION * d.definitions.len() as u64
            + asked
            + SIGNER * looked_at(input).len() as u64,
    )
}

/// Fallback fuel when `BookInput` cannot be decoded.
pub fn of_bytes(bytes: usize) -> u64 {
    fuel(ENTRY.saturating_add(BYTE.saturating_mul(bytes as u64)))
}

/// The most that a transaction may take up which somebody asks for at the home of a ledger that others check (Spec 07 §5).
pub const MAX_CARRIED: usize = 64 * 1024;
/// The most that a step may take so that it can be shown.
pub const MOST_SHOWN: u64 = MAX_STEP_BYTES / EVIDENCE_PER_FUEL;

/// What a contract may take in all: what it named, and what it takes to be told of a deal of `bytes` and of `shows` bytes of other logs, neither of which it knows when it is asked what it needs.
pub fn ask_fuel(named: u32, bytes: usize, shows: u32) -> u64 {
    u64::from(named) + fuel(BYTE * (bytes as u64 + u64::from(shows)))
}

/// What the whole deal may take, with all that it asks.
pub fn total_book_fuel(input: &BookInput, bytes: usize) -> u64 {
    let own = book_fuel(input, bytes);
    let asks: u64 = input.deal.asks.iter().map(|a| ask_fuel(a.fuel, bytes, input.deal.shows)).sum();
    own.saturating_add(asks)
}

/// The most that has to be shown of a step so that somebody elsewhere can run it again, told from two numbers that every entry has (Spec 07 §7.2).
pub const fn step_evidence_bound(topics: u64, fuel: u64) -> u64 {
    EVIDENCE_PER_TOPIC.saturating_mul(topics).saturating_add(EVIDENCE_PER_FUEL.saturating_mul(fuel))
}
/// The most that this book tells the contracts, with room for the gives and ids of the largest deal: Chronolog's runner hands down 1 MiB for all of them.
pub const MAX_TOLD_BYTES: u64 = 960 * 1024;
/// A row of another contract that is read, at its largest (`MAX_VALUE_BYTES` + `ShownRead` CBOR framing).
pub const READ_BYTES: u64 = 18_700;
/// Whether that is enough for all that a deal of `bytes` has them told: what it says and brings itself, the rows of other logs, and those of other programs.
pub fn can_be_told(deal: &Deal, bytes: usize) -> bool {
    let reads: usize = deal.asks.iter().map(|x| x.reads.len()).sum();
    bytes as u64 + u64::from(deal.shows) + READ_BYTES * reads as u64 <= MAX_TOLD_BYTES
}
/// Whether a step can be shown whatever stands in the state. `topics`: those that the entry names; the book's own is always one more.
pub const fn can_be_shown(topics: usize, fuel: u64, bytes: usize) -> bool {
    step_evidence_bound(topics as u64 + 1, fuel) <= MAX_STEP_BYTES && bytes as u64 <= MAX_STEP_BYTES
}
