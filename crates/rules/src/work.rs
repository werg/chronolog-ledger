//! Fuel accounting for the rules.
use book::work::{fuel, BYTE, UNIT};

/// An entry by itself: its two messages, and the topic's record.
const ENTRY: u64 = 150 * UNIT;
/// Something that is frozen or let go, somebody whose freeze is looked up, and a book that is announced (`Own::rows`).
const ROW: u64 = 130 * UNIT;

/// What the rules take themselves for an entry of `bytes` that may be shown `shows` bytes of other logs. What the entry lets the book take comes on top.
pub fn rules_fuel(bytes: usize, shows: u32, rows: usize) -> u64 {
    let inst = ENTRY
        .saturating_add(BYTE.saturating_mul(bytes as u64 + u64::from(shows)))
        .saturating_add(ROW.saturating_mul(rows as u64));
    fuel(inst)
}

pub fn of_bytes(bytes: usize) -> u64 {
    fuel(ENTRY.saturating_add(BYTE.saturating_mul(bytes as u64)))
}
