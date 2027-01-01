//! Fuel accounting for the rules.
use book::work::{fuel, BYTE, UNIT};

/// An entry by itself: its two messages, and the topic's record.
const ENTRY: u64 = 150 * UNIT;
/// Something that is frozen or let go, and a book that is announced (`Own::looked_up`).
const ROW: u64 = 130 * UNIT;

/// What the rules take themselves for an entry of `bytes` that may be shown `shows` bytes of other logs. What the entry lets the book take comes on top.
pub fn rules_fuel(bytes: usize, shows: u32, rows: usize) -> u64 {
    let inst = ENTRY
        .saturating_add(BYTE.saturating_mul(bytes as u64 + u64::from(shows)))
        .saturating_add(ROW.saturating_mul(rows as u64));
    fuel(inst)
}

/// What the rules take for the largest transaction that somebody can ask for at home, said twice over where the book is being exchanged.
pub fn most_for_carried() -> u64 {
    rules_fuel(2 * book::work::MAX_CARRIED, 0, 0)
}

pub fn of_bytes(bytes: usize) -> u64 {
    fuel(ENTRY.saturating_add(BYTE.saturating_mul(bytes as u64)))
}
