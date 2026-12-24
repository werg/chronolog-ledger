//! What a transition costs whoever runs it, counted from the transition and what comes with it alone, before
//! anything is looked up (`formal/lean/ChronologLedger/Work.lean`, Spec 03 §2.2).
//!
//! One unit of a program is `UNIT` instructions of its metered module. Every part whose size the sender chooses has a price, each for its
//! dearest kind, so that no transition takes a replica much longer than its count says. How much longer is
//! measured (`conformance/work.test.ts`).
use crate::cbor::{decode_part, whole};
use crate::judge::CHECKABLE_FUEL;
use crate::types::{IntentBody, TransitionIntent};
use alloc::rc::Rc;

/// The transition by itself, with its mark, and the key of whoever entered it, which is no part of its bytes.
pub const TRANSITION: u64 = 5_000;
/// Reading and hashing a byte. It covers the signatures too: each needs 3,309 bytes of its own.
pub const BYTE: u64 = 1;
/// A byte of evidence, which may be a great many small steps.
pub const EVIDENCE_BYTE: u64 = 3;
/// A row of a few hundred bytes read and written, and the definition of what it holds.
pub const ROW: u64 = 1_000;
/// Instructions for one unit of a thing's program (Spec 04 §5).
pub const UNIT: u64 = 500;
/// Making an instance of a program, or taking in a new one. Each thing that is asked is shown all that the transition brings, so its bytes count once more for each.
pub const ASK: u64 = 40_000;
/// The work of a transition that brings `bytes`, without evidence. Everybody pays for the work they name, so that no count rests on how a program was run.
fn work(b: &IntentBody, bytes: usize) -> u64 {
    let rows = b.rows.len() + b.takes.len() + b.wants.len() + b.definitions.len() + b.imports.len();
    let asked: u64 = b.asks.iter().map(|x| ASK + u64::from(x.units) + ROW * (u64::from(x.lays) + x.pays.len() as u64 + x.reads.len() as u64)).sum();
    asked + TRANSITION + BYTE * bytes as u64 * (1 + b.asks.len() as u64) + ROW * rows as u64 + ASK * b.programs.len() as u64
}

/// What stands under `name`, if these bytes are a value and that a map.
fn field<'a>(bytes: &'a [u8], name: &str) -> Option<&'a [u8]> {
    whole(bytes, |r| {
        r.clone().any()?;
        let mut found = None;
        for _ in 0..r.map()? {
            let key = r.text()?;
            let value = r.any()?;
            if key == name {
                found = Some(value);
            }
        }
        Ok(found)
    })
    .ok()?
}
/// What it takes beside its bytes to run the step it shows. It is always the same: this ledger cannot count a transaction whose form it need not
/// know, and must not believe another program's count (Spec 12 §8).
fn shown_cost(evidence: &[u8]) -> u64 {
    match field(evidence, "kind").and_then(|kind| whole(kind, |r| r.text()).ok()) {
        Some("step" | "refused") => CHECKABLE_FUEL,
        _ => 0,
    }
}

/// What the bytes alone cost: a transition over the ledger's limit with them is not even decoded. `bytes` is
/// all it brings beside evidence: the intent, the keys, the statements and the imports.
pub fn of_bytes(bytes: usize, evidence: &[Rc<[u8]>]) -> u64 {
    BYTE * bytes as u64 + EVIDENCE_BYTE * evidence.iter().map(|e| e.len() as u64).sum::<u64>()
}
/// The whole count.
pub fn count(b: &IntentBody, bytes: usize, evidence: &[Rc<[u8]>]) -> u64 {
    work(b, bytes) + of_bytes(0, evidence) + evidence.iter().map(|e| shown_cost(e)).sum::<u64>()
}
/// The most a transition can count, told from its bytes alone, before anything is checked and whatever they are
/// (`bound_holds`). Who puts transitions in order keeps the sum of these in bounds.
pub fn bound(limit: u64, intent: &[u8], bytes: usize, evidence: &[Rc<[u8]>]) -> u64 {
    let least = of_bytes(bytes, evidence);
    if least > limit {
        return least;
    }
    decode_part::<TransitionIntent>(intent).map_or(least, |x| count(&x.body, bytes, evidence))
}
