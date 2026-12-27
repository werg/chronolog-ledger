//! What a transition costs whoever runs it, counted from the transition and what comes with it alone, before
//! anything is looked up (`formal/lean/ChronologLedger/Work.lean`, Spec 03 §2.2).
//!
//! One unit of a program is `UNIT` instructions of its metered module. Every part whose size the sender chooses has a price, each for its
//! dearest kind, so that no transition takes a replica much longer than its count says. How much longer is
//! measured (`conformance/work.test.ts`).
use crate::freezing;
use crate::admission::AdmissionAct;
use crate::cbor::{decode_part, whole};
use crate::judge::CHECKABLE_FUEL;
use crate::rows::MAX_LANES;
use crate::types::{IntentBody, TransitionIntent};
use alloc::rc::Rc;

/// An entry by itself, also one that cannot be read: its signature, what the ledger goes by, and its mark.
pub const ENTRY: u64 = 5_000;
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
/// Showing that somebody is a member: everybody checks the signatures of the log's signers under it, and two ways up a seat.
pub const RIGHT: u64 = 4 * ENTRY;
/// The signature of whoever pays for an entry of somebody else, with its bytes.
pub const AGREED: u64 = ENTRY;
/// All that a transition brings beside evidence: its bytes, and what it says that it shows of other logs.
pub fn brings(b: &IntentBody, bytes: usize) -> u64 {
    bytes as u64 + u64::from(b.shows)
}
/// The work of a transition that brings `bytes`, beside what they cost anyway. Everybody pays for the work they name, so that no count rests on how a program was run.
fn work(b: &IntentBody, bytes: usize) -> u64 {
    let admit_rows: usize = b
        .admissions
        .iter()
        .map(|a| match a {
            AdmissionAct::Commit { .. } => 2,
            AdmissionAct::Admit { claims, .. } => 1 + claims.len(),
            AdmissionAct::Convict { .. } => 1,
        })
        .sum();
    let take_rows: usize = b
        .takes
        .iter()
        .map(|t| t.laid.as_ref().and_then(|l| l.lanes).map_or(1, |k| (k as usize).min(MAX_LANES as usize)))
        .sum();
    let frozen = freezing::looked_at(b).count() + b.freezes.len();
    let rows = b.rows.len() + take_rows + frozen + b.wants.len() + b.definitions.len() + admit_rows;
    let asked: u64 = b.asks.iter().map(|x| ASK + u64::from(x.units) + ROW * (u64::from(x.lays) + x.pays.len() as u64 + x.reads.len() as u64 + u64::from(x.laws.is_some()) + u64::from(x.next_laws.is_some()))).sum();
    asked + BYTE * u64::from(b.shows) + BYTE * brings(b, bytes) * b.asks.len() as u64 + ROW * rows as u64 + ASK * b.programs.len() as u64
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

/// What an entry costs by its bytes alone: one over the ledger's limit with them is not even decoded. `bytes` is
/// all it brings beside evidence and what it shows: the intent and the statements.
pub fn of_bytes(bytes: usize, evidence: &[Rc<[u8]>]) -> u64 {
    ENTRY + BYTE * bytes as u64 + EVIDENCE_BYTE * evidence.iter().map(|e| e.len() as u64).sum::<u64>()
}
/// The whole count.
pub fn count(b: &IntentBody, bytes: usize, evidence: &[Rc<[u8]>]) -> u64 {
    of_bytes(bytes, evidence) + work(b, bytes) + evidence.iter().map(|e| shown_cost(e)).sum::<u64>()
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
