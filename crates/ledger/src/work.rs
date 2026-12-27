//! What a transition costs whoever runs it, counted from the transition and what comes with it alone, before
//! anything is looked up (`formal/lean/ChronologLedger/Work.lean`, Spec 03 §2.2).
//!
//! Chronolog's runner counts what an entry really takes, instructions and words alike, and lets it take no more than this says. So every part whose size the
//! sender chooses has a price here that covers its dearest kind (`conformance/work.test.ts`). The prices are in instructions, and what they come to is in fuel.
use crate::freezing;
use crate::admission::AdmissionAct;
use crate::cbor::{decode_part, whole};
use crate::judge::CHECKABLE_FUEL;
use crate::rows::MAX_LANES;
use crate::intent::{IntentBody, TransitionIntent};
use alloc::rc::Rc;

/// The instructions of one unit of fuel, for Chronolog as for the limit of an ask.
pub const UNIT: u64 = 10_000;
/// An entry by itself, also one that cannot be read: its message, what the ledger goes by, and its mark.
pub const ENTRY: u64 = 5_000_000;
/// Reading and hashing a byte. It covers the signatures too: each needs 3,309 bytes of its own.
pub const BYTE: u64 = 1_000;
/// A byte of evidence, which may be a great many small steps.
pub const EVIDENCE_BYTE: u64 = 2_000;
/// A row of a few hundred bytes read and written, and the definition of what it holds.
pub const ROW: u64 = 1_000_000;
/// Making an instance of a program of 256 KiB, the largest there is, or taking in a new one. Each thing that is asked is shown all that the transition brings, so its bytes count once more for each.
pub const ASK: u64 = 150_000_000;
/// So many instructions in fuel, a part of a unit for a whole one.
const fn fuel(instructions: u64) -> u64 {
    instructions.div_ceil(UNIT)
}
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
    let asked: u64 = b.asks.iter().map(|x| ASK + UNIT * u64::from(x.fuel) + ROW * (u64::from(x.lays) + x.pays.len() as u64 + x.reads.len() as u64 + u64::from(x.laws.is_some()) + u64::from(x.next_laws.is_some()))).sum();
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
        Some("step" | "refused") => UNIT * CHECKABLE_FUEL,
        _ => 0,
    }
}

fn bytes_work(bytes: usize, evidence: &[Rc<[u8]>]) -> u64 {
    ENTRY + BYTE * bytes as u64 + EVIDENCE_BYTE * evidence.iter().map(|e| e.len() as u64).sum::<u64>()
}
/// What an entry costs by its bytes alone: one over the ledger's limit with them is not even decoded. `bytes` is
/// all it brings beside evidence and what it shows: the intent and the statements.
pub fn of_bytes(bytes: usize, evidence: &[Rc<[u8]>]) -> u64 {
    fuel(bytes_work(bytes, evidence))
}
/// The whole count.
pub fn count(b: &IntentBody, bytes: usize, evidence: &[Rc<[u8]>]) -> u64 {
    fuel(bytes_work(bytes, evidence) + work(b, bytes) + evidence.iter().map(|e| shown_cost(e)).sum::<u64>())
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
