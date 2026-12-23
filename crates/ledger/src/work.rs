//! What a transition costs whoever runs it, counted from the transition and what comes with it alone, before
//! anything is looked up (`formal/lean/ChronologLedger/Work.lean`, Spec 03 §2.2).
//!
//! One unit is one step of a predicate. Every part whose size the sender chooses has a price, each for its
//! dearest kind, so that no transition takes a replica much longer than its count says. How much longer is
//! measured (`conformance/work.test.ts`).
use crate::cbor::{decode, decode_part, whole};
use crate::judge::CHECKABLE_FUEL;
use crate::types::{IntentBody, ReadOnlyRef, TransitionIntent};
use alloc::rc::Rc;

/// The transition by itself, with its receipts.
pub const TRANSITION: u64 = 2_000;
/// Reading and hashing a byte. It covers the signatures too: each needs 3,309 bytes of its own.
pub const BYTE: u64 = 1;
/// A byte of evidence, which may be a great many small steps.
pub const EVIDENCE_BYTE: u64 = 3;
/// A row of a few hundred bytes read and written, and the definition of what it holds.
pub const ROW: u64 = 1_000;
/// An object with all that is in it, or a capability with all it came from.
pub const OBJECT: u64 = 10_000;
/// Reading and checking a program, and making what a predicate sees.
pub const PREDICATE: u64 = 40_000;

/// The work of a transition that brings `bytes`, without the steps of its predicates and without evidence.
fn work(b: &IntentBody, bytes: usize) -> u64 {
    let entries: usize = b.outputs.iter().map(|o| o.resources.len()).sum();
    // Every unit minted is a row
    let deltas: usize = b.deltas.iter().map(|d| 1 + d.entry.units().len()).sum();
    let refs = |f: fn(&ReadOnlyRef) -> bool| b.refs.iter().filter(|r| f(r)).count();
    let rows = b.withdrawals.len() + entries + deltas + b.definitions.len() + refs(|r| matches!(r, ReadOnlyRef::Import { .. }));
    let objects = refs(|r| matches!(r, ReadOnlyRef::Object { .. }));
    let objects = objects + b.inputs.len() + b.outputs.len() + b.uses.len() + b.deltas.len() + b.revocations.len();
    let predicates = b.redeemers.len() + b.programs.len();
    TRANSITION + BYTE * bytes as u64 + ROW * rows as u64 + OBJECT * objects as u64 + PREDICATE * predicates as u64
}
/// The most steps its predicates may take.
pub fn steps(b: &IntentBody) -> u128 {
    b.redeemers.iter().map(|r| r.fuel_limit as u128).sum()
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
fn bytes_field<'a>(bytes: &'a [u8], name: &str) -> Option<&'a [u8]> {
    whole(field(bytes, name)?, |r| r.bytes()).ok()
}
/// The transaction that evidence shows a step of, or a refusal: whoever is shown it runs it.
fn shown(evidence: &[u8]) -> Option<&[u8]> {
    match whole(field(evidence, "kind")?, |r| r.text()).ok()? {
        "step" => bytes_field(bytes_field(evidence, "input")?, "transaction"),
        "refused" => bytes_field(evidence, "transaction"),
        _ => None,
    }
}
/// What the step it shows may take by its own word. A ledger whose steps can be shown lets none take more
/// than `CHECKABLE_FUEL`, and refuses what asks for more.
fn shown_cost(evidence: &[u8]) -> u64 {
    let asked = shown(evidence).and_then(|t| {
        let x: TransitionIntent = decode(field(t, "intent")?).ok()?;
        Some(work(&x.body, t.len()) as u128 + steps(&x.body))
    });
    u64::try_from(asked.unwrap_or(0)).map_or(CHECKABLE_FUEL, |n| n.min(CHECKABLE_FUEL))
}

/// What the bytes alone cost: a transition over the ledger's limit with them is not even decoded. `bytes` is
/// all it brings beside evidence: the intent, the keys, the statements and the imports.
pub fn of_bytes(bytes: usize, evidence: &[Rc<[u8]>]) -> u64 {
    BYTE * bytes as u64 + EVIDENCE_BYTE * evidence.iter().map(|e| e.len() as u64).sum::<u64>()
}
/// The whole count, but for the steps its own predicates take.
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
    decode_part::<TransitionIntent>(intent).map_or(least, |x| {
        u64::try_from(count(&x.body, bytes, evidence) as u128 + steps(&x.body)).unwrap_or(u64::MAX)
    })
}
