//! What the book checks of an entry before it looks at what is wanted: that it is for this ledger and this time, that whoever it names signed it as it stands, and that
//! it is new. It believes no more than this and what contracts say (Spec 07 §8.1).
use crate::finding::FINDING;
use crate::ids::{signed_payload, Id, Signature};
use crate::rows::Source;
use crate::state::{require, Host, Rule, State, Stop};
use crate::supply::strictly_sorted;
use crate::types::{Order, SignedStatement, StatementCore, ONCE_PERIOD};
use crate::{ask, rows};
use alloc::vec::Vec;

pub const MAX_SIGNERS: usize = 16;
pub const MAX_STATEMENTS: usize = 16;
pub const MAX_DEFINITIONS: usize = 8;
pub const MAX_PROGRAMS: usize = 4;
pub const MAX_PAYLOAD_BYTES: usize = 4096;

/// Whether none of its lists is longer than it may be. What it does is looked at only then.
pub fn fits(b: &Order) -> bool {
    b.signers.len() <= MAX_SIGNERS
        && b.statements.len() <= MAX_STATEMENTS
        && b.definitions.len() <= MAX_DEFINITIONS
        && b.programs.len() <= MAX_PROGRAMS
        && b.asks.len() <= ask::MAX_ASKS
        && b.rows.len() <= rows::MAX_ROWS
        && b.takes.len() <= rows::MAX_TAKES
        && b.wants.len() <= rows::MAX_WANTS
}
pub fn is_for(b: &Order, state: &State) -> Rule<()> {
    require(b.log_id == state.log_id && &**b.domain_id == state.domain_id, "intent:wrong_domain")
}
/// In its window, and what has a time is tried before it. How long that is follows from the id of what it carries out, for whoever signs that again takes over the whole id.
pub fn in_time(b: &Order, now_ms: u64) -> Rule<()> {
    require(b.valid_from_ms.is_none_or(|n| now_ms >= n), "bounds:not_yet")?;
    require(b.valid_until_ms.is_none_or(|n| now_ms <= n), "bounds:over")?;
    let Some(until) = b.once.until() else { return Ok(()) };
    let ends = u64::from(until) * 60_000;
    require(b.valid_until_ms.is_some_and(|n| n <= ends), "once:window")?;
    require(u64::from(until) <= now_ms / 60_000 + u64::from(ONCE_PERIOD), "once:too_far")
}
/// Every list that is a set is strictly sorted or free of repetition, and each signer has a place for a signature.
pub fn is_formed(b: &Order, signatures: &[Option<Signature>]) -> Rule<()> {
    let formed = strictly_sorted(b.signers) && b.signers.len() == signatures.len() && !b.statements.iter().enumerate().any(|(i, x)| b.statements[..i].contains(x));
    require(formed, "intent:malformed_inputs")
}
/// It takes from nobody's balance and leaves its mark with nobody who has no say in it. So no account waits for what can never go through.
pub fn has_say(b: &Order, tx: &Id) -> Rule<()> {
    let says = |id: &Id| b.signed_by(id) || b.asks.iter().enumerate().any(|(i, x)| ask::thing_of(x, tx, i) == *id);
    let owned = |r: &Source| !matches!(r, Source::Balance { owner, .. } if !says(owner));
    require(says(&b.once.at) && b.rows.iter().all(owned), "intent:no_say")
}
/// It was not carried out before, whoever signed it then and whatever statements it relied on. What consumes nothing could otherwise be
/// repeated: a payment, a mint, or something that approvals let anyone carry out.
pub fn is_new(b: &Order, state: &State) -> Rule<()> {
    let (topic, mark) = b.once.mark();
    require(state.marked(topic, &mark)?.is_none(), "once:done")
}

pub fn is_finding(core: &StatementCore) -> bool {
    core.type_id == FINDING
}
/// Every signature that it relies on, its own and those of the statements it names. `author` signed the entry, by the word of whoever took it in. `found`: whether a
/// statement can stand here that nobody signs, since the rules find out by themselves whether it holds.
pub fn authenticate<'a>(b: &Order, tx: &Id, signatures: &[Option<Signature>], author: Option<&Id>, statements: &'a [SignedStatement], found: bool, host: &impl Host) -> Rule<Vec<(Id, &'a StatementCore)>> {
    let check = |who: &Id, message: &Id, signature: &Signature| require(host.verify(who, message, signature)?, "auth:invalid_signature");
    let payload = signed_payload(b.log_id, b.domain_id, tx);
    for (who, signature) in b.signers.iter().zip(signatures) {
        match signature {
            Some(_) if author == Some(who) => return Err(Stop::Refused("auth:signed_twice".into())),
            Some(signature) => check(who, &payload, signature)?,
            None => require(author == Some(who), "auth:not_signed")?,
        }
    }
    require(statements.len() == b.statements.len(), "statement:mismatch")?;
    let mut read = Vec::with_capacity(statements.len());
    for (digest, SignedStatement { core, signatures }) in b.statements.iter().zip(statements) {
        require(core.digest() == *digest, "statement:mismatch")?;
        require(core.log_id == *b.log_id && core.domain_id == *b.domain_id, "statement:wrong_domain")?;
        // Someone signs every statement but a finding, which nobody does: whatever a contract reads as one, the rules check last
        let signed = if is_finding(core) { core.signers.is_empty() && found } else { !core.signers.is_empty() };
        let formed = signed
            && core.signers.len() <= MAX_SIGNERS
            && strictly_sorted(&core.signers)
            && core.signers.len() == signatures.len()
            && core.payload.len() <= MAX_PAYLOAD_BYTES;
        require(formed, "statement:malformed")?;
        for (who, signature) in core.signers.iter().zip(signatures) {
            check(who, digest, signature)?;
        }
        read.push((*digest, core));
    }
    Ok(read)
}
