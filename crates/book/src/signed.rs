//! What the book checks of a `Deal` before asking contracts: form, place, time, signatures, and `once`.
//! Everybody who signs signs the same, but for whoever wrote the entry: that says it for them, and their place is empty (Spec 03 §2.1).
use crate::ids::{signed_payload, Id, Signature};
use crate::rows::Source;
use crate::state::{require, Host, Rule, State, Stop};
use crate::supply::strictly_sorted;
use crate::types::{Deal, SignedStatement, StatementCore, ONCE_PERIOD};
use crate::{ask, rows};
use alloc::vec::Vec;

pub const MAX_SIGNERS: usize = 16;
pub const MAX_STATEMENTS: usize = 16;
pub const MAX_DEFINITIONS: usize = 8;
pub const MAX_PAYLOAD_BYTES: usize = 4096;

/// Whether none of a `Deal`'s lists exceeds its static bound.
pub fn fits(d: &Deal) -> bool {
    d.signers.len() <= MAX_SIGNERS
        && d.statements.len() <= MAX_STATEMENTS
        && d.definitions.len() <= MAX_DEFINITIONS
        && d.asks.len() <= ask::MAX_ASKS
        && d.rows.len() <= rows::MAX_ROWS
        && d.takes.len() <= rows::MAX_TAKES
        && d.wants.len() <= rows::MAX_WANTS
}
pub fn is_for(d: &Deal, state: &State) -> Rule<()> {
    require(&d.log_id == state.log_id && &*d.domain_id == state.domain_id, "intent:wrong_domain")
}
/// In its time window, and bounded `once` marks are not expired or too far ahead.
pub fn in_time(d: &Deal, now_ms: u64) -> Rule<()> {
    require(d.valid_from_ms.is_none_or(|n| now_ms >= n), "bounds:not_yet")?;
    require(d.valid_until_ms.is_none_or(|n| now_ms <= n), "bounds:over")?;
    let Some(until) = d.once.until() else { return Ok(()) };
    let ends = u64::from(until) * 60_000;
    require(d.valid_until_ms.is_some_and(|n| n <= ends), "once:window")?;
    require(u64::from(until) <= now_ms / 60_000 + u64::from(ONCE_PERIOD), "once:too_far")
}
/// Signers are strictly sorted, statements are unique, and each signer has a place among the signatures.
pub fn is_formed(d: &Deal, signatures: &[Option<Signature>]) -> Rule<()> {
    let formed = strictly_sorted(&d.signers)
        && d.signers.len() == signatures.len()
        && !d.statements.iter().enumerate().any(|(i, x)| d.statements[..i].contains(x));
    require(formed, "intent:malformed_inputs")
}
/// Every balance source and `once.at` belongs to a signer or an asked thing.
pub fn has_say(d: &Deal, tx: &Id) -> Rule<()> {
    let says = |id: &Id| d.signed_by(id) || d.asks.iter().enumerate().any(|(i, x)| ask::thing_of(x, tx, i) == *id);
    let owned = |r: &Source| !matches!(r, Source::Balance { owner, .. } if !says(owner));
    require(says(&d.once.at) && d.rows.iter().all(owned), "intent:no_say")
}
/// The `once` mark has not already been used.
pub fn is_new(d: &Deal, state: &State) -> Rule<()> {
    let (topic, mark) = d.once.mark();
    require(state.marked(topic, &mark)?.is_none(), "once:done")
}

/// Verify every signer's ML-DSA-65 signature over `signed_payload(log, domain, tx)` and every signed statement.
/// The book checks signatures itself and never trusts the rules above (Spec 03 §2.2). `author` wrote the entry, by the word of the log, whose id covers all of it:
/// so that signature counts for the deal too, and their place is empty.
pub fn authenticate<'a>(
    d: &Deal,
    tx: &Id,
    signatures: &[Option<Signature>],
    author: Option<&Id>,
    statements: &'a [SignedStatement],
    host: &impl Host,
) -> Rule<Vec<(Id, &'a StatementCore)>> {
    let check = |who: &Id, message: &Id, signature: &Signature| require(host.verify(who, message, signature)?, "auth:invalid_signature");
    let payload = signed_payload(&d.log_id, &d.domain_id, tx);
    for (who, signature) in d.signers.iter().zip(signatures) {
        match signature {
            Some(_) if author == Some(who) => return Err(Stop::Refused("auth:signed_twice".into())),
            Some(signature) => check(who, &payload, signature)?,
            None => require(author == Some(who), "auth:not_signed")?,
        }
    }
    require(statements.len() == d.statements.len(), "statement:mismatch")?;
    let mut read = Vec::with_capacity(statements.len());
    for (digest, SignedStatement { core, signatures }) in d.statements.iter().zip(statements) {
        require(core.digest() == *digest, "statement:mismatch")?;
        require(core.log_id == d.log_id && core.domain_id == d.domain_id, "statement:wrong_domain")?;
        let formed = !core.signers.is_empty()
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
