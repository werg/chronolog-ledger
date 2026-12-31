//! The rules' `admit` and `settle`, without a state of their own (Spec 03 §2.2).
//!
//! `rules` never touches money-book topics (`book/*`), writes nothing in `admit`, and in `settle`
//! only refuses or writes `frozen/<id>` rows (`rules_only_refuse`).
use crate::config::{rules_hash, RulesConfig};
use crate::freezing::{self, Frozen, FrozenState};
use crate::types::{Own, Payload};
use crate::work;
use book::cbor::{decode, decode_part};
use book::deal::Refusal;
use book::ids::{sha256, DomainId, Id, NOTHING_TOLD};
use book::imports::{state_row_at, ShownEntryRow, ShownPart};
use book::state::{require, OrRefuse, Rule, Stop};
use book::types::{BookInput, BookToRules, RulesToBook};
use alloc::vec::Vec;

pub struct RulesContext<'a> {
    pub log_id: Id,
    pub domain_id: &'a DomainId,
    pub module: Id,
    pub config: &'a RulesConfig,
    pub config_bytes: &'a [u8],
}

/// Decoded entry ready for `bound` / `admit` / `settle`.
pub struct OpenEntry {
    pub payload: Payload,
    pub own: Own,
    pub book_input: BookInput,
    pub own_hash: Id,
}

pub fn open_entry(payload_bytes: &[u8]) -> Option<OpenEntry> {
    let payload: Payload = decode(payload_bytes).ok()?;
    let (own, own_hash) = match &payload.own {
        None => (Own::default(), NOTHING_TOLD),
        Some(own) => (decode_part(own).ok()?, sha256(own)),
    };
    if payload.own.is_some() && own_hash == NOTHING_TOLD {
        return None;
    }
    let book_input: BookInput = decode(&payload.book.input).ok()?;
    Some(OpenEntry { payload, own, book_input, own_hash })
}

/// Phase 1 (`admit`): check `Own`, that the book is told of the same one, `Own.rules`, home checkability,
/// and hand `RulesToBook` down to `book`, along with the optional raw `Own` bytes to pass as `note` to `settle`. Writes NOTHING.
pub fn admit_with_note(
    ctx: &RulesContext<'_>,
    payload_bytes: &[u8],
    shown: &[ShownPart],
) -> Result<(RulesToBook, Option<alloc::rc::Rc<[u8]>>), Refusal> {
    match admit_inner(ctx, payload_bytes, shown) {
        Ok(out) => Ok(out),
        Err(Stop::Refused(code)) => Err(Refusal { code, stage: 1 }),
        Err(Stop::Fault(_)) => Err(Refusal { code: "intent:malformed_inputs".into(), stage: 1 }),
    }
}

/// Phase 1 (`admit`): check `Own`, that the book is told of the same one, `Own.rules`, home checkability,
/// and hand `RulesToBook` down to `book`. Writes NOTHING.
pub fn admit(
    ctx: &RulesContext<'_>,
    payload_bytes: &[u8],
    shown: &[ShownPart],
) -> Result<RulesToBook, Refusal> {
    admit_with_note(ctx, payload_bytes, shown).map(|(to_book, _)| to_book)
}

fn admit_inner(
    ctx: &RulesContext<'_>,
    payload_bytes: &[u8],
    shown: &[ShownPart],
) -> Rule<(RulesToBook, Option<alloc::rc::Rc<[u8]>>)> {
    let entry = open_entry(payload_bytes).or_refuse("codec:invalid_cbor")?;
    // Bind `BookInput` to `Own` (Spec 03 §2.2: "that the book's part belongs to it")
    require(entry.book_input.told() == entry.own_hash, "intent:malformed_inputs")?;
    // Opt-in rules pinning
    if let Some(only) = entry.own.rules {
        let here = rules_hash(ctx.log_id, ctx.domain_id, ctx.module, ctx.config_bytes);
        require(only == here, "intent:other_rules")?;
    }
    let own_fuel = work::rules_fuel(payload_bytes.len(), entry.book_input.deal.shows, entry.own.looked_up());
    let total_fuel = own_fuel.saturating_add(u64::from(entry.payload.book.fuel));
    require(total_fuel <= ctx.config.max_fuel, "bounds:exceeded")?;

    // What home is shown to have it can look up only if it is a row of a contract's state (`watch`)
    if let Some(home) = &ctx.config.home {
        let known = |row: &ShownEntryRow| row.value.is_some() && state_row_at(&home.domain_id, &row.path).is_some();
        require(shown.iter().filter(|p| home.matches(&p.of)).flat_map(|p| &p.rows).all(known), "import:not_checkable")?;
    }

    require(!entry.own.book || ctx.config.book_from.is_some(), "book:stays")?;
    require(entry.book_input.changes.is_empty(), "intent:malformed_inputs")?;
    freezing::check_shapes(&entry.own, &entry.book_input)?;

    let check_freezes = entry.own.freezes.iter().map(freezing::Freeze::check_req).collect();
    Ok((
        RulesToBook {
            changes: Vec::new(),
            signatures: entry.payload.signatures,
            check_freezes,
        },
        entry.payload.own,
    ))
}

/// Phase 2 (`settle`) using the `Own` bytes forwarded via `admitted.note`, avoiding re-decoding `Payload`/`BookInput`/signatures.
/// Returns the `frozen/<id>` updates and whether `own.book` announced the next money book.
pub fn settle_note(
    state: &impl FrozenState,
    own_bytes: Option<&[u8]>,
    book_up: &[u8],
    at_ms: u64,
) -> Result<(Vec<(Id, Option<Frozen>)>, bool), Refusal> {
    let run = || -> Rule<(Vec<(Id, Option<Frozen>)>, bool)> {
        let own: Own = match own_bytes {
            None => Own::default(),
            Some(bytes) => decode(bytes).or_refuse("codec:invalid_cbor")?,
        };
        let up: BookToRules = decode(book_up).or_refuse("intent:malformed_inputs")?;
        let updates = freezing::settle(state, &own, &up, at_ms)?;
        Ok((updates, own.book))
    };
    match run() {
        Ok(out) => Ok(out),
        Err(Stop::Refused(code)) => Err(Refusal { code, stage: 5 }),
        Err(Stop::Fault(_)) => Err(Refusal { code: "intent:malformed_inputs".into(), stage: 5 }),
    }
}

/// Phase 2 (`settle`): check `BookToRules.left` against `frozen/<id>`, check `BookToRules.freezes` verdicts,
/// and return `frozen/<id>` writes.
pub fn settle(
    state: &impl FrozenState,
    payload_bytes: &[u8],
    book_up: &[u8],
    at_ms: u64,
) -> Result<Vec<(Id, Option<Frozen>)>, Refusal> {
    match settle_inner(state, payload_bytes, book_up, at_ms) {
        Ok(updates) => Ok(updates),
        Err(Stop::Refused(code)) => Err(Refusal { code, stage: 5 }),
        Err(Stop::Fault(_)) => Err(Refusal { code: "intent:malformed_inputs".into(), stage: 5 }),
    }
}

fn settle_inner(
    state: &impl FrozenState,
    payload_bytes: &[u8],
    book_up: &[u8],
    at_ms: u64,
) -> Rule<Vec<(Id, Option<Frozen>)>> {
    let entry = open_entry(payload_bytes).or_refuse("codec:invalid_cbor")?;
    let up: BookToRules = decode(book_up).or_refuse("intent:malformed_inputs")?;
    freezing::settle(state, &entry.own, &up, at_ms)
}
