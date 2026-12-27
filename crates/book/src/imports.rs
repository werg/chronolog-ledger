//! Rows of another log that Chronolog checked before this program ran (`docs/SHOWN.md`).
//!
//! Chronolog verifies the other log's steps, votes, source rule (`setSource`), Merkle proofs, and once-marks
//! (`taker`) before calling the ledger. Here are only the checked values handed to the rules and to contracts,
//! plus helpers for reading a ledger's rows under `["tree", <topic>, <table>, <key>]`. A topic has its whole name there, from the root of its log on.
use crate::cbor::{all_of, encode, ensure, head, write_bytes, write_text, Cbor, Malformed, Read, Reader};
use crate::ids::{Amount, DomainId, Id};
use crate::maps::{Fields, Map};
use crate::state::{name_below, Balance, Table, Topic};
use crate::{choice, record};
use alloc::{rc::Rc, vec::Vec};

choice! {
    /// Whose word for the root Chronolog checked.
    ShownFrom {
        /// A source configured on this domain (`setSource`).
        Source = "source" { name: Rc<str> = "name" },
        /// A log that introduced itself without a source record.
        Log = "log" { log_id: Id = "logId", domain_id: DomainId = "domainId" },
        /// Nobody's word: the contract compares `root` itself (such as a closed vault).
        None = "none" {},
    }
}
choice! {
    /// What a step of a path is called by.
    StepKey {
        Text = "text" { value: Rc<str> = "value" },
        Index = "index" { value: u64 = "value" },
        Bytes = "bytes" { value: Rc<[u8]> = "value" },
    }
}
choice! {
    /// One step of a path in a state tree of Chronolog.
    PathStep {
        Text = "text" { value: Rc<str> = "value" },
        Index = "index" { value: u64 = "value" },
        Bytes = "bytes" { value: Rc<[u8]> = "value" },
        /// An amount, and a table of amounts: neither is ever what a row with the same key is.
        Amount = "amount" { step: StepKey = "step" },
        Amounts = "amounts" { step: StepKey = "step" },
    }
}
record! {
    /// One proved row under a shown part's `root`.
    ShownEntryRow {
        path: Vec<PathStep> = "path",
        /// Who took the row once in Chronolog (`OnceMarks`), if anyone.
        taken: Option<Vec<PathStep>> = "taken",
        /// None if nothing stands there (`found == false`); else the raw value bytes (or canonical CBOR for non-byte values).
        value: Option<Rc<[u8]>> = "value",
    }
}
record! {
    /// One checked shown part on a fact.
    ShownPart {
        of: ShownFrom = "of",
        root: Id = "root",
        rows: Vec<ShownEntryRow> = "rows",
        /// Up to when the other state has everything; None where `of` is `None`.
        through_ms: Option<u64> = "throughMs",
    }
}

/// How many bytes a transaction shows: as many as each thing that is asked is given of it.
pub fn size(shown: &[ShownPart]) -> usize {
    if shown.is_empty() { 0 } else { encode(&shown.to_vec()).len() }
}

fn read_key(r: &mut Reader<'_>) -> Read<StepKey> {
    match r.kind() {
        Some(0) => Ok(StepKey::Index { value: r.uint()? }),
        Some(2) => Ok(StepKey::Bytes { value: r.bytes()?.into() }),
        Some(3) => Ok(StepKey::Text { value: r.text()?.into() }),
        _ => Err(Malformed),
    }
}
/// The marks of an amount and of a table of amounts, in front of what they are called by.
const AMOUNT: u64 = 4;
const AMOUNTS: u64 = 5;
fn read_step(r: &mut Reader<'_>) -> Read<PathStep> {
    if r.kind() == Some(4) {
        r.tuple(2)?;
        return match r.uint()? {
            AMOUNT => Ok(PathStep::Amount { step: read_key(r)? }),
            AMOUNTS => Ok(PathStep::Amounts { step: read_key(r)? }),
            _ => Err(Malformed),
        };
    }
    Ok(match read_key(r)? {
        StepKey::Text { value } => PathStep::Text { value },
        StepKey::Index { value } => PathStep::Index { value },
        StepKey::Bytes { value } => PathStep::Bytes { value },
    })
}
fn read_path(r: &mut Reader<'_>) -> Read<Vec<PathStep>> {
    (0..r.array()?).map(|_| read_step(r)).collect()
}
fn write_step(step: &PathStep, out: &mut Vec<u8>) {
    let mut marked = |mark, key: &StepKey| {
        head(out, 4, 2);
        head(out, 0, mark);
        match key {
            StepKey::Text { value } => write_text(out, value),
            StepKey::Index { value } => value.write(out),
            StepKey::Bytes { value } => write_bytes(out, value),
        }
    };
    match step {
        PathStep::Amount { step } => marked(AMOUNT, step),
        PathStep::Amounts { step } => marked(AMOUNTS, step),
        PathStep::Text { value } => write_text(out, value),
        PathStep::Index { value } => value.write(out),
        PathStep::Bytes { value } => write_bytes(out, value),
    }
}
fn write_path(path: &[PathStep], out: &mut Vec<u8>) {
    head(out, 4, path.len() as u64);
    for step in path {
        write_step(step, out);
    }
}

/// Reads Chronolog's `shown` field on a fact in `run`/`judge` (`batch-messages.ts`).
pub fn read_shown_parts(f: &mut Fields<'_>) -> Read<Vec<ShownPart>> {
    f.maps("shown", read_part)
}
fn read_part(s: &mut Fields<'_>) -> Read<ShownPart> {
    let of_raw = s.raw("of").ok_or(Malformed)?;
    let of = all_of(of_raw, |r| match r.kind() {
        Some(3) => Ok(ShownFrom::Source { name: r.text()?.into() }),
        Some(4) => {
            r.tuple(2)?;
            Ok(ShownFrom::Log { log_id: Id::read(r)?, domain_id: DomainId::read(r)? })
        }
        Some(7) => {
            ensure(!r.some())?;
            Ok(ShownFrom::None {})
        }
        _ => Err(Malformed),
    })?;
    let root: Id = s.get("root")?;
    let through_ms = if s.has("by") {
        Some(s.map("by", |by| {
            let through_ms: u64 = by.get("throughMs")?;
            let _: u64 = by.get("authorityMs")?;
            by.map("step", |st| {
                let _: u64 = st.get("number")?;
                let _: Id = st.get("hash")?;
                Ok(())
            })?;
            let _: u64 = by.get("weight")?;
            Ok(through_ms)
        })?)
    } else {
        None
    };
    let rows = s.maps("rows", |row| {
        let path = all_of(row.raw("path").ok_or(Malformed)?, read_path)?;
        let found_raw = row.raw("found").ok_or(Malformed)?;
        let found = all_of(found_raw, |r| match r.kind() {
            Some(7) => {
                ensure(!r.boolean()?)?;
                Ok(false)
            }
            Some(3) => {
                let _ = r.text()?;
                Ok(true)
            }
            _ => Err(Malformed),
        })?;
        let val_raw = row.raw("value").ok_or(Malformed)?;
        let value = if !found {
            None
        } else {
            // Of a byte string its bytes, and all else as it is written
            Some(all_of(val_raw, |r| if r.kind() == Some(2) { r.bytes() } else { r.any() })?.into())
        };
        let taken_raw = row.raw("taken").ok_or(Malformed)?;
        let taken = all_of(taken_raw, |r| if r.some() { read_path(r).map(Some) } else { Ok(None) })?;
        Ok(ShownEntryRow { path, value, taken })
    })?;
    Ok(ShownPart { of, root, through_ms, rows })
}

/// Writes `shown` parts in Chronolog's `batch-messages.ts` format (for `judge_message` and test hosts).
pub fn write_shown_parts(parts: &[ShownPart], out: &mut Vec<u8>) {
    head(out, 4, parts.len() as u64);
    for p in parts {
        write_part(&p.of, &p.root, p.through_ms, &p.rows, out);
    }
}
fn write_part(of: &ShownFrom, root: &Id, through_ms: Option<u64>, rows: &[ShownEntryRow], out: &mut Vec<u8>) {
    let m = Map::new()
        .put("of", |out| match of {
            ShownFrom::Source { name } => write_text(out, name),
            ShownFrom::Log { log_id, domain_id } => {
                head(out, 4, 2);
                write_bytes(out, log_id);
                write_text(out, domain_id);
            }
            ShownFrom::None {} => out.push(0xf6),
        })
        .bytes("root", root);
    let m = match through_ms {
        Some(through_ms) => m.put("by", |out| {
            Map::new()
                .number("throughMs", through_ms)
                .number("authorityMs", through_ms)
                .put("step", |out| Map::new().number("number", 0).bytes("hash", &[0; 32]).write(out))
                .number("weight", 1)
                .write(out);
        }),
        None => m,
    };
    m.list("rows", rows, |row, out| {
        let rm = Map::new().put("path", |out| write_path(&row.path, out));
        let rm = match &row.value {
            None => rm.value("found", &false).put("value", |out| out.push(0xf6)),
            Some(bytes) => rm.text("found", "value").bytes("value", bytes),
        };
        rm.put("taken", |out| match &row.taken {
            None => out.push(0xf6),
            Some(path) => write_path(path, out),
        })
        .write(out);
    })
    .write(out);
}

/// The place of a row of the ledger that stands at `place`, by its path in the state of its log: `["tree", "<place>/<topic>", <table>]`, and then its key where its table
/// can have several.
pub fn parse_tree_row<'a>(place: &str, path: &'a [PathStep]) -> Option<(Topic, Table, &'a [u8])> {
    let [PathStep::Text { value: top }, PathStep::Text { value: topic }, at @ ..] = path else {
        return None;
    };
    let topic = Topic::read(name_below(place, topic).filter(|_| &**top == "tree")?)?;
    let (table, key): (_, &[u8]) = match at {
        [PathStep::Text { value: table }] => (Table::read(table).filter(|t| t.is_row())?, &[]),
        [PathStep::Text { value: table }, PathStep::Bytes { value: key }] => (Table::read(table).filter(|t| !t.is_row() && *t != Table::Balances)?, key),
        [PathStep::Amounts { step: StepKey::Text { value: table } }, PathStep::Amount { step: StepKey::Bytes { value: key } }] => (Table::read(table).filter(|t| *t == Table::Balances)?, key),
        _ => return None,
    };
    Some((topic, table, key))
}

/// Whether this is the path of that row of a thing's state.
pub fn is_state_row(place: &str, path: &[PathStep], thing: &Id, key: &[u8]) -> bool {
    matches!(parse_tree_row(place, path), Some((Topic::Account(id), Table::State, k)) if id == *thing && k == key)
}

/// What `principal` has of `asset`, if this row says that.
pub fn parse_balance_row(place: &str, row: &ShownEntryRow, principal: &Id, asset: &Id) -> Option<Amount> {
    match parse_tree_row(place, &row.path) {
        Some((Topic::Account(id), Table::Balances, k)) if id == *principal && k == asset => {
            Some(Balance::read(Some(row.value.as_deref()?)).ok()?.amount)
        }
        _ => None,
    }
}

/// Extracts `(thing, key)` if `path` is a state row of an account of the ledger at `place`.
pub fn state_row_at(place: &str, path: &[PathStep]) -> Option<(Id, Rc<[u8]>)> {
    match parse_tree_row(place, path) {
        Some((Topic::Account(id), Table::State, k)) => Some((id, k.into())),
        _ => None,
    }
}
