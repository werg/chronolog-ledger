//! Rows of another log that Chronolog checked before this program ran (`docs/SHOWN.md`).
//!
//! Chronolog verifies the other log's steps, votes, source rule (`setSource`), Merkle proofs, and once-marks
//! (`taker`) before calling the ledger. Here are only the checked values handed to the rules and to contracts,
//! plus helpers for reading Ledger rows under `["tree", <topic>, <tableTag || key>]`.
use crate::cbor::{all_of, encode, ensure, head, write_bytes, write_text, Cbor, Malformed, Read, Reader};
use crate::ids::{Amount, DomainId, Id};
use crate::messages::{Fields, Map};
use crate::state::{Balance, Table, Topic};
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
    /// One step in a Chronolog state-tree path.
    PathStep {
        Text = "text" { value: Rc<str> = "value" },
        Index = "index" { value: u64 = "value" },
        Bytes = "bytes" { value: Rc<[u8]> = "value" },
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

/// What the log itself says of its people, for whoever pays (`fees.rs`). No contract sees it, and the transaction says nothing of it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Right {
    pub through_ms: u64,
    pub rows: Vec<ShownEntryRow>,
}
/// The domain of a log's own record.
const AUTHORITY: &str = "authority";

/// How many bytes a transaction shows: as many as each thing that is asked is given of it.
pub fn size(shown: &[ShownPart]) -> usize {
    if shown.is_empty() { 0 } else { encode(&shown.to_vec()).len() }
}

/// Reads a single Chronolog path step (CBOR text, uint, or bytes).
fn read_step(r: &mut Reader<'_>) -> Read<PathStep> {
    match r.kind() {
        Some(0) => Ok(PathStep::Index { value: r.uint()? }),
        Some(2) => Ok(PathStep::Bytes { value: r.bytes()?.into() }),
        Some(3) => Ok(PathStep::Text { value: r.text()?.into() }),
        _ => Err(Malformed),
    }
}
fn read_path(r: &mut Reader<'_>) -> Read<Vec<PathStep>> {
    (0..r.array()?).map(|_| read_step(r)).collect()
}
fn write_step(step: &PathStep, out: &mut Vec<u8>) {
    match step {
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
/// Of the log's own domains it takes one part, of the log's record, which is for whoever pays.
pub fn read_shown_parts(f: &mut Fields<'_>) -> Read<(Vec<ShownPart>, Option<Right>)> {
    let (mut shown, mut own) = (Vec::new(), None);
    for (of, root, through_ms, rows) in f.maps("shown", read_part)? {
        match of {
            Some(of) => shown.push(ShownPart { of, root, through_ms, rows }),
            None => ensure(own.replace(Right { through_ms: through_ms.ok_or(Malformed)?, rows }).is_none())?,
        }
    }
    Ok((shown, own))
}
/// None as whose it is: the log's own record.
type ReadPart = (Option<ShownFrom>, Id, Option<u64>, Vec<ShownEntryRow>);
fn read_part(s: &mut Fields<'_>) -> Read<ReadPart> {
    let of_raw = s.raw("of").ok_or(Malformed)?;
    let of = all_of(of_raw, |r| match r.kind() {
        Some(3) => Ok(Some(ShownFrom::Source { name: r.text()?.into() })),
        Some(4) => {
            r.tuple(2)?;
            if r.kind() == Some(3) {
                ensure(r.text()? == "self" && r.text()? == AUTHORITY)?;
                return Ok(None);
            }
            Ok(Some(ShownFrom::Log { log_id: Id::read(r)?, domain_id: DomainId::read(r)? }))
        }
        Some(7) => {
            ensure(!r.some())?;
            Ok(Some(ShownFrom::None {}))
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
            // Ledger rows are stored as CBOR byte strings; keep raw bytes for byte strings and raw CBOR otherwise.
            Some(all_of(val_raw, |r| if r.kind() == Some(2) { r.bytes() } else { r.any() })?.into())
        };
        let taken_raw = row.raw("taken").ok_or(Malformed)?;
        let taken = all_of(taken_raw, |r| if r.some() { read_path(r).map(Some) } else { Ok(None) })?;
        Ok(ShownEntryRow { path, value, taken })
    })?;
    Ok((of, root, through_ms, rows))
}

/// Writes `shown` parts in Chronolog's `batch-messages.ts` format (for `judge_message` and test hosts). `right`: what the log says itself, after the others.
pub fn write_shown_parts(parts: &[ShownPart], right: Option<&Right>, out: &mut Vec<u8>) {
    head(out, 4, parts.len() as u64 + u64::from(right.is_some()));
    for p in parts {
        write_part(Some(&p.of), &p.root, p.through_ms, &p.rows, out);
    }
    if let Some(right) = right {
        write_part(None, &[0; 32], Some(right.through_ms), &right.rows, out);
    }
}
fn write_part(of: Option<&ShownFrom>, root: &Id, through_ms: Option<u64>, rows: &[ShownEntryRow], out: &mut Vec<u8>) {
    let m = Map::new()
        .put("of", |out| match of {
            Some(ShownFrom::Source { name }) => write_text(out, name),
            Some(ShownFrom::Log { log_id, domain_id }) => {
                head(out, 4, 2);
                write_bytes(out, log_id);
                write_text(out, domain_id);
            }
            Some(ShownFrom::None {}) => out.push(0xf6),
            None => {
                head(out, 4, 2);
                write_text(out, "self");
                write_text(out, AUTHORITY);
            }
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
            // In the log's own record all but its records of 64 bytes are plain values
            Some(value) if of.is_none() && value.len() != 64 => rm.text("found", "value").put("value", |out| out.extend_from_slice(value)),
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

/// Parses a Ledger domain-tree path `["tree", "<topic>", bytes([tableTag, ...key])]` into `(Topic, Table, key)`.
pub fn parse_tree_row(path: &[PathStep]) -> Option<(Topic, Table, &[u8])> {
    let [PathStep::Text { value: top }, PathStep::Text { value: topic_name }, PathStep::Bytes { value: slot }] = path else {
        return None;
    };
    if &**top != "tree" {
        return None;
    }
    let (&tag, key) = slot.split_first()?;
    let topic = Topic::read(topic_name)?;
    let table = Table::of(tag)?;
    Some((topic, table, key))
}

/// Matches a `["tree", "account/<id>", bytes([Table::State, ...key])]` row for `thing` and `key`.
pub fn is_state_row(path: &[PathStep], thing: &Id, key: &[u8]) -> bool {
    matches!(parse_tree_row(path), Some((Topic::Account(id), Table::State, k)) if id == *thing && k == key)
}

/// Matches a `["tree", "account/<principal>", bytes([Table::Balances, ...asset])]` row and decodes its balance.
pub fn parse_balance_row(row: &ShownEntryRow, principal: &Id, asset: &Id) -> Option<Amount> {
    match parse_tree_row(&row.path) {
        Some((Topic::Account(id), Table::Balances, k)) if id == *principal && k == asset => {
            let bytes = row.value.as_deref()?;
            let b = Balance::read(Some(bytes)).ok()?;
            (b.amount > Amount::ZERO && b.amount.is_u128()).then_some(b.amount)
        }
        _ => None,
    }
}

/// Extracts `(thing, key)` if `path` is a state row of an account.
pub fn state_row_at(path: &[PathStep]) -> Option<(Id, Rc<[u8]>)> {
    match parse_tree_row(path) {
        Some((Topic::Account(id), Table::State, k)) => Some((id, k.into())),
        _ => None,
    }
}
