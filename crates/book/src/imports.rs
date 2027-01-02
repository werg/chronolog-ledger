//! Rows of another log that Chronolog checked before this program ran (`docs/SHOWN.md`).
//!
//! Chronolog verifies the other log's steps, votes, source rule (`setSource`), Merkle proofs, and once-marks
//! (`taker`) before calling the ledger. Here are only the checked values handed to rules and contracts,
//! plus helpers for reading a book's rows under:
//! - full domain tree: `["tree", ...domain_segments, "book", ...topic_segments, "", ...table_and_key]`
//! - book branch root: `[...topic_segments, "", ...table_and_key]`
use crate::cbor::{all_of, encode, ensure, head, write_bytes, write_text, Cbor, Malformed, Read, Reader};
use crate::ids::{Amount, DomainId, Id};
use crate::maps::{Fields, Map};
use crate::state::{Balance, Table, Topic};
use crate::{choice, record};
use alloc::{rc::Rc, string::String, vec::Vec};

choice! {
    /// Whose word for the root Chronolog checked.
    ShownFrom {
        /// A source configured on this domain (`setSource`).
        Source = "source" { name: Rc<str> = "name" },
        /// A log that introduced itself without a source record.
        Log = "log" { log_id: Id = "logId", domain_id: DomainId = "domainId" },
        /// Another domain of this very log (`['self', domainId]`).
        SelfDomain = "self" { domain_id: DomainId = "domainId" },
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
    /// Checked metadata of a verified zero-knowledge STARK proof attached to a shown part (`proof: ['zk', ...]`).
    ShownZk {
        to: u64 = "to",
        mark: Id = "mark",
        depth: u64 = "depth",
        least: Amount = "least",
        scope: Id = "scope",
        shape: Rc<str> = "shape",
        taken: Option<Vec<PathStep>> = "taken",
        msg_kind: u64 = "msgKind",
        purpose: Rc<[u8]> = "purpose",
        list_root: Id = "listRoot",
        verifier: Rc<str> = "verifier",
        anchor_path: Vec<PathStep> = "anchorPath",
        cohorts_mask: u64 = "cohortsMask",
        valid_at_minute: u64 = "validAtMinute",
        secret_before_minute: u64 = "secretBeforeMinute",
        member_since_max_minute: u64 = "memberSinceMaxMinute",
    }
}

/// One checked shown part on a fact.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShownPart {
    pub of: ShownFrom,
    pub root: Id,
    pub rows: Vec<ShownEntryRow>,
    /// Up to when the other state has everything; None where `of` is `None`.
    pub through_ms: Option<u64>,
    /// Present when this shown part carried a verified zero-knowledge STARK proof (`proof: ['zk', ...]`).
    pub zk: Option<ShownZk>,
}
impl Cbor for ShownPart {
    const SHAPE: crate::described::Shape = crate::described::Shape::Any;
    fn write(&self, out: &mut Vec<u8>) {
        // Canonical map key order by (len, lex): "of" (2), ["zk" (2)], "root" (4), "rows" (4), "throughMs" (9)
        head(out, 5, if self.zk.is_some() { 5 } else { 4 });
        write_text(out, "of");
        self.of.write(out);
        if let Some(zk) = &self.zk {
            write_text(out, "zk");
            zk.write(out);
        }
        write_text(out, "root");
        self.root.write(out);
        write_text(out, "rows");
        self.rows.write(out);
        write_text(out, "throughMs");
        self.through_ms.write(out);
    }
    fn read(r: &mut Reader<'_>) -> Read<Self> {
        let n = r.map()?;
        ensure(n == 4 || n == 5)?;
        ensure(r.text()? == "of")?;
        let of = ShownFrom::read(r)?;
        let zk = if n == 5 {
            ensure(r.text()? == "zk")?;
            Some(ShownZk::read(r)?)
        } else {
            None
        };
        ensure(r.text()? == "root")?;
        let root = Id::read(r)?;
        ensure(r.text()? == "rows")?;
        let rows = Vec::<ShownEntryRow>::read(r)?;
        ensure(r.text()? == "throughMs")?;
        let through_ms = Option::<u64>::read(r)?;
        Ok(Self { of, root, rows, through_ms, zk })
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

/// Reads Chronolog's `shown` field on a fact in `admit`/`run`/`settle`/`judge` (`batch-messages.ts`).
pub fn read_shown_parts(f: &mut Fields<'_>) -> Read<Vec<ShownPart>> {
    f.maps("shown", read_part)
}
fn read_cbor_amount(r: &mut Reader<'_>) -> Read<Amount> {
    match r.kind() {
        Some(0) => Ok(Amount::of(r.uint()?)),
        Some(6) => {
            ensure(r.tag()? == 2)?;
            let b = r.bytes()?;
            ensure(!b.is_empty() && b[0] != 0 && b.len() <= 32)?;
            let mut pad = [0u8; 32];
            pad[32 - b.len()..].copy_from_slice(b);
            let amt = Amount(pad);
            ensure(pad[..24] != [0; 24])?;
            Ok(amt)
        }
        _ => Err(Malformed),
    }
}

fn write_cbor_amount(a: &Amount, out: &mut Vec<u8>) {
    if a.0[..24] == [0; 24] {
        let mut lo = [0u8; 8];
        lo.copy_from_slice(&a.0[24..]);
        u64::from_be_bytes(lo).write(out);
    } else {
        let start = a.0.iter().position(|&b| b != 0).unwrap_or(32);
        head(out, 6, 2);
        write_bytes(out, &a.0[start..]);
    }
}

fn read_part(s: &mut Fields<'_>) -> Read<ShownPart> {
    let of_raw = s.raw("of").ok_or(Malformed)?;
    let of = all_of(of_raw, |r| match r.kind() {
        Some(3) => Ok(ShownFrom::Source { name: r.text()?.into() }),
        Some(4) => {
            r.tuple(2)?;
            if r.kind() == Some(3) {
                ensure(r.text()? == "self")?;
                Ok(ShownFrom::SelfDomain { domain_id: DomainId::read(r)? })
            } else {
                Ok(ShownFrom::Log { log_id: Id::read(r)?, domain_id: DomainId::read(r)? })
            }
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
            Some(all_of(val_raw, |r| if r.kind() == Some(2) { r.bytes() } else { r.any() })?.into())
        };
        let taken_raw = row.raw("taken").ok_or(Malformed)?;
        let taken = all_of(taken_raw, |r| if r.some() { read_path(r).map(Some) } else { Ok(None) })?;
        Ok(ShownEntryRow { path, value, taken })
    })?;
    let zk = if s.has("zk") {
        Some(s.map("zk", |z| {
            let verifier: Rc<str> = z.text("verifier")?.into();
            let shape: Rc<str> = z.text("shape")?.into();
            let anchor_path = all_of(z.raw("anchorPath").ok_or(Malformed)?, read_path)?;
            let depth: u64 = z.get("depth")?;
            let list_root: Id = z.get("listRoot")?;
            let mark: Id = z.get("mark")?;
            let scope: Id = z.get("scope")?;
            let cohorts_mask: u64 = z.get("cohortsMask")?;
            let valid_at_minute: u64 = z.get("validAtMinute")?;
            let secret_before_minute: u64 = z.get("secretBeforeMinute")?;
            let member_since_max_minute: u64 = z.get("memberSinceMaxMinute")?;
            let least = all_of(z.raw("least").ok_or(Malformed)?, read_cbor_amount)?;
            let msg_kind: u64 = z.get("msgKind")?;
            let to: u64 = z.get("to")?;
            let purpose: Rc<[u8]> = z.bytes("purpose")?.into();
            let taken_raw = z.raw("taken").ok_or(Malformed)?;
            let taken = all_of(taken_raw, |r| if r.some() { read_path(r).map(Some) } else { Ok(None) })?;
            Ok(ShownZk {
                verifier, shape, anchor_path, depth, list_root, mark, scope,
                cohorts_mask, valid_at_minute, secret_before_minute, member_since_max_minute, least, msg_kind, to, purpose, taken,
            })
        })?)
    } else {
        None
    };
    Ok(ShownPart { of, root, through_ms, rows, zk })
}

/// Writes `shown` parts in Chronolog's `batch-messages.ts` format.
pub fn write_shown_parts(parts: &[ShownPart], out: &mut Vec<u8>) {
    head(out, 4, parts.len() as u64);
    for p in parts {
        write_part(&p.of, &p.root, p.through_ms, &p.rows, p.zk.as_ref(), out);
    }
}
fn write_part(of: &ShownFrom, root: &Id, through_ms: Option<u64>, rows: &[ShownEntryRow], zk: Option<&ShownZk>, out: &mut Vec<u8>) {
    let m = Map::new()
        .put("of", |out| match of {
            ShownFrom::Source { name } => write_text(out, name),
            ShownFrom::Log { log_id, domain_id } => {
                head(out, 4, 2);
                write_bytes(out, log_id);
                write_text(out, domain_id);
            }
            ShownFrom::SelfDomain { domain_id } => {
                head(out, 4, 2);
                write_text(out, "self");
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
    let m = m.list("rows", rows, |row, out| {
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
    });
    let m = match zk {
        Some(z) => m.put("zk", |out| {
            Map::new()
                .text("verifier", &z.verifier)
                .text("shape", &z.shape)
                .put("anchorPath", |out| write_path(&z.anchor_path, out))
                .number("depth", z.depth)
                .bytes("listRoot", &z.list_root)
                .bytes("mark", &z.mark)
                .bytes("scope", &z.scope)
                .number("cohortsMask", z.cohorts_mask)
                .number("validAtMinute", z.valid_at_minute)
                .number("secretBeforeMinute", z.secret_before_minute)
                .number("memberSinceMaxMinute", z.member_since_max_minute)
                .put("least", |out| write_cbor_amount(&z.least, out))
                .number("msgKind", z.msg_kind)
                .number("to", z.to)
                .bytes("purpose", &z.purpose)
                .put("taken", |out| match &z.taken {
                    None => out.push(0xf6),
                    Some(path) => write_path(path, out),
                })
                .write(out);
        }),
        None => m,
    };
    m.write(out);
}

/// Parse `[...topic_segments, "", ...table_and_key]` relative to the `book` branch root.
pub fn parse_branch_row<'a>(path: &'a [PathStep]) -> Option<(Topic, Table, &'a [u8])> {
    let sep = path.iter().position(|s| matches!(s, PathStep::Text { value } if value.is_empty()))?;
    let mut name = String::new();
    for (i, step) in path[..sep].iter().enumerate() {
        let PathStep::Text { value } = step else { return None };
        if i > 0 {
            name.push('/');
        }
        name.push_str(value);
    }
    let topic = Topic::read(&name)?;
    let at = &path[sep + 1..];
    if matches!(topic, Topic::State(_)) {
        let [PathStep::Bytes { value: key }] = at else { return None };
        return Some((topic, Table::State, key));
    }
    let (table, key): (_, &[u8]) = match at {
        [PathStep::Text { value: table }] => (Table::read(table).filter(|t| t.is_row())?, &[]),
        [PathStep::Text { value: table }, PathStep::Bytes { value: key }] => {
            (Table::read(table).filter(|t| !t.is_row() && *t != Table::Balances && *t != Table::State)?, key)
        }
        [PathStep::Amounts { step: StepKey::Text { value: table } }, PathStep::Amount { step: StepKey::Bytes { value: key } }] => {
            (Table::read(table).filter(|t| *t == Table::Balances)?, key)
        }
        _ => return None,
    };
    Some((topic, table, key))
}

/// Parse a hierarchical domain-tree path `["tree", ...place_segments, "book", ...topic_segments, "", ...table_and_key]`
/// (or a `book` branch-root path when `place` is `""` and `path` does not start with `"tree"`).
pub fn parse_tree_row<'a>(place: &str, path: &'a [PathStep]) -> Option<(Topic, Table, &'a [u8])> {
    let rest = match path.first() {
        Some(PathStep::Text { value }) if &**value == "tree" => {
            let mut slice = &path[1..];
            if !place.is_empty() && place != "/" {
                for seg in place.split('/').filter(|s| !s.is_empty()) {
                    let Some(PathStep::Text { value }) = slice.first() else { return None };
                    if &**value != seg {
                        return None;
                    }
                    slice = &slice[1..];
                }
            }
            // The book lives at `<place>/book`
            let Some(PathStep::Text { value }) = slice.first() else { return None };
            if &**value != "book" {
                return None;
            }
            &slice[1..]
        }
        _ => path,
    };
    parse_branch_row(rest)
}

/// Whether this is the path of that row of a contract's state (`book/state/<id>`).
pub fn is_state_row(place: &str, path: &[PathStep], at: &Id, key: &[u8]) -> bool {
    matches!(parse_tree_row(place, path), Some((Topic::State(id), Table::State, k)) if id == *at && k == key)
}

/// What `principal` has of `asset`, if this row says that (`book/account/<principal>`).
pub fn parse_balance_row(place: &str, row: &ShownEntryRow, principal: &Id, asset: &Id) -> Option<Amount> {
    match parse_tree_row(place, &row.path) {
        Some((Topic::Account(id), Table::Balances, k)) if id == *principal && k == asset => {
            Some(Balance::read(Some(row.value.as_deref()?)).ok()?.amount)
        }
        _ => None,
    }
}

/// Extracts `(account, key)` if `path` is a state row of a contract under `book/state/<id>`.
pub fn state_row_at(place: &str, path: &[PathStep]) -> Option<(Id, Rc<[u8]>)> {
    match parse_tree_row(place, path) {
        Some((Topic::State(id), Table::State, k)) => Some((id, k.into())),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cbor::decode;
    use alloc::vec;

    fn sample_zk(least: Amount, taken: Option<Vec<PathStep>>) -> ShownZk {
        ShownZk {
            verifier: "plonky3/v1".into(),
            shape: "lasting".into(),
            anchor_path: vec![PathStep::Text { value: "seats".into() }],
            depth: 12,
            list_root: [0x11; 32],
            mark: [0x22; 32],
            scope: [0x33; 32],
            cohorts_mask: 1u64 << 3,
            valid_at_minute: 29_000_000,
            secret_before_minute: 28_900_000,
            member_since_max_minute: 28_800_000,
            least,
            msg_kind: 0,
            to: 0,
            purpose: [0x44; 32].as_slice().into(),
            taken,
        }
    }

    fn chronolog_zk_map(z: &ShownZk, include_u_b: bool, extra_field: bool) -> Map {
        let mut m = Map::new()
            .text("verifier", &z.verifier)
            .text("shape", &z.shape)
            .put("anchorPath", |out| write_path(&z.anchor_path, out))
            .number("depth", z.depth)
            .bytes("listRoot", &z.list_root)
            .bytes("mark", &z.mark)
            .bytes("scope", &z.scope)
            .number("cohortsMask", z.cohorts_mask)
            .number("validAtMinute", z.valid_at_minute)
            .put("least", |out| write_cbor_amount(&z.least, out))
            .number("msgKind", z.msg_kind)
            .number("to", z.to)
            .bytes("purpose", &z.purpose)
            .put("taken", |out| match &z.taken {
                None => out.push(0xf6),
                Some(path) => write_path(path, out),
            });
        if include_u_b {
            m = m
                .number("secretBeforeMinute", z.secret_before_minute)
                .number("memberSinceMaxMinute", z.member_since_max_minute);
        }
        if extra_field {
            m = m.number("unexpectedExtraField", 1);
        }
        m
    }

    fn wrap_fact_shown(zk_map: Map) -> Vec<u8> {
        let part = Map::new()
            .put("of", |out| {
                head(out, 4, 2);
                write_text(out, "self");
                write_text(out, "authority");
            })
            .bytes("root", &[0xaa; 32])
            .put("by", |out| {
                Map::new()
                    .number("throughMs", 1_700_000_000_000)
                    .number("authorityMs", 1_700_000_000_000)
                    .put("step", |out| Map::new().number("number", 7).bytes("hash", &[0xbb; 32]).write(out))
                    .number("weight", 3)
                    .write(out);
            })
            .list("rows", &[] as &[ShownEntryRow], |_, _| {})
            .put("zk", |out| zk_map.write(out));
        Map::new()
            .put("shown", |out| {
                head(out, 4, 1);
                part.write(out);
            })
            .encode()
    }

    #[test]
    fn reads_and_roundtrips_all_16_zk_fields_from_chronolog() {
        let big_least = Amount::from_u128((1u128 << 80) + 42);
        for (least, taken) in [
            (Amount::ZERO, None),
            (Amount::of(250_000), Some(vec![PathStep::Text { value: "taker".into() }, PathStep::Index { value: 1 }])),
            (big_least, None),
        ] {
            let zk = sample_zk(least, taken);
            let raw = wrap_fact_shown(chronolog_zk_map(&zk, true, false));
            let mut fields = Fields::open(&raw).expect("valid canonical CBOR");
            let parts = read_shown_parts(&mut fields).expect("all 16 Chronolog zk fields must be read");
            fields.end().expect("no trailing fields");
            assert_eq!(parts.len(), 1);
            let p = &parts[0];
            assert_eq!(p.of, ShownFrom::SelfDomain { domain_id: DomainId::new("authority").unwrap() });
            assert_eq!(p.root, [0xaa; 32]);
            assert_eq!(p.through_ms, Some(1_700_000_000_000));
            assert_eq!(p.zk.as_ref(), Some(&zk));
            assert_eq!(p.zk.as_ref().unwrap().secret_before_minute, 28_900_000);
            assert_eq!(p.zk.as_ref().unwrap().member_since_max_minute, 28_800_000);

            // Round-trip through write_shown_parts -> read_shown_parts
            let written = Map::new().put("shown", |out| write_shown_parts(&parts, out)).encode();
            let mut fields2 = Fields::open(&written).unwrap();
            let parts2 = read_shown_parts(&mut fields2).unwrap();
            fields2.end().unwrap();
            assert_eq!(parts2, parts);

            // Round-trip through ledger CBOR Cbor impl
            let cbor = encode(p);
            let decoded: ShownPart = decode(&cbor).unwrap();
            assert_eq!(decoded, *p);
        }
    }

    #[test]
    fn refuses_zk_with_only_14_fields_or_extra_fields() {
        let zk = sample_zk(Amount::ZERO, None);
        // 14 fields (missing secretBeforeMinute and memberSinceMaxMinute) -> refused
        let raw_14 = wrap_fact_shown(chronolog_zk_map(&zk, false, false));
        let mut f14 = Fields::open(&raw_14).unwrap();
        assert!(read_shown_parts(&mut f14).is_err());

        // 17 fields (unknown extra field) -> refused by Fields::whole
        let raw_17 = wrap_fact_shown(chronolog_zk_map(&zk, true, true));
        let mut f17 = Fields::open(&raw_17).unwrap();
        assert!(read_shown_parts(&mut f17).is_err());
    }
}
