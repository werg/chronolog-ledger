//! What can be asked of a state, and how a device follows it to keep tables of its own (Spec 05 §5).
use crate::cbor::{ensure, head, whole, write_bytes, Cbor, Malformed, Read, Reader, MAX_PART_BYTES};
use crate::choice;
use crate::freezing::Frozen;
use crate::ids::{admitted_id, frozen_id, Id};
use crate::kernel::{Programs, MAX_DEFINITIONS, MAX_PAYLOAD_BYTES, MAX_PROGRAMS, MAX_SIGNERS, MAX_STATEMENTS};
use crate::messages::Map;
use crate::program::Config;
use crate::rows::{Lying, Named};
use crate::size;
use crate::state::{Fault, Rule, State, Stop, Table, Topic};
use crate::tree::{Part, Tree};
use crate::types::Mark;
use alloc::{collections::BTreeSet, rc::Rc, vec::Vec};

pub const READ: &str = "ledger/read/1";
pub const ROWS: &str = "ledger/rows/1";

choice! {
    /// Each is about topics that whoever asks has to know: that of a person or a contract, an asset, its supply, a program.
    Question {
        Balance = "balance" { owner: Id = "owner", resource_id: Id = "resourceId" },
        Resource = "resource" { resource_id: Id = "resourceId" },
        /// Whether something has happened in a topic, given by its name: that of an account or of a supply.
        Mark = "mark" { mark: Mark = "mark", topic: Rc<str> = "topic" },
        Program = "program" { bytes: bool = "bytes", program: Id = "program" },
        /// A row of a thing's state, or under no key which program it has.
        State = "state" { thing: Id = "thing", key: Rc<[u8]> = "rowKey" },
        /// One that was laid; none once nothing is left in it.
        Row = "row" { id: Id = "rowId" },
        /// Whether somebody is frozen in an asset, or in what a unit of a collection is in rows.
        Frozen = "frozen" { owner: Id = "owner", resource_id: Id = "resourceId" },
        /// Permanent admission record for `(laws, module)`, if admitted.
        Admitted = "admitted" { laws: Id = "laws", module: Id = "module" },
        /// What a member still has for nothing at this time (`fees::standing`), asked for one of their devices.
        Share = "share" { seat: u32 = "seat", now_ms: u64 = "nowMs", device: Id = "device" },
        /// The number after the highest under which this key paid for an entry of somebody else (`fees::Agreed`). That one and the 63 after it are free.
        Agreed = "agreed" { owner: Id = "owner" },
        Limits = "limits" {},
    }
}

/// The answers, as one list in the order of the questions.
pub fn answers(state: &State, config: &Config, questions: &[Question]) -> Rule<Vec<u8>> {
    let mut out = Vec::new();
    head(&mut out, 4, questions.len() as u64);
    for q in questions {
        answer(state, config, q, &mut out)?;
    }
    Ok(out)
}
fn answer(state: &State, config: &Config, q: &Question, out: &mut Vec<u8>) -> Rule<()> {
    // A record is answered as its row has it
    let mut row = |topic, table, key: &[u8]| -> Rule<()> {
        match state.tables.get(&(topic, table, key.to_vec()))? {
            Some(row) => out.extend(row),
            None => out.push(0xf6),
        }
        Ok(())
    };
    match q {
        Question::State { thing, key } => {
            state.said(thing, key)?.write(out);
            Ok(())
        }
        Question::Row { id } => row(Topic::Row(*id), Table::Rows, &[]),
        Question::Frozen { owner, resource_id } => row(Topic::Frozen(frozen_id(owner, resource_id)), Table::Frozen, &[]),
        Question::Admitted { laws, module } => row(Topic::Admitted(admitted_id(laws, module)), Table::Admitted, &[]),
        // Once its marks have made place for later ones, nobody can tell from the state any more whether it was carried out
        Question::Mark { mark, topic } => {
            let (table, period) = mark.table();
            let there: Option<u32> = if let (Some(topic), Some(_)) = (Topic::read(topic), period) { state.read(topic, table, &[])? } else { None };
            let row = Topic::read(topic).map_or(Ok(None), |topic| state.marked(topic, mark))?;
            Map::new().value("mark", &row).value("known", &(there <= period)).write(out);
            Ok(())
        }
        Question::Balance { owner, resource_id } => {
            state.balance(owner, resource_id)?.amount.write(out);
            Ok(())
        }
        Question::Resource { resource_id } => {
            let (definition, supply) = (state.definition(resource_id)?, state.supply(resource_id)?);
            match definition.zip(supply) {
                Some((d, s)) => Map::new().value("definition", &d).value("supply", &s).write(out),
                None => out.push(0xf6),
            }
            Ok(())
        }
        Question::Program { bytes: true, program } => {
            state.program(program)?.write(out);
            Ok(())
        }
        Question::Program { bytes: false, program } => {
            state.has(Topic::Program(*program), Table::Programs, &[])?.write(out);
            Ok(())
        }
        Question::Share { seat, now_ms, device } => {
            crate::fees::standing(state, config.fees.as_ref(), *seat, device, *now_ms)?.write(out);
            Ok(())
        }
        Question::Agreed { owner } => {
            crate::fees::Used::by(state, owner)?.next.write(out);
            Ok(())
        }
        Question::Limits {} => {
            limits(config, out);
            Ok(())
        }
    }
}
fn limits(config: &Config, out: &mut Vec<u8>) {
    let bounds: [(&'static str, usize); 15] = [
        ("asks", crate::ask::MAX_ASKS),
        ("askedRows", crate::ask::MAX_ASKED_ROWS),
        ("programBytes", crate::ask::MAX_PROGRAM_BYTES),
        ("rows", crate::rows::MAX_ROWS),
        ("takes", crate::rows::MAX_TAKES),
        ("wants", crate::rows::MAX_WANTS),
        ("signers", MAX_SIGNERS),
        ("statements", MAX_STATEMENTS),
        ("definitions", MAX_DEFINITIONS),
        ("programs", MAX_PROGRAMS),
        ("payloadBytes", MAX_PAYLOAD_BYTES),
        ("partBytes", MAX_PART_BYTES),
        // These three hold where a step can be shown to others
        ("stepBytes", size::BOUND),
        ("stepRowBytes", size::ROW),
        ("stepTopicBytes", size::TOPIC),
    ];
    let bounds = |out: &mut Vec<u8>| bounds.into_iter().fold(Map::new(), |map, (name, n)| map.number(name, n as u64)).write(out);
    let map = Map::new().number("maxFuel", config.max_fuel).value("open", &(config.programs == Programs::Open));
    map.value("checkable", &config.checkable.is_some()).value("fees", &config.fees).put("bounds", bounds).write(out);
}

/// Rows of one answer, and the bytes after which it is full.
const MAX_ROWS: usize = 1024;
const MAX_BYTES: usize = 4 << 20;

struct Row {
    topic: Topic,
    table: Table,
    key: Vec<u8>,
    row: Option<Vec<u8>>,
}
/// How far a device has been told what changed in a topic.
pub struct Following {
    pub topic: Topic,
    from: Option<Id>,
    to: Option<Id>,
    /// The place after which to go on.
    after: Option<Id>,
    is_done: bool,
    /// What the next answer has so far.
    rows: Vec<Row>,
}
impl Following {
    pub fn new(topic: Topic, from: Option<Id>, to: Option<Id>) -> Self {
        Self { topic, from, to, after: None, is_done: false, rows: Vec::new() }
    }
    pub fn is_done(&self) -> bool {
        self.is_done
    }
    /// The next answer, or what has to be loaded for it.
    pub fn part(&mut self, tree: &mut Tree) -> Rule<Result<Vec<u8>, Vec<Id>>> {
        let states = tree.state(self.from.as_ref()).and_then(|was| Ok((was, tree.state(self.to.as_ref())?)));
        let mut bytes: usize = self.rows.iter().map(Row::size).sum();
        while !self.is_done && self.rows.len() < MAX_ROWS && bytes < MAX_BYTES {
            // A few at a time, since nobody knows how long they are
            let most = (MAX_ROWS - self.rows.len()).min(64);
            match states.clone().and_then(|(was, is)| tree.differ(was, is, self.after.as_ref(), most)) {
                Ok(Part::Lacking(all)) => return Ok(Err(all)),
                Err(Stop::Fault(Fault::Missing(_, digest))) => return Ok(Err(Vec::from([digest]))),
                Err(stop) => return Err(stop),
                Ok(Part::Rows(rows, more)) => {
                    let rows = rows.into_iter().map(|((table, key), row)| Row { topic: self.topic, table, key, row });
                    self.rows.extend(rows.inspect(|row| bytes += row.size()));
                    self.after = more;
                    self.is_done = more.is_none();
                }
            }
        }
        let rows = core::mem::take(&mut self.rows);
        // What cannot be filed was not written by this program
        let filed: Vec<_> = rows.iter().map(Row::filed).collect::<Read<_>>().map_err(|_| Stop::Fault(Fault::State("rows")))?;
        Ok(Ok(Map::of("rows").value("last", &self.is_done).list("rows", &filed, |row, out| out.extend(row)).encode()))
    }
}

impl Row {
    fn size(&self) -> usize {
        self.key.len() + self.row.as_ref().map_or(0, Vec::len)
    }
    /// As the answer has it, under everything by which somebody may look for it.
    fn filed(&self) -> Read<Vec<u8>> {
        // With its topic, since a device has the rows of many in one table
        let map = Map::new().text("table", self.table.name()).bytes("key", &[&self.topic.id()[..], &self.key].concat());
        let Some(row) = &self.row else {
            return Ok(map.put("labels", |out| head(out, 5, 0)).encode());
        };
        let value = Map::new().put("key", |out| self.parts(out)).put("row", |out| {
            if self.table.has_bytes() { write_bytes(out, row) } else { out.extend(row) }
        });
        let labels = labels(self.topic.id(), self.table, &self.key, row)?;
        let labels = labels.into_iter().filter(|(_, of)| !of.is_empty()).fold(Map::new(), |map, (name, of)| {
            let of: Vec<Id> = of.into_iter().collect();
            map.value(name, &of)
        });
        Ok(map.bytes("value", &value.encode()).put("labels", |out| labels.write(out)).encode())
    }
    /// Whose it is, or of which asset, and then its key there: an id.
    fn parts(&self, out: &mut Vec<u8>) {
        head(out, 4, 1 + u64::from(!self.key.is_empty()));
        write_bytes(out, self.topic.id());
        if !self.key.is_empty() {
            write_bytes(out, &self.key);
        }
    }
}

fn labels(topic: &Id, table: Table, key: &[u8], row: &[u8]) -> Read<Vec<(&'static str, BTreeSet<Id>)>> {
    let topic = BTreeSet::from([*topic]);
    Ok(match table {
        Table::Balances => Vec::from([("owner", topic), ("asset", BTreeSet::from([key.try_into().map_err(|_| Malformed)?]))]),
        Table::Definitions | Table::Supply => Vec::from([("asset", topic)]),
        // Which program a thing has (32 bytes, or 64 bytes with laws hash)
        Table::State if key.is_empty() => {
            let program: Id = row.get(..32).and_then(|b| b.try_into().ok()).ok_or(Malformed)?;
            let mut out = Vec::from([("thing", topic), ("program", BTreeSet::from([program]))]);
            if row.len() == 64 {
                let laws: Id = row[32..64].try_into().map_err(|_| Malformed)?;
                out.push(("laws", BTreeSet::from([laws])));
            } else if row.len() != 32 {
                return Err(Malformed);
            }
            out
        }
        // Whom its state names, if that is written so that one can tell
        Table::State => {
            let mut named = BTreeSet::new();
            if whole(row, |r| ids_in(r, &mut named)).is_err() {
                named.clear();
            }
            Vec::from([("thing", topic), ("named", named)])
        }
        // The units of a collection, also those that were destroyed
        Table::Marks if key.first() == Some(&Mark::UNIT) => Vec::from([("asset", topic)]),
        // Whoever its terms name finds it too
        Table::Rows => {
            let r: Lying = crate::cbor::decode(row)?;
            let named = [&r.laid.terms.by, &r.laid.terms.only].into_iter().filter_map(|n| if let Some(Named::One { id }) = n { Some(*id) } else { None });
            Vec::from([
                ("owner", BTreeSet::from([r.owner])),
                ("asset", BTreeSet::from([r.resource_id])),
                ("price", BTreeSet::from([r.laid.terms.of])),
                ("named", named.collect()),
            ])
        }
        // Whoever is frozen finds it, and whoever wants to know who is
        Table::Frozen => {
            let f: Frozen = crate::cbor::decode(row)?;
            Vec::from([("owner", BTreeSet::from([f.owner])), ("asset", BTreeSet::from([f.resource_id]))])
        }
        Table::Admitted if key.is_empty() => Vec::from([("admitted", topic)]),
        _ => Vec::new(),
    })
}
/// Every string of 32 bytes in the next value.
fn ids_in(r: &mut Reader, out: &mut BTreeSet<Id>) -> Read<()> {
    match r.kind() {
        Some(2) => {
            out.extend(Id::try_from(r.bytes()?).ok());
            Ok(())
        }
        Some(4) => (0..r.array()?).try_for_each(|_| ids_in(r, out)),
        Some(5) => (0..r.map()?).try_for_each(|_| {
            r.text()?;
            ids_in(r, out)
        }),
        kind => {
            ensure(kind.is_some())?;
            r.any().map(|_| ())
        }
    }
}
