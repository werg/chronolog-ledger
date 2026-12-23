//! What can be asked of a state, and how a device follows it to keep tables of its own (Spec 05 §5).
use crate::capabilities::{left, MAX_ACTS};
use crate::cbor::{ensure, head, whole, write_bytes, Cbor, Malformed, Read, Reader, MAX_PART_BYTES};
use crate::choice;
use crate::ids::Id;
use crate::kernel::{
    Programs, MAX_ACCOUNTS, MAX_DATUM_BYTES, MAX_DEFINITIONS, MAX_DELTAS, MAX_GUARDS, MAX_IMPORTS, MAX_INPUTS, MAX_OBJECT_RESOURCES, MAX_OUTPUTS, MAX_PROGRAMS,
    MAX_REFS, MAX_REVOCATIONS, MAX_SIGNERS, MAX_STATEMENTS, MAX_USES, MAX_WITHDRAWALS,
};
use crate::messages::Map;
use crate::program::Config;
use crate::rows::{Lying, Named};
use crate::size;
use crate::state::{pair, Fault, Rule, State, Stop, Table, Topic};
use crate::tree::{Part, Tree};
use crate::types::{HeldRef, Once, VersionedObject};
use alloc::{collections::BTreeSet, rc::Rc, vec::Vec};

pub const READ: &str = "ledger/read/1";
pub const ROWS: &str = "ledger/rows/1";

choice! {
    /// Each is about topics that whoever asks has to know: that of a person or a contract, an asset, its supply, a program.
    Question {
        /// In any version. `holder`: whoever has it, as in `HeldRef`.
        Object = "object" { holder: Option<Id> = "holder", object_id: Id = "objectId" },
        Consumed = "consumed" { object: HeldRef = "objectRef" },
        Balance = "balance" { owner: Id = "owner", resource_id: Id = "resourceId" },
        Resource = "resource" { resource_id: Id = "resourceId" },
        Grant = "grant" { giver: Id = "giver", time_ms: u64 = "timeMs", object_id: Id = "objectId" },
        Once = "once" { once: Once = "once" },
        /// `topic`: of the contract or the supply that it was used up for, by name.
        Import = "import" { actor: Id = "actor", topic: Rc<str> = "topic", import_id: Id = "importId" },
        Program = "program" { bytes: bool = "bytes", program: Id = "program" },
        Intention = "intention" { holder: Id = "holder", effect_id: Id = "effectId" },
        Unit = "unit" { unit: Id = "unit", resource_id: Id = "resourceId" },
        /// One that was laid; none once nothing is left in it.
        Row = "row" { id: Id = "rowId" },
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
        Question::Object { holder, object_id } => row(holder.map_or(Topic::Object(*object_id), Topic::Account), Table::Objects, object_id),
        Question::Consumed { object } => row(object.topic(), Table::Consumed, &crate::state::ref_key(&object.object_id, object.version)),
        Question::Import { actor, topic, import_id } => match Topic::read(topic) {
            Some(topic) => row(topic, Table::Imports, &pair(actor, import_id)),
            None => {
                out.push(0xf6);
                Ok(())
            }
        },
        Question::Intention { holder, effect_id } => row(Topic::Account(*holder), Table::Intentions, effect_id),
        Question::Row { id } => row(Topic::Row(*id), Table::Rows, &[]),
        Question::Unit { unit, resource_id } => row(Topic::Supply(*resource_id), Table::Units, unit),
        // Once its marks have made place for later ones, nobody can tell from the state any more whether it was carried out
        Question::Once { once } => {
            let (table, period) = once.table();
            let topic = Topic::Account(once.at);
            let there: Option<u32> = if period.is_some() { state.read(topic, table, &[])? } else { None };
            let tx: Option<Id> = if there == period { state.read(topic, table, &once.id)? } else { None };
            Map::new().maybe("txId", tx.as_ref().map(|id| &id[..])).value("known", &(there <= period)).write(out);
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
        Question::Grant { giver, time_ms, object_id } => {
            let Some(own) = state.grant(giver, object_id)? else {
                out.push(0xf6);
                return Ok(());
            };
            let mut grants = Vec::from([own]);
            for id in grants[0].lineage.clone().iter().rev() {
                // An ancestor outlives whatever comes from it
                grants.extend(state.grant(giver, id)?);
            }
            Map::new().value("grants", &grants).value("left", &left(&grants, *time_ms)).write(out);
            Ok(())
        }
        Question::Program { bytes: true, program } => {
            state.program(program)?.write(out);
            Ok(())
        }
        Question::Program { bytes: false, program } => {
            state.has(Topic::Program(*program), Table::Programs, &[])?.then_some(true).write(out);
            Ok(())
        }
        Question::Limits {} => {
            limits(config, out);
            Ok(())
        }
    }
}
fn limits(config: &Config, out: &mut Vec<u8>) {
    let bounds: [(&'static str, usize); 25] = [
        ("inputs", MAX_INPUTS),
        ("references", MAX_REFS),
        ("outputs", MAX_OUTPUTS),
        ("withdrawals", MAX_WITHDRAWALS),
        ("rows", crate::rows::MAX_ROWS),
        ("takes", crate::rows::MAX_TAKES),
        ("wants", crate::rows::MAX_WANTS),
        ("accounts", MAX_ACCOUNTS),
        ("deltas", MAX_DELTAS),
        ("guards", MAX_GUARDS),
        ("signers", MAX_SIGNERS),
        ("imports", MAX_IMPORTS),
        ("statements", MAX_STATEMENTS),
        ("uses", MAX_USES),
        ("acts", MAX_ACTS),
        ("revocations", MAX_REVOCATIONS),
        ("definitions", MAX_DEFINITIONS),
        ("programs", MAX_PROGRAMS),
        ("datumBytes", MAX_DATUM_BYTES),
        ("objectResources", MAX_OBJECT_RESOURCES),
        ("partBytes", MAX_PART_BYTES),
        // These three hold where a step can be shown to others
        ("stepBytes", size::BOUND),
        ("stepRowBytes", size::ROW),
        ("stepTopicBytes", size::TOPIC),
        ("delegations", crate::types::MAX_DELEGATION_DEPTH as usize),
    ];
    let bounds = |out: &mut Vec<u8>| bounds.into_iter().fold(Map::new(), |map, (name, n)| map.number(name, n as u64)).write(out);
    let map = Map::new().number("maxFuel", config.max_fuel).value("open", &(config.programs == Programs::Open));
    map.value("checkable", &config.checkable.is_some()).put("bounds", bounds).write(out);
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
            // These rows are bytes, and no CBOR
            if self.table == Table::Programs || self.table.has_records() { write_bytes(out, row) } else { out.extend(row) }
        });
        let labels = labels(self.topic.id(), self.table, &self.key, row)?;
        let labels = labels.into_iter().filter(|(_, of)| !of.is_empty()).fold(Map::new(), |map, (name, of)| {
            let of: Vec<Id> = of.into_iter().collect();
            map.value(name, &of)
        });
        Ok(map.bytes("value", &value.encode()).put("labels", |out| labels.write(out)).encode())
    }
    /// Whose it is, or of which asset, and then its key there: an id, or a version of an object.
    fn parts(&self, out: &mut Vec<u8>) {
        head(out, 4, 1 + u64::from(!self.key.is_empty()));
        write_bytes(out, self.topic.id());
        match self.table {
            Table::Consumed => out.extend(&self.key),
            _ if self.key.is_empty() => {}
            _ => write_bytes(out, &self.key),
        }
    }
}

fn labels(topic: &Id, table: Table, key: &[u8], row: &[u8]) -> Read<Vec<(&'static str, BTreeSet<Id>)>> {
    let topic = BTreeSet::from([*topic]);
    Ok(match table {
        Table::Balances => Vec::from([("owner", topic), ("asset", BTreeSet::from([key.try_into().map_err(|_| Malformed)?]))]),
        Table::Definitions | Table::Supply | Table::Units => Vec::from([("asset", topic)]),
        Table::Objects => {
            let o: VersionedObject = crate::cbor::decode(row)?;
            let spec = o.capability.as_ref().map(|c| &c.spec);
            let mut named = BTreeSet::new();
            if o.ownership.program().is_some() {
                whole(&o.datum, |r| ids_in(r, &mut named))?;
            }
            let assets = o.resources.iter().map(|r| r.resource_id).chain(spec.iter().flat_map(|s| s.resources().iter().copied()));
            Vec::from([
                ("owner", o.ownership.principal().copied().into_iter().collect()),
                ("contract", o.ownership.program().copied().into_iter().collect()),
                ("grantor", spec.and_then(|s| s.grantor()).copied().into_iter().collect()),
                ("asset", assets.collect()),
                ("named", named),
            ])
        }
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
        _ => Vec::new(),
    })
}
/// Every string of 32 bytes in the next value, whose form is known to be right.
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
