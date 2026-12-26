//! How large a step is for somebody who has to be shown it (Spec 07 §7.2): counted from the topics and rows it names at the most they can take, so
//! that nobody else can make it larger by what they keep beside them.
//!
//! The kernel reads rows only through what is counted here. One that was forgotten is a fault, and never a silent read.
use crate::admission::{commit_key, AdmissionAct, MAX_ADMISSION_ROW_BYTES};
use crate::ask::{laid_place, thing_of, MAX_VALUE_BYTES};
use crate::cbor::place;
use crate::fees::FeeSchedule;
use crate::ids::{admitted_id, lane_row_id, row_id, thing_id, Id};
use crate::rows::{Goes, Source, MAX_LANES};
use crate::state::{Add, Fault, Key, Rule, State, Stop, Table, Tables, Topic, Writes};
use crate::supply::Supply;
use crate::topics::{supplies, Named, Uses};
use crate::types::{IntentBody, Mark};
use alloc::{collections::BTreeMap, vec::Vec};

/// The most a step of a checkable ledger may take.
pub const BOUND: usize = 512 * 1024;
/// The way to one row, crowded at each of its 256 levels, with the key of its place in a private state.
pub const ROW: usize = 9_030;
/// The way to a topic among all, just as crowded, with its name, its root before and after, and the key of its own top.
pub const TOPIC: usize = 9_300;

/// The most a row of a table can take (Spec 05 §1). Of a program it is what is there.
pub fn greatest(table: Table) -> usize {
    match table {
        Table::Balances => 17,
        Table::Definitions => 444,
        Table::Devices => 64,
        Table::Marks | Table::MarksEven | Table::MarksOdd => 40,
        Table::Supply => 138,
        Table::Rows => 817,
        Table::State => MAX_VALUE_BYTES + 3,
        Table::Programs => 0,
        Table::Admitted => MAX_ADMISSION_ROW_BYTES,
        Table::Work => 16,
    }
}

/// What judging takes beside the nodes of the state (`conformance/work.test.ts` measures it).
const JUDGING: u64 = 16 << 20;
/// What a byte of the payload takes, once it is taken apart.
const BYTE_ROOM: u64 = 8;
/// A row with all nodes above it, old and new: five, each at most 48 KiB with what is noted of its parts, and what the row says (`oracle/tests/room.rs`
/// measures it). A topic of 300,000 rows has four, and each further one takes some 60 times as many rows, or keys whose places agree in 60 bits more. A
/// host that finds even less gives a fact that is alone twice its share.
pub const ROW_ROOM: u64 = 256 << 10;

/// The most memory a payload can take that brings so many bytes, with what it shows, and reaches so many rows.
pub fn room(bytes: u64, rows: usize) -> u64 {
    JUDGING + BYTE_ROOM * bytes + ROW_ROOM * rows as u64
}
/// The most rows that a step can reach, whatever is there and whether or not it is right: a sum over its parts, so that anybody can work it out from the
/// transaction alone (`Work.lean`). A row that two of them reach counts twice.
pub fn most_rows(b: &IntentBody, looks: usize, fees: bool) -> usize {
    // The mark of what it carries out, and the period of the marks beside it
    2 + looks
        // What the author has worked, what they pay for it, and who has that
        + if fees { 3 } else { 0 }
        // Where it lands
        + b.rows.len()
        + b.takes
            .iter()
            .map(|t| t.laid.as_ref().and_then(|l| l.lanes).map_or(1, |k| (k as usize).min(MAX_LANES as usize)))
            .sum::<usize>()
        // Definition, supply, and that a unit was made
        + 3 * supplies(b).count()
        + 2 * b.definitions.len()
        + b.programs.len()
        // Law-governed admission rows
        + b.admissions.iter().map(|a| match a {
            AdmissionAct::Commit { .. } => 2,
            AdmissionAct::Admit { claims, .. } => 1 + claims.len(),
            AdmissionAct::Convict { .. } => 1,
        }).sum::<usize>()
        // The thing, its program, any admission checks, and what else it names
        + b.asks.iter().map(|x| 2 + x.lays as usize + x.pays.len() + x.reads.len() + if x.laws.is_some() { 1 + b.programs.len() } else { 0 }).sum::<usize>()
}

/// The rows of one step, each counted once, and what is left of the bound.
struct Sum<'a> {
    uses: &'a Uses,
    left: usize,
    /// Whether the value of the row is counted.
    rows: BTreeMap<Key, bool>,
}
impl Sum<'_> {
    fn take(&mut self, bytes: usize) -> Rule<()> {
        self.left = self.left.checked_sub(bytes).ok_or(Stop::Refused("bounds:not_checkable".into()))?;
        Ok(())
    }
    /// One more row, at the greatest it can have, unless it is counted already.
    fn row(&mut self, topic: Topic, table: Table, key: &[u8]) -> Rule<()> {
        let key = (topic, table, key.to_vec());
        if self.rows.contains_key(&key) {
            return Ok(());
        }
        if self.uses.how(&topic).is_none() {
            return Err(Stop::Fault(Fault::State("topics")));
        }
        let key_is_empty = key.2.is_empty();
        self.rows.insert(key, false);
        // Which program a thing has is an id (32 bytes), or program || laws (64 bytes)
        self.take(ROW + if table == Table::State && key_is_empty { 66 } else { greatest(table) })
    }
    fn mark(&mut self, topic: Topic, mark: &Mark) -> Rule<()> {
        self.row(topic, mark.table().0, &mark.key())
    }
    /// What is there under a row that is counted, once.
    fn value(&mut self, state: &State, key: Key) -> Rule<()> {
        let counted = self.rows.get_mut(&key).ok_or(Stop::Fault(Fault::State("size")))?;
        if core::mem::replace(counted, true) {
            return Ok(());
        }
        let bytes = state.tables.size_of(&key)?.unwrap_or(0);
        self.take(bytes)
    }
}

/// The rows a step may read and write.
pub struct Counted<'a> {
    tables: &'a dyn Tables,
    uses: &'a Uses,
    rows: BTreeMap<Key, bool>,
}
impl Counted<'_> {
    fn read(&self, key: &Key) -> Rule<()> {
        if self.uses.sees(&key.0) && self.rows.contains_key(key) { Ok(()) } else { Err(Stop::Fault(Fault::State("size"))) }
    }
    /// Whether nothing is written that was not counted, or where it was not said.
    pub fn covers(&self, writes: &Writes) -> Rule<()> {
        let added = |(topic, add): (&Topic, &Add)| {
            let (table, key) = match add {
                Add::Row(table, key, _) => (*table, key.clone()),
                Add::Money(asset, _) => (Table::Balances, asset.to_vec()),
            };
            self.rows.contains_key(&(*topic, table, key))
        };
        let ok = writes.rows.keys().all(|key| self.rows.contains_key(key))
            && writes.adds.iter().flat_map(|(topic, all)| all.iter().map(move |add| (topic, add))).all(added)
            && writes.topics().all(|topic| self.uses.how(topic).is_some())
            && writes.rows.keys().all(|(topic, ..)| self.uses.sees(topic));
        if ok { Ok(()) } else { Err(Stop::Fault(Fault::State("size"))) }
    }
}
impl Tables for Counted<'_> {
    fn get(&self, key: &Key) -> Rule<Option<Vec<u8>>> {
        self.read(key)?;
        self.tables.get(key)
    }
    fn size_of(&self, key: &Key) -> Rule<Option<usize>> {
        self.read(key)?;
        self.tables.size_of(key)
    }
}

/// The rows that a step names, as far as they can be told from what is there: what to load before it is judged.
pub fn named_rows(state: &State, b: &IntentBody, named: &Named, fees: Option<&FeeSchedule>) -> Vec<Key> {
    let mut sum = Sum { uses: &named.uses, left: usize::MAX, rows: BTreeMap::new() };
    // One that is refused half way is refused by the kernel too, and what was found until then does no harm
    let _ = enter(&mut sum, state, b, named, fees);
    sum.rows.into_keys().collect()
}

/// Counts a step whose form and parts are right. With `bytes`, all that it brings, of a ledger whose steps can be shown, it is refused with one code as soon as it is
/// over the bound, before anything costs much.
pub fn count<'a>(state: &State<'a>, b: &IntentBody, named: &'a Named, bytes: Option<u64>, fees: Option<&FeeSchedule>) -> Rule<Counted<'a>> {
    let uses = &named.uses;
    let mut sum = Sum { uses, left: bytes.map_or(usize::MAX, |_| BOUND), rows: BTreeMap::new() };
    if let Some(bytes) = bytes {
        sum.take(usize::try_from(bytes).unwrap_or(usize::MAX))?;
        sum.take(TOPIC.saturating_mul(uses.iter().len()))?;
    }
    enter(&mut sum, state, b, named, fees)?;
    Ok(Counted { tables: state.tables, uses, rows: sum.rows })
}
/// All rows in the order of the spec.
fn enter(sum: &mut Sum, state: &State, b: &IntentBody, named: &Named, fees: Option<&FeeSchedule>) -> Rule<()> {
    let account = |id: &Id| Topic::Account(*id);
    // What follows from its form alone, whether it is good for anything or not
    let (topic, once) = b.once.mark();
    if let (table, Some(_)) = once.table() {
        // Its marks are a map of their own, and this is the way there
        sum.take(ROW)?;
        sum.row(topic, table, &[])?;
    }
    sum.mark(topic, &once)?;
    for (thing, key) in &named.looks {
        sum.row(account(thing), Table::State, key)?;
    }
    let supply = |sum: &mut Sum, id: &Id| {
        sum.row(Topic::Asset(*id), Table::Definitions, &[])?;
        sum.row(Topic::Supply(*id), Table::Supply, &[])
    };
    for Supply { resource_id, .. } in supplies(b) {
        supply(sum, &resource_id)?;
    }
    // Destroying a unit neither reads nor writes who made it
    for Supply { resource_id, unit } in b.rows.iter().filter_map(Source::supply) {
        if let Some(unit) = unit {
            sum.mark(Topic::Supply(resource_id), &Mark::Unit { unit })?;
        }
    }
    for d in &b.definitions {
        supply(sum, &d.id())?;
    }
    for id in &named.programs {
        // Its bytes are counted with the step's, whether the ledger has it or not
        let topic = Topic::Program(*id);
        sum.row(topic, Table::Programs, &[])?;
        sum.rows.insert((topic, Table::Programs, Vec::new()), true);
    }
    for r in &b.rows {
        match r {
            Source::Balance { owner, resource_id } => sum.row(account(owner), Table::Balances, resource_id)?,
            Source::Row { id } => sum.row(Topic::Row(*id), Table::Rows, &[])?,
            Source::Supply { .. } => {}
        }
    }
    for t in b.takes.iter().filter(|t| t.laid.is_none()) {
        let to = match &t.to {
            Goes::One { id } => *id,
            Goes::Ask { index } => thing_id(&named.tx_id, *index),
            Goes::Supply { .. } => continue,
        };
        let what = match b.rows.get(t.row as usize) {
            Some(Source::Balance { resource_id, .. }) => *resource_id,
            Some(Source::Supply { unit, resource_id }) => Supply { resource_id: *resource_id, unit: *unit }.what(),
            // Of what it is, only the row says
            Some(Source::Row { id }) => match state.row(id)? {
                Some(row) => row.resource_id,
                None => continue,
            },
            None => continue,
        };
        sum.row(account(&to), Table::Balances, &what)?;
    }
    for (i, t) in b.takes.iter().enumerate() {
        if let Some(l) = &t.laid {
            match l.lanes {
                Some(k) => {
                    for lane in 0..k.min(MAX_LANES) {
                        sum.row(Topic::Row(lane_row_id(&named.tx_id, place(i), lane)), Table::Rows, &[])?;
                    }
                }
                None => sum.row(Topic::Row(row_id(&named.tx_id, place(i))), Table::Rows, &[])?,
            }
        }
    }
    for (i, x) in b.asks.iter().enumerate() {
        let me = thing_of(x, &named.tx_id, i);
        sum.row(account(&me), Table::State, &[])?;
        for key in &x.reads {
            sum.row(account(&key.at.unwrap_or(me)), Table::State, &key.key)?;
        }
        for p in &x.pays {
            sum.row(account(&p.to.unwrap_or(me)), Table::Balances, &p.of)?;
        }
        for j in 0..x.lays as usize {
            sum.row(Topic::Row(row_id(&named.tx_id, laid_place(i, j))), Table::Rows, &[])?;
        }
        // Its program at the value that is there. What the transition brings itself is counted with its bytes, and never looked up
        let topic = Topic::Program(x.program);
        sum.row(topic, Table::Programs, &[])?;
        sum.value(state, (topic, Table::Programs, Vec::new()))?;
        if let Some(laws) = &x.laws {
            sum.row(Topic::Admitted(admitted_id(laws, &x.own_program())), Table::Admitted, &[])?;
            for id in &named.programs {
                sum.row(Topic::Admitted(admitted_id(laws, id)), Table::Admitted, &[])?;
            }
        }
    }
    for act in &b.admissions {
        let topic = Topic::Admitted(act.target());
        sum.row(topic, Table::Admitted, &[])?;
        match act {
            AdmissionAct::Commit { checker, .. } => sum.row(topic, Table::Admitted, &commit_key(checker))?,
            AdmissionAct::Admit { claims, .. } => {
                for c in claims {
                    sum.row(topic, Table::Admitted, &commit_key(&c.checker))?;
                }
            }
            AdmissionAct::Convict { .. } => {}
        }
    }
    if let Some(f) = fees {
        sum.row(account(&b.once.at), Table::Work, &[])?;
        sum.row(account(&b.once.at), Table::Balances, &f.asset)?;
        match f.collector {
            Some(collector) => sum.row(account(&collector), Table::Balances, &f.asset)?,
            None => sum.row(Topic::Supply(f.asset), Table::Supply, &[])?,
        }
    }
    Ok(())
}
