//! How large a step is for somebody who has to be shown it (Spec 07 §7.2): counted from the topics and rows it names at the most they can take, so
//! that nobody else can make it larger by what they keep beside them.
//!
//! The kernel reads rows only through what is counted here. One that was forgotten is a fault, and never a silent read.
use crate::cbor::place;
use crate::ids::{object_principal, row_id, Id};
use crate::kernel::ref_of_output;
use crate::rows::{Goes, Source};
use crate::state::{refuse, Add, Fault, Key, Rule, State, Stop, Table, Tables, Topic, Writes};
use crate::supply::Supply;
use crate::topics::{supplies, Named, Uses};
use crate::types::{CapRef, Identity, IntentBody, Mark, ReadOnlyRef, Target, TargetKind, VersionedObject, MAX_DELEGATION_DEPTH};
use alloc::{collections::BTreeMap, vec::Vec};

/// The most a step of a checkable ledger may take.
pub const BOUND: usize = 512 * 1024;
/// The way to one row, crowded at each of its 256 levels, with the key of its place in a private state.
pub const ROW: usize = 9_030;
/// The way to a topic among all, just as crowded, with its name, its root before and after, and the key of its own top.
pub const TOPIC: usize = 9_300;

/// The most a row of a table can take (Spec 05 §1). Of an object or a program it is what is there, and an effect's row is nobody else's.
pub fn greatest(table: Table) -> usize {
    match table {
        Table::Balances => 17,
        Table::Definitions => 487,
        Table::Devices => 64,
        Table::Grants => 590,
        Table::Marks | Table::MarksEven | Table::MarksOdd => 79,
        Table::Supply => 138,
        Table::Rows => 722,
        Table::Intentions | Table::Objects | Table::Programs => 0,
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

/// The most memory a payload of so many bytes can take that reaches so many rows.
pub fn room(bytes: usize, rows: usize) -> u64 {
    JUDGING + BYTE_ROOM * bytes as u64 + ROW_ROOM * rows as u64
}
/// A ledger without anything in it.
struct Nothing;
impl Tables for Nothing {
    fn get(&self, _: &Key) -> Rule<Option<Vec<u8>>> {
        Ok(None)
    }
    fn size_of(&self, _: &Key) -> Rule<Option<usize>> {
        Ok(None)
    }
}
/// The most rows that a step can reach, whatever is there: those it names, and what can follow from what stands in them.
pub fn most_rows(b: &IntentBody, named: &Named) -> usize {
    let none = [0; 32];
    let written = named_rows(&State { log_id: &none, domain_id: "", tables: &Nothing }, b, named).len();
    // A capability with all it came from
    let grants = (b.uses.len() + b.revocations.len()) * (1 + MAX_DELEGATION_DEPTH as usize);
    let programs = named.uses.iter().filter(|(topic, _)| matches!(topic, Topic::Program(_))).count();
    // An effect for each input, and a balance of whatever a laid row turns out to hold
    written + grants + programs + b.inputs.len() + b.takes.len()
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
            return match topic {
                // Which program decides about what is there is all that its author has to say of their own
                Topic::Program(_) => refuse("topic:not_named"),
                _ => Err(Stop::Fault(Fault::State("topics"))),
            };
        }
        self.rows.insert(key, false);
        self.take(ROW + greatest(table))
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
    /// How many effects it may write, whose rows are new with every fact.
    effects: usize,
}
impl Counted<'_> {
    fn read(&self, key: &Key) -> Rule<()> {
        match key.0 {
            _ if self.uses.sees(&key.0) && self.rows.contains_key(key) => Ok(()),
            Topic::Program(_) if self.uses.how(&key.0).is_none() => refuse("topic:not_named"),
            _ => Err(Stop::Fault(Fault::State("size"))),
        }
    }
    /// Whether nothing is written that was not counted, or where it was not said.
    pub fn covers(&self, writes: &Writes) -> Rule<()> {
        let written = writes.rows.keys().filter(|(_, table, _)| *table != Table::Intentions);
        let effects = writes.rows.len() - written.clone().count();
        let added = |(topic, add): (&Topic, &Add)| {
            let (table, key) = match add {
                Add::Row(table, key, _) => (*table, key.clone()),
                Add::Money(asset, _) => (Table::Balances, asset.to_vec()),
            };
            self.rows.contains_key(&(*topic, table, key))
        };
        let ok = written.clone().all(|key| self.rows.contains_key(key))
            && effects <= self.effects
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
pub fn named_rows(state: &State, b: &IntentBody, named: &Named) -> Vec<Key> {
    let mut sum = Sum { uses: &named.uses, left: usize::MAX, rows: BTreeMap::new() };
    // One that is refused half way is refused by the kernel too, and what was found until then does no harm
    let _ = enter(&mut sum, state, b, named);
    sum.rows.into_keys().collect()
}

/// Counts a step whose form and parts are right. With `bytes`, of a ledger whose steps can be shown, it is refused with one code as soon as it is
/// over the bound, before anything costs much.
pub fn count<'a>(state: &State<'a>, b: &IntentBody, named: &'a Named, bytes: Option<usize>) -> Rule<Counted<'a>> {
    let uses = &named.uses;
    let mut sum = Sum { uses, left: bytes.map_or(usize::MAX, |_| BOUND), rows: BTreeMap::new() };
    if let Some(bytes) = bytes {
        sum.take(bytes)?;
        sum.take(TOPIC.saturating_mul(uses.iter().len()))?;
    }
    let effects = enter(&mut sum, state, b, named)?;
    Ok(Counted { tables: state.tables, uses, rows: sum.rows, effects })
}
/// All rows in the order of the spec. Gives how many effects there may be.
fn enter(sum: &mut Sum, state: &State, b: &IntentBody, named: &Named) -> Rule<usize> {
    let account = |id: &Id| Topic::Account(*id);
    // What follows from its form alone, whether it is good for anything or not
    let (topic, once) = b.once.mark();
    if let (table, Some(_)) = once.table() {
        // Its marks are a map of their own, and this is the way there
        sum.take(ROW)?;
        sum.row(topic, table, &[])?;
    }
    sum.mark(topic, &once)?;
    let objects = || {
        let refs = b.refs.iter().filter_map(|r| if let ReadOnlyRef::Object { object } = r { Some(object) } else { None });
        b.inputs.iter().map(|x| (&x.object, true)).chain(refs.map(|r| (r, false)))
    };
    for (r, input) in objects() {
        sum.row(r.topic(), Table::Objects, &r.object_id)?;
        if input {
            sum.mark(r.topic(), &r.used())?;
        }
    }
    for r in &named.looks {
        sum.row(r.topic(), Table::Objects, &r.object_id)?;
        sum.mark(r.topic(), &r.used())?;
    }
    for (i, o) in b.outputs.iter().enumerate() {
        let object = ref_of_output(b, &named.tx_id, i)?;
        sum.row(o.ownership.holder(&object.object_id).map_or(Topic::Object(object.object_id), Topic::Account), Table::Objects, &object.object_id)?;
        if let Some(c) = o.capability.as_ref().filter(|_| o.identity == Identity::Fresh {}) {
            // One that is passed on rests on all before it
            for id in core::iter::once(&object.object_id).chain(&c.lineage) {
                sum.row(account(&c.giver), Table::Grants, id)?;
            }
        }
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
    for r in &b.revocations {
        sum.row(account(&r.giver), Table::Grants, &r.id)?;
    }
    for r in &b.refs {
        let ReadOnlyRef::Import { import_id, target } = r else { continue };
        // Whoever uses it up. Another target has no row, and is refused later
        if let Some((topic, actor)) = actor(target, b) {
            sum.mark(topic, &Mark::Import { actor, import_id: *import_id })?;
        }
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
            Goes::Output { index } => object_principal(&ref_of_output(b, &named.tx_id, *index as usize)?.object_id),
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
    for (i, _) in b.takes.iter().enumerate().filter(|(_, t)| t.laid.is_some()) {
        sum.row(Topic::Row(row_id(&named.tx_id, place(i))), Table::Rows, &[])?;
    }

    // What follows from its objects, each at the value that is there, of whatever version
    let (mut programs, mut effects) = (Vec::new(), 0);
    for (r, input) in objects() {
        sum.value(state, (r.topic(), Table::Objects, r.object_id.to_vec()))?;
        let Some(VersionedObject { ownership, capability, .. }) = state.object(r)? else { continue };
        // Of an object that is only read it may be that no program has to say anything
        if let Some(program) = ownership.program().filter(|id| input || sum.uses.sees(&Topic::Program(**id))) {
            programs.push(*program);
            if input {
                sum.take(ROW)?;
                effects += 1;
            }
        }
        let Some(c) = &capability else { continue };
        if b.uses.iter().map(|u| &u.capability).any(|CapRef { giver, object_id, .. }| *object_id == r.object_id && *giver == c.giver) {
            for id in core::iter::once(&r.object_id).chain(&c.lineage) {
                sum.row(account(&c.giver), Table::Grants, id)?;
            }
        }
    }
    for r in &b.revocations {
        for id in state.grant(&r.giver, &r.id)?.iter().flat_map(|g| &g.lineage) {
            sum.row(account(&r.giver), Table::Grants, id)?;
        }
    }

    // The programs that decide over what is minted, burned, defined or put under a guard
    for Supply { resource_id, .. } in supplies(b) {
        let own = b.definitions.iter().find(|own| own.id() == resource_id);
        let policy = own.map_or_else(|| Ok(state.definition(&resource_id)?.and_then(|d| d.program)), |d| Ok(d.program))?;
        programs.extend(policy);
    }
    programs.extend(b.definitions.iter().filter_map(|d| d.program));
    programs.extend(b.outputs.iter().filter_map(|o| o.ownership.program()).copied());
    for program in programs {
        let topic = Topic::Program(program);
        sum.row(topic, Table::Programs, &[])?;
        // What it brings itself is counted with its bytes, and never looked up
        sum.value(state, (topic, Table::Programs, Vec::new()))?;
    }
    Ok(effects)
}
/// For whom an import with this target would be used up, and where, if it can be. `Uses` names all these topics as written.
fn actor(target: &Target, b: &IntentBody) -> Option<(Topic, Id)> {
    let i = target.index as usize;
    match target.kind {
        TargetKind::Input => b.inputs.get(i).map(|x| (x.object.topic(), x.object.object_id)),
        TargetKind::Supply => {
            let t = b.takes.get(i)?;
            let of = b.rows.get(t.row as usize).and_then(Source::supply).or(t.to.supply())?;
            Some((Topic::Supply(of.resource_id), of.resource_id))
        }
        TargetKind::Take => b.takes.get(i).map(|t| (Topic::Account(t.by), t.by)),
        _ => None,
    }
}
