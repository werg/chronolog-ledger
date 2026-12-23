//! The ledger's topics on Chronolog's state tree (Spec 05): each a tree of its own, a map of rows under the byte of their table and their key there.
//! None of them need ever be here whole. A row whose way is not loaded is a fault that names the missing part, and decides nothing.
//!
//! A topic with nothing in it has no root. What comes into it goes into an empty map first, which is made with the key that is written with.
use crate::cbor::{head, whole, write_bytes};
use crate::ids::Id;
use crate::state::{Fault, Key, Rule, Stop, Table};
use alloc::{collections::{BTreeMap, BTreeSet}, vec::Vec};
use chronolog_tree::nodes::{Differ, Node, Nodes};
use chronolog_tree::{layout, Answer, Edit, EditKeys, Error, Keys, Kind, Limits, Store, What};
use core::cell::RefCell;

/// The keys of a private topic by number, and the number to write with.
#[derive(Clone, PartialEq, Eq)]
pub struct StateKeys {
    pub all: Vec<(u32, layout::Key)>,
    pub write: u32,
}
/// A row by its table and its key there.
pub type Place = (Table, Vec<u8>);

/// Where the rows come from.
enum Source {
    /// Nodes of the state, loaded when they are asked for.
    Nodes(Nodes),
    /// What somebody shows of it, with the bytes of its long rows by their digest there.
    Witness(BTreeMap<Id, Vec<u8>>),
}
struct Parts {
    store: Store,
    source: Source,
}
/// One state of a topic. None has nothing in it.
pub type At = Option<chronolog_tree::Id>;

/// One topic after the last commit, and what was written since.
pub struct Tree {
    parts: RefCell<Parts>,
    root: At,
    written: BTreeMap<Place, Option<Vec<u8>>>,
    /// Tables of which nothing stands any more but what is in `written`.
    emptied: BTreeSet<Table>,
    /// Every state that was here, by its root.
    roots: BTreeMap<Id, chronolog_tree::Id>,
    /// The bytes of long rows that were read while that is noted, by their digest.
    long: RefCell<Option<BTreeMap<Id, Vec<u8>>>>,
    /// The state since which it is noted what is looked into.
    noted: At,
    /// Whether a commit made nodes that were not given yet.
    owes: bool,
}

/// Where a row stands in its topic. Steps are byte strings: each begins with a 2.
pub fn path(table: Table, key: &[u8]) -> Vec<Vec<u8>> {
    if table.is_whole() {
        Vec::from([Vec::from([2, table.tag()]), [&[2], key].concat()])
    } else {
        Vec::from([[&[2, table.tag()], key].concat()])
    }
}
/// What a failure of the tree is here.
fn fault(e: Error) -> Stop {
    Stop::Fault(match e {
        Error::Missing(digest) => Fault::Missing(None, digest),
        Error::Key(digest) => Fault::Key(digest),
        Error::Neighbour => Fault::Neighbours,
        Error::Memory => Fault::Memory,
        Error::Witness(_) | Error::Edit(_) | Error::Value(_) => Fault::State("tree"),
    })
}
/// An empty map, as a value.
const NOTHING: [u8; 1] = [0xa0];

impl Tree {
    fn with(store: Store, source: Source, root: At) -> Self {
        let roots = root.map(|root| (store.digest(root), root)).into_iter().collect();
        let (written, emptied) = (BTreeMap::new(), BTreeSet::new());
        Self { parts: RefCell::new(Parts { store, source }), root, written, emptied, roots, long: RefCell::new(None), noted: None, owes: false }
    }
    /// The topic with this root. `keys` for a private one, and only then.
    pub fn open(root: Option<&Id>, keys: Option<&StateKeys>) -> Rule<Self> {
        let mut tree = Self::with(Store::new(), Source::Nodes(nodes(keys)?), None);
        tree.go(root)?;
        Ok(tree)
    }
    /// The part of a topic that a witness shows, with the bytes of its long rows. None if it is no witness for this root.
    pub fn shown(root: Option<&Id>, witness: Option<&[u8]>, long: Vec<Vec<u8>>, limits: Limits) -> Rule<Option<Self>> {
        let mut store = Store::new();
        let root = match (root, witness) {
            (None, None) => None,
            (Some(root), Some(witness)) => match store.open_witness(root, witness, limits) {
                Ok(root) => Some(root),
                Err(Error::Memory) => return Err(fault(Error::Memory)),
                Err(_) => return Ok(None),
            },
            _ => return Ok(None),
        };
        // Under the root of its pieces, which is what the witness has of it
        let long = long.into_iter().map(|bytes| (layout::list_root(bytes.chunks(layout::PIECE).map(layout::piece).collect()), bytes)).collect();
        Ok(Some(Self::with(store, Source::Witness(long), root)))
    }

    /// Goes to another state, whatever was written and not committed. Of one that was here before nothing has to be loaded again. Whoever has it has its nodes,
    /// and maybe none of the others that were made here.
    pub fn go(&mut self, root: Option<&Id>) -> Rule<()> {
        self.written.clear();
        self.emptied.clear();
        self.owes = false;
        self.long.take();
        self.root = self.state(root)?;
        if let Parts { store, source: Source::Nodes(nodes) } = self.parts.get_mut() {
            nodes.begin(store, self.root).map_err(fault)?;
        }
        Ok(())
    }
    /// One of its states, for `differ`.
    pub fn state(&mut self, root: Option<&Id>) -> Rule<At> {
        let Some(root) = root else { return Ok(None) };
        if let Some(tree) = self.roots.get(root) {
            return Ok(Some(*tree));
        }
        let Parts { store, source: Source::Nodes(nodes) } = self.parts.get_mut() else { return Err(Stop::Fault(Fault::Missing(None, *root))) };
        let tree = nodes.open(store, root).map_err(fault)?;
        self.roots.insert(*root, tree);
        Ok(Some(tree))
    }
    pub fn root(&self) -> Option<Id> {
        self.root.map(|root| self.parts.borrow().store.digest(root))
    }
    /// How large the part is that is here, for whoever has to keep it in bounds.
    pub fn size(&self) -> usize {
        self.parts.borrow().store.nodes()
    }
    /// Where a missing part is to be found: a link of another node, or the top one.
    pub fn place_of(&self, missing: &Id) -> Option<(Id, u32)> {
        match &self.parts.borrow().source {
            Source::Nodes(nodes) => nodes.place_of(missing),
            Source::Witness(_) => None,
        }
    }
    /// Takes a node that was missing. False if it is not that one.
    pub fn load(&mut self, digest: &Id, bytes: &[u8]) -> Rule<bool> {
        let Parts { store, source: Source::Nodes(nodes) } = self.parts.get_mut() else { return Ok(false) };
        match nodes.load(store, digest, bytes) {
            Ok(()) => Ok(true),
            Err(Error::Witness(_)) => Ok(false),
            Err(e) => Err(fault(e)),
        }
    }

    /// Which of these rows are another way than they are, once some tables have been emptied. One that is left as it was is not written, since in a private state that would show.
    pub fn changed(&self, emptied: &BTreeSet<Table>, rows: Vec<(Place, Option<Vec<u8>>)>) -> Rule<Vec<(Place, Option<Vec<u8>>)>> {
        let mut changed = Vec::with_capacity(rows.len());
        for ((table, key), row) in rows {
            let same = !emptied.contains(&table)
                && match &row {
                    None => self.size_of(table, &key)?.is_none(),
                    // What a program is called is the hash of it
                    Some(_) if table == Table::Programs => self.size_of(table, &key)?.is_some(),
                    Some(row) => self.size_of(table, &key)? == Some(row.len()) && self.get(table, &key)?.as_ref() == Some(row),
                };
            if !same {
                changed.push(((table, key), row));
            }
        }
        Ok(changed)
    }
    /// Writes them.
    pub fn write(&mut self, emptied: BTreeSet<Table>, changed: Vec<(Place, Option<Vec<u8>>)>) {
        self.written.retain(|(table, _), _| !emptied.contains(table));
        self.emptied.extend(emptied);
        self.written.extend(changed);
    }
    /// Makes one edit of all that was written since the last, and gives the keys of it if they are asked for, in a private state.
    pub fn commit(&mut self, keys_too: bool) -> Rule<Option<EditKeys>> {
        let (written, emptied) = (core::mem::take(&mut self.written), core::mem::take(&mut self.emptied));
        let result = self.edit(&written, &emptied, keys_too);
        if result.is_err() {
            (self.written, self.emptied) = (written, emptied);
        }
        result
    }
    fn edit(&mut self, written: &BTreeMap<Place, Option<Vec<u8>>>, emptied: &BTreeSet<Table>, keys_too: bool) -> Rule<Option<EditKeys>> {
        if written.is_empty() {
            return Ok(None);
        }
        let new = encoded(written, emptied);
        let edits = edits(&new);
        let Parts { store, source: Source::Nodes(nodes) } = self.parts.get_mut() else { return Err(fault(Error::Edit("a witness has no keys"))) };
        let before = match self.root {
            Some(root) => root,
            None => nodes.build(store, &NOTHING).map_err(fault)?,
        };
        let keys = match nodes.keys() {
            Some(Keys::State(all)) if keys_too => Some(store.keys_of_edit(before, &edits, all).map_err(fault)?),
            _ => None,
        };
        let after = nodes.edit(store, before, &edits).map_err(fault)?;
        self.root = something(store, after)?;
        self.roots.extend(self.root.map(|root| (store.digest(root), root)));
        self.owes = true;
        Ok(keys)
    }
    /// The same for somebody who holds only the keys of this one edit. False if they do not cover it.
    pub fn commit_with(&mut self, keys: Option<&EditKeys>) -> Rule<bool> {
        let (written, emptied) = (core::mem::take(&mut self.written), core::mem::take(&mut self.emptied));
        if written.is_empty() {
            return Ok(true);
        }
        let new = encoded(&written, &emptied);
        let edits = edits(&new);
        let Parts { store, .. } = self.parts.get_mut();
        let before = match self.root {
            Some(root) => root,
            None => {
                // The key of its top is all it takes, since there is nothing inside
                let top = keys.map(|keys| keys.iter().find(|(path, _)| path.is_empty()).map(|(_, key)| layout::Key { secret: key.secret, inside: [0; 32] }));
                if top == Some(None) {
                    return Ok(false);
                }
                store.build(&NOTHING, top.flatten().as_ref()).map_err(fault)?
            }
        };
        let keys = keys.map(Keys::Edit);
        if !store.covered(before, &edits, keys).map_err(fault)? {
            return Ok(false);
        }
        let after = store.edit(before, &edits, keys).map_err(fault)?;
        self.root = something(store, after)?;
        Ok(true)
    }
    pub fn is_private(&self) -> bool {
        self.root.is_some_and(|root| self.parts.borrow().store.is_private(root))
    }
    /// Whether anything is written that is not committed.
    pub fn has_changed(&self) -> bool {
        !self.written.is_empty()
    }
    pub fn owes_nodes(&self) -> bool {
        self.owes
    }
    /// The nodes of the state after the last commit that were not in the one it went to and were not given since, the top one last. Where so much went that two
    /// nodes become one, a part can still be missing: then they are given once it is there.
    pub fn nodes(&mut self) -> Rule<Vec<Node>> {
        let new = match (self.parts.get_mut(), self.root) {
            (Parts { store, source: Source::Nodes(nodes) }, Some(root)) => nodes.write(store, root).map_err(fault)?,
            _ => Vec::new(),
        };
        self.owes = false;
        Ok(new)
    }

    /// Notes from here on what is read, for `witness`.
    pub fn record(&mut self) {
        self.noted = self.root;
        if self.noted.is_some() {
            self.long.replace(Some(BTreeMap::new()));
            self.parts.get_mut().store.start_recording();
        }
    }
    /// Ends that. What was read of the state it had then, for a judge, and the bytes of its long rows. No witness if nothing was there.
    pub fn witness(&mut self, neighbours: bool) -> Rule<(Option<Vec<u8>>, Vec<Vec<u8>>)> {
        let long = self.long.take().unwrap_or_default();
        let store = &mut self.parts.get_mut().store;
        let witness = self.noted.take().map(|before| store.recorded(before, neighbours).map_err(fault)).transpose()?;
        Ok((witness, long.into_values().collect()))
    }
    /// Ends it without one.
    pub fn forget(&mut self) {
        self.long.take();
        if let Some(before) = self.noted.take() {
            let _ = self.parts.get_mut().store.recorded(before, true);
        }
    }

    /// What has to be loaded next to read a row. None, if it can be read.
    pub fn lacking(&self, table: Table, key: &[u8]) -> Rule<Vec<Id>> {
        let Some(root) = self.root else { return Ok(Vec::new()) };
        if self.emptied.contains(&table) || self.written.contains_key(&(table, key.to_vec())) {
            return Ok(Vec::new());
        }
        let Parts { store, source } = &mut *self.parts.borrow_mut();
        match source {
            Source::Nodes(nodes) => nodes.lacking(store, root, &path(table, key)).map_err(fault),
            Source::Witness(_) => Ok(Vec::new()),
        }
    }
    /// How two states differ, from the row at `after` on: the keys, and the rows as they are now. Marks of what was carried out are left out.
    pub fn differ(&self, was: At, is: At, after: Option<&Id>, most: usize) -> Rule<Part> {
        let Parts { store, source: Source::Nodes(nodes) } = &mut *self.parts.borrow_mut() else { return Err(Stop::Fault(Fault::State("tree"))) };
        match nodes.differ(store, was, is, after, most).map_err(fault)? {
            Differ::Lacking(all) => Ok(Part::Lacking(all)),
            Differ::Changes { changes, more } => {
                let mut rows = Vec::with_capacity(changes.len());
                for c in changes {
                    let [_, tag, key @ ..] = &c.step[..] else { return Err(Stop::Fault(Fault::State("rows"))) };
                    let table = Table::of(*tag).ok_or(Stop::Fault(Fault::State("rows")))?;
                    if table.is_whole() {
                        continue;
                    }
                    let row = |place| match store.answer(place).map_err(fault)? {
                        Answer::Value(_, value) => bytes_of(value, table),
                        Answer::Record(_, row) => Ok(row.to_vec()),
                        _ => nodes.long_of(store, place).map_err(fault),
                    };
                    rows.push(((table, key.to_vec()), c.is.map(row).transpose()?));
                }
                Ok(Part::Rows(rows, more))
            }
        }
    }

    /// What stands there, as `read` takes it.
    fn look<T>(&self, table: Table, key: &[u8], read: impl Fn(Found) -> Rule<T>) -> Rule<Option<T>> {
        if let Some(row) = self.written.get(&(table, key.to_vec())) {
            return row.as_deref().map(|row| read(Found::Here(row))).transpose();
        }
        let Some(root) = self.root.filter(|_| !self.emptied.contains(&table)) else { return Ok(None) };
        let path = path(table, key);
        let mut parts = self.parts.borrow_mut();
        let Parts { store, source } = &mut *parts;
        let count = match store.get(root, &path).map_err(fault)? {
            Answer::Nothing => return Ok(None),
            Answer::Value(_, value) => return read(Found::Here(&bytes_of(value, table)?)).map(Some),
            Answer::Record(_, row) => return read(Found::Here(row)).map(Some),
            Answer::Container(_, Kind::Bytes, count) => usize::try_from(count).map_err(|_| fault(Error::Memory))?,
            Answer::Container(..) => return Err(Stop::Fault(Fault::State(table.name()))),
        };
        let all = || match source {
            Source::Nodes(nodes) => {
                let row = nodes.long(store, root, &path).map_err(fault)?;
                if let Some(long) = &mut *self.long.borrow_mut() {
                    long.insert(store.long_at(root, &path).map_err(fault)?.0, row.clone());
                }
                Ok(row)
            }
            Source::Witness(long) => {
                let (root, _) = store.long_at(root, &path).map_err(fault)?;
                long.get(&root).filter(|bytes| bytes.len() == count).cloned().ok_or(Stop::Fault(Fault::Missing(None, root)))
            }
        };
        read(Found::Long(count, &mut { all })).map(Some)
    }
    pub fn get(&self, table: Table, key: &[u8]) -> Rule<Option<Vec<u8>>> {
        self.look(table, key, |found| match found {
            Found::Here(row) => Ok(row.to_vec()),
            Found::Long(_, all) => all(),
        })
    }
    pub fn size_of(&self, table: Table, key: &[u8]) -> Rule<Option<usize>> {
        self.look(table, key, |found| {
            Ok(match found {
                Found::Here(row) => row.len(),
                Found::Long(count, _) => count,
            })
        })
    }
}
/// This state, unless nothing is in it.
fn something(store: &mut Store, tree: chronolog_tree::Id) -> Rule<At> {
    Ok(match store.get(tree, &[]).map_err(fault)? {
        Answer::Container(_, Kind::Map, 0) => None,
        _ => Some(tree),
    })
}
fn bytes_of(value: &[u8], table: Table) -> Rule<Vec<u8>> {
    whole(value, |r| Ok(r.bytes()?.to_vec())).map_err(|_| Stop::Fault(Fault::State(table.name())))
}

/// Some of what differs between two states.
pub enum Part {
    Lacking(Vec<Id>),
    /// Rows as they are now, and none where one is gone; and after which place to go on, if there is more.
    Rows(Vec<(Place, Option<Vec<u8>>)>, Option<Id>),
}
/// A row, or how long it is and a way to the rest.
enum Found<'a> {
    Here(&'a [u8]),
    Long(usize, &'a mut dyn FnMut() -> Rule<Vec<u8>>),
}

fn nodes(keys: Option<&StateKeys>) -> Rule<Nodes> {
    keys.map_or(Ok(Nodes::public()), |k| Nodes::private(&k.all, k.write).map_err(fault))
}
/// What an edit sets at a path.
enum New {
    Gone,
    Value(Vec<u8>),
    Record([u8; 64]),
}
type Encoded = Vec<(Vec<Vec<u8>>, New)>;
/// The edits for some rows. A table that was emptied is set anew, with all of its rows.
fn encoded(written: &BTreeMap<Place, Option<Vec<u8>>>, emptied: &BTreeSet<Table>) -> Encoded {
    let single = written.iter().filter(|((table, _), _)| !emptied.contains(table)).map(|((table, key), row)| {
        let new = match row {
            None => New::Gone,
            Some(row) => match <[u8; 64]>::try_from(&row[..]) {
                Ok(record) if table.has_records() => New::Record(record),
                _ => {
                    let mut out = Vec::with_capacity(row.len() + 5);
                    write_bytes(&mut out, row);
                    New::Value(out)
                }
            },
        };
        (path(*table, key), new)
    });
    let whole = emptied.iter().map(|table| {
        let mut rows: Vec<(&Vec<u8>, &Vec<u8>)> = written.iter().filter(|((of, _), _)| of == table).filter_map(|((_, key), row)| Some((key, row.as_ref()?))).collect();
        // As CBOR has the keys of a map: shorter ones first
        rows.sort_by_key(|(key, _)| (key.len(), *key));
        let mut out = Vec::new();
        head(&mut out, 5, rows.len() as u64);
        for (key, row) in rows {
            write_bytes(&mut out, key);
            write_bytes(&mut out, row);
        }
        (Vec::from([Vec::from([2, table.tag()])]), New::Value(out))
    });
    single.chain(whole).collect()
}
fn edits(new: &Encoded) -> Vec<Edit<'_>> {
    let what = |new| match new {
        &New::Gone => What::Gone,
        New::Value(value) => What::Value(value),
        New::Record(record) => What::Record(record),
    };
    new.iter().map(|(path, new)| Edit { path, what: what(new) }).collect()
}

/// Whether `proof`, a witness for one path in the tree of all topics, shows that the row is `value`, or that none is there.
pub fn proves(state: &Id, (topic, table, key): &Key, value: Option<&[u8]>, proof: &[u8]) -> bool {
    let mut store = Store::new();
    let path = [Vec::from([layout::text(&topic.name())]), path(*table, key)].concat();
    let limits = Limits::of(1, path.len(), 0, 0, layout::PIECE + 3);
    let Ok(tree) = store.open_witness(state, proof, limits) else { return false };
    match (value, value.and_then(|v| <&[u8; 64]>::try_from(v).ok()).filter(|_| table.has_records())) {
        (None, _) => matches!(store.get(tree, &path), Ok(Answer::Nothing)),
        (_, Some(record)) => matches!(store.get(tree, &path), Ok(Answer::Record(_, row)) if row == record),
        (Some(value), None) => {
            let mut row = Vec::with_capacity(value.len() + 5);
            write_bytes(&mut row, value);
            store.holds(tree, &path, &row) == Ok(true)
        }
    }
}
