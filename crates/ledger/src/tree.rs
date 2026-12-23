//! The ledger's tables on Chronolog's state tree (Spec 05): a map of the tables, each a map of rows, all of them byte strings. The whole tree need
//! never be here. A row whose way is not loaded is a fault that names the missing part, and decides nothing.
use crate::cbor::{head, whole, write_bytes, write_text};
use crate::ids::Id;
use crate::state::{Fault, Key, Rows, Rule, Stop, Table, Tables, Writes};
use alloc::{collections::BTreeMap, vec::Vec};
use chronolog_tree::nodes::{Differ, Node, Nodes};
use chronolog_tree::{layout, Answer, Edit, EditKeys, Error, Keys, Kind, Limits, Store, What};
use core::cell::RefCell;

/// The keys of a private state: those of the ledger's root by number, and the number to write with.
#[derive(Clone, PartialEq, Eq)]
pub struct StateKeys {
    pub all: Vec<(u32, layout::Key)>,
    pub write: u32,
}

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
/// The state after the last commit, and what was written since.
pub struct Tree {
    parts: RefCell<Parts>,
    root: chronolog_tree::Id,
    written: Writes,
    /// Every state that was here, by its root.
    roots: BTreeMap<Id, chronolog_tree::Id>,
    /// The bytes of long rows that were read while that is noted, by their digest.
    long: RefCell<Option<BTreeMap<Id, Vec<u8>>>>,
}

fn path(table: Table, key: &[u8]) -> [Vec<u8>; 2] {
    [layout::text(table.name()), [&[2], key].concat()]
}
/// What a failure of the tree is here.
fn fault(e: Error) -> Stop {
    Stop::Fault(match e {
        Error::Missing(digest) => Fault::Missing(digest),
        Error::Key(digest) => Fault::Key(digest),
        Error::Neighbour => Fault::Neighbours,
        Error::Memory => Fault::Memory,
        Error::Witness(_) | Error::Edit(_) | Error::Value(_) => Fault::State("tree"),
    })
}

impl Tree {
    fn with(store: Store, source: Source, root: chronolog_tree::Id) -> Self {
        let roots = BTreeMap::from([(store.digest(root), root)]);
        Self { parts: RefCell::new(Parts { store, source }), root, written: Writes::new(), roots, long: RefCell::new(None) }
    }
    /// The state with this root. `keys` for a private one, and only then.
    pub fn open(root: &Id, keys: Option<&StateKeys>) -> Rule<Self> {
        let (mut store, mut nodes) = (Store::new(), nodes(keys)?);
        let root = nodes.open(&mut store, root).map_err(fault)?;
        Ok(Self::with(store, Source::Nodes(nodes), root))
    }
    /// A new state.
    pub fn of(rows: &Rows, keys: Option<&StateKeys>) -> Rule<Self> {
        let (mut store, mut nodes) = (Store::new(), nodes(keys)?);
        let root = nodes.build(&mut store, &value(rows)).map_err(fault)?;
        Ok(Self::with(store, Source::Nodes(nodes), root))
    }
    /// The part of a state that a witness shows, with the bytes of its long rows. None if it is no witness for this root.
    pub fn shown(root: &Id, witness: &[u8], long: Vec<Vec<u8>>, limits: Limits) -> Rule<Option<Self>> {
        let mut store = Store::new();
        let root = match store.open_witness(root, witness, limits) {
            Ok(root) => root,
            Err(Error::Memory) => return Err(fault(Error::Memory)),
            Err(_) => return Ok(None),
        };
        // Under the root of its pieces, which is what the witness has of it
        let long = long.into_iter().map(|bytes| (layout::list_root(bytes.chunks(layout::PIECE).map(layout::piece).collect()), bytes)).collect();
        Ok(Some(Self::with(store, Source::Witness(long), root)))
    }

    /// Goes to another state, whatever was written and not committed. Of one that was here before nothing has to be loaded again.
    pub fn go(&mut self, root: &Id) -> Rule<()> {
        self.written.clear();
        self.long.take();
        self.root = self.state(root)?;
        Ok(())
    }
    /// One of its states, for `differ`.
    pub fn state(&mut self, root: &Id) -> Rule<chronolog_tree::Id> {
        if let Some(tree) = self.roots.get(root) {
            return Ok(*tree);
        }
        let Parts { store, source: Source::Nodes(nodes) } = self.parts.get_mut() else { return Err(Stop::Fault(Fault::Missing(*root))) };
        let tree = nodes.open(store, root).map_err(fault)?;
        self.roots.insert(*root, tree);
        Ok(tree)
    }
    pub fn root(&self) -> Id {
        self.parts.borrow().store.digest(self.root)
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

    /// What one transaction writes. A row that it leaves as it was is not written, since in a private state that would show.
    pub fn write(&mut self, writes: Writes) -> Rule<()> {
        let mut changed = Vec::with_capacity(writes.len());
        for ((table, key), row) in writes {
            // What a program is called is the hash of it
            let same = match &row {
                None => self.size_of(table, &key)?.is_none(),
                Some(_) if table == Table::Programs => self.size_of(table, &key)?.is_some(),
                Some(row) => self.size_of(table, &key)? == Some(row.len()) && self.get(table, &key)?.as_ref() == Some(row),
            };
            if !same {
                changed.push(((table, key), row));
            }
        }
        self.written.extend(changed);
        Ok(())
    }
    /// Makes one edit of all that was written since the last, and gives the keys of it if they are asked for, in a private state.
    pub fn commit(&mut self, keys_too: bool) -> Rule<Option<EditKeys>> {
        let written = core::mem::take(&mut self.written);
        let result = self.edit(&written, keys_too);
        if result.is_err() {
            self.written = written;
        }
        result
    }
    /// The same for somebody who holds only the keys of this one edit. None if they do not cover it.
    pub fn commit_with(&mut self, keys: Option<&EditKeys>) -> Rule<bool> {
        let written = core::mem::take(&mut self.written);
        if written.is_empty() {
            return Ok(true);
        }
        let rows = encoded(&written);
        let edits = edits(&rows);
        let Parts { store, .. } = self.parts.get_mut();
        let keys = keys.map(Keys::Edit);
        if !store.covered(self.root, &edits, keys).map_err(fault)? {
            return Ok(false);
        }
        self.root = store.edit(self.root, &edits, keys).map_err(fault)?;
        Ok(true)
    }
    fn edit(&mut self, written: &Writes, keys_too: bool) -> Rule<Option<EditKeys>> {
        if written.is_empty() {
            return Ok(None);
        }
        let rows = encoded(written);
        let edits = edits(&rows);
        let Parts { store, source: Source::Nodes(nodes) } = self.parts.get_mut() else { return Err(fault(Error::Edit("a witness has no keys"))) };
        let keys = match nodes.keys() {
            Some(Keys::State(all)) if keys_too => Some(store.keys_of_edit(self.root, &edits, all).map_err(fault)?),
            _ => None,
        };
        self.root = nodes.edit(store, self.root, &edits).map_err(fault)?;
        self.roots.insert(store.digest(self.root), self.root);
        Ok(keys)
    }
    /// The nodes of the state after the last commit that nobody has yet, the top one last.
    pub fn nodes(&mut self) -> Rule<Vec<Node>> {
        match self.parts.get_mut() {
            Parts { store, source: Source::Nodes(nodes) } => nodes.write(store, self.root).map_err(fault),
            _ => Ok(Vec::new()),
        }
    }

    /// Notes from here on what is read, for `witness`.
    pub fn record(&mut self) {
        self.long.replace(Some(BTreeMap::new()));
        self.parts.get_mut().store.start_recording();
    }
    /// Ends that. What was read of the state `before`, for a judge, and the bytes of its long rows.
    pub fn witness(&mut self, before: chronolog_tree::Id, neighbours: bool) -> Rule<(Vec<u8>, Vec<Vec<u8>>)> {
        let long = self.long.take().unwrap_or_default();
        let witness = self.parts.get_mut().store.recorded(before, neighbours).map_err(fault)?;
        Ok((witness, long.into_values().collect()))
    }
    /// Ends it without a witness.
    pub fn forget(&mut self) {
        self.long.take();
        let _ = self.parts.get_mut().store.recorded(self.root, true);
    }
    pub fn is_private(&self) -> bool {
        self.parts.borrow().store.is_private(self.root)
    }
    /// The state after the last commit, for `witness`.
    pub fn at(&self) -> chronolog_tree::Id {
        self.root
    }

    /// What has to be loaded next to read a row. None, if it can be read.
    pub fn lacking(&self, table: Table, key: &[u8]) -> Rule<Vec<Id>> {
        if self.written.contains_key(&(table, key.to_vec())) {
            return Ok(Vec::new());
        }
        let Parts { store, source } = &mut *self.parts.borrow_mut();
        match source {
            Source::Nodes(nodes) => nodes.lacking(store, self.root, &path(table, key)).map_err(fault),
            Source::Witness(_) => Ok(Vec::new()),
        }
    }
    /// How a table differs between two states, from the row at `after` on: the keys, and the rows as they are now. None for a state without any rows.
    pub fn differ(&self, table: Table, was: Option<chronolog_tree::Id>, is: chronolog_tree::Id, after: Option<&Id>, most: usize) -> Rule<Part> {
        let path = [layout::text(table.name())];
        let Parts { store, source: Source::Nodes(nodes) } = &mut *self.parts.borrow_mut() else { return Err(Stop::Fault(Fault::State("tree"))) };
        let mut place = |tree| -> Result<_, Error> { Ok((store.place(tree, &path)?, matches!(store.get(tree, &path)?, Answer::Container(_, Kind::Map, 1..)))) };
        let ((is, some), was) = (place(is).map_err(fault)?, was.map(place).transpose().map_err(fault)?);
        if !some {
            return Ok(if was.is_some_and(|(_, some)| some) { Part::Emptied } else { Part::Rows(Vec::new(), None) });
        }
        match nodes.differ(store, was.and_then(|(place, _)| place), is, after, most).map_err(fault)? {
            Differ::Lacking(all) => Ok(Part::Lacking(all)),
            Differ::Changes { changes, more } => {
                let row = |place| match store.answer(place).map_err(fault)? {
                    Answer::Value(_, value) => whole(value, |r| Ok(r.bytes()?.to_vec())).map_err(|_| Stop::Fault(Fault::State(table.name()))),
                    _ => nodes.long_of(store, place).map_err(fault),
                };
                // Every key is a byte string, so its step begins with one byte that says so
                let rows = changes.into_iter().map(|c| Ok((c.step.get(1..).unwrap_or_default().to_vec(), c.is.map(row).transpose()?)));
                Ok(Part::Rows(rows.collect::<Rule<_>>()?, more))
            }
        }
    }

    /// What stands there, as `read` takes it.
    fn look<T>(&self, table: Table, key: &[u8], read: impl Fn(Found) -> Rule<T>) -> Rule<Option<T>> {
        if let Some(row) = self.written.get(&(table, key.to_vec())) {
            return row.as_deref().map(|row| read(Found::Here(row))).transpose();
        }
        let path = path(table, key);
        let mut parts = self.parts.borrow_mut();
        let Parts { store, source } = &mut *parts;
        let count = match store.get(self.root, &path).map_err(fault)? {
            Answer::Nothing => return Ok(None),
            Answer::Value(_, value) => {
                let row = whole(value, |r| r.bytes()).map_err(|_| Stop::Fault(Fault::State(table.name())))?;
                return read(Found::Here(row)).map(Some);
            }
            Answer::Container(_, Kind::Bytes, count) => usize::try_from(count).map_err(|_| fault(Error::Memory))?,
            _ => return Err(Stop::Fault(Fault::State(table.name()))),
        };
        let all = || match source {
            Source::Nodes(nodes) => {
                let row = nodes.long(store, self.root, &path).map_err(fault)?;
                if let Some(long) = &mut *self.long.borrow_mut() {
                    long.insert(store.long_at(self.root, &path).map_err(fault)?.0, row.clone());
                }
                Ok(row)
            }
            Source::Witness(long) => {
                let (root, _) = store.long_at(self.root, &path).map_err(fault)?;
                long.get(&root).filter(|bytes| bytes.len() == count).cloned().ok_or(Stop::Fault(Fault::Missing(root)))
            }
        };
        read(Found::Long(count, &mut { all })).map(Some)
    }
}

/// Some of what differs in a table.
pub enum Part {
    /// Every row is gone.
    Emptied,
    Lacking(Vec<Id>),
    /// Keys with their rows, and none where one is gone; and after which place to go on, if there is more.
    Rows(Vec<(Vec<u8>, Option<Vec<u8>>)>, Option<Id>),
}
/// A row, or how long it is and a way to the rest.
enum Found<'a> {
    Here(&'a [u8]),
    Long(usize, &'a mut dyn FnMut() -> Rule<Vec<u8>>),
}
impl Tables for Tree {
    fn get(&self, table: Table, key: &[u8]) -> Rule<Option<Vec<u8>>> {
        self.look(table, key, |found| match found {
            Found::Here(row) => Ok(row.to_vec()),
            Found::Long(_, all) => all(),
        })
    }
    fn size_of(&self, table: Table, key: &[u8]) -> Rule<Option<usize>> {
        self.look(table, key, |found| {
            Ok(match found {
                Found::Here(row) => row.len(),
                Found::Long(count, _) => count,
            })
        })
    }
}

fn nodes(keys: Option<&StateKeys>) -> Rule<Nodes> {
    keys.map_or(Ok(Nodes::public()), |k| Nodes::private(&k.all, k.write).map_err(fault))
}
/// Each row as a value of the tree, by its path.
type Encoded = Vec<([Vec<u8>; 2], Option<Vec<u8>>)>;
fn encoded(writes: &Writes) -> Encoded {
    let bytes = |row: &Vec<u8>| {
        let mut out = Vec::with_capacity(row.len() + 5);
        write_bytes(&mut out, row);
        out
    };
    writes.iter().map(|((table, key), row)| (path(*table, key), row.as_ref().map(bytes))).collect()
}
fn edits(rows: &Encoded) -> Vec<Edit<'_>> {
    rows.iter().map(|(path, row)| Edit { path, what: row.as_deref().map_or(What::Gone, What::Value) }).collect()
}
/// A whole state as one value: every table, also the empty ones, each with its rows.
fn value(rows: &Rows) -> Vec<u8> {
    let mut tables: Vec<Table> = Table::ALL.to_vec();
    // As CBOR has the keys of a map: shorter ones first
    tables.sort_by_key(|t| (t.name().len(), t.name()));
    let mut out = Vec::new();
    head(&mut out, 5, tables.len() as u64);
    for table in tables {
        let mut of: Vec<(&Key, &Vec<u8>)> = rows.range((table, Vec::new())..).take_while(|((t, _), _)| *t == table).collect();
        of.sort_by_key(|((_, key), _)| (key.len(), key));
        write_text(&mut out, table.name());
        head(&mut out, 5, of.len() as u64);
        for ((_, key), row) in of {
            write_bytes(&mut out, key);
            write_bytes(&mut out, row);
        }
    }
    out
}

/// Whether `proof`, a witness for one row, shows that a state with this root has `value` there, or nothing.
pub fn proves(root: &Id, (table, key): &Key, value: Option<&[u8]>, proof: &[u8]) -> bool {
    // The path of two maps, and a row that is shown whole. A long one is not shown by its path alone
    let limits = Limits::of(1, 2, 0, 0, layout::PIECE + 3);
    let long = value.filter(|v| v.len() > layout::PIECE).map(<[u8]>::to_vec).into_iter().collect();
    match Tree::shown(root, proof, long, limits) {
        Ok(Some(tree)) => tree.get(*table, key).is_ok_and(|row| row.as_deref() == value),
        _ => false,
    }
}
