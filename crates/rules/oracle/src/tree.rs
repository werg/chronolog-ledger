//! The state tree of a whole ledger (`frozen/<id>`, `book`, `book/account|asset|row|supply|thing/<id>`), as Chronolog's runner has it.
use book::cbor::encode;
use book::ids::Id;
use book::paths::{named_row_path, row_path, table_step, value};
use book::state::{Table, Topic};
use chronolog_tree::{layout, Digest, Edit, Id as Tree, Store, What};
use rules::freezing::{self, FROZEN_ROW};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// A topic of a ledger, by its place among the three layers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum LedgerTopic {
    /// The book's own, where nothing lies but which program it is.
    TheBook,
    Book(Topic),
    Frozen(Id),
}
impl LedgerTopic {
    pub fn name(&self) -> String {
        match self {
            Self::TheBook => "book".into(),
            Self::Frozen(id) => freezing::topic_name(id),
            Self::Book(t) => format!("book/{}", t.name()),
        }
    }
    /// What the book calls it, if it lies there.
    fn in_book(&self) -> Option<String> {
        match self {
            Self::TheBook => Some(String::new()),
            Self::Book(t) => Some(t.name()),
            Self::Frozen(_) => None,
        }
    }
    /// The name of a topic of the book may stand without `book/`.
    pub fn read(name: &str) -> Option<Self> {
        if name == "book" {
            return Some(Self::TheBook);
        }
        let own = name.strip_prefix("book/").unwrap_or(name);
        freezing::parse_topic(name).map(Self::Frozen).or_else(|| Topic::read(own).map(Self::Book))
    }
}

book::record! {
    /// Which program stands at a topic that has one of its own, as Chronolog's runner writes it there.
    ProgramRow { config: Rc<[u8]> = "config", notice: u64 = "notice", program: Id = "program", }
}

/// All that a ledger knows.
#[derive(Clone, Debug, Default)]
pub struct StateRows {
    /// The book's, and what contracts keep in their own topics.
    pub book: book::state::Rows,
    /// Who is frozen, by the topic's id.
    pub frozen: BTreeMap<Id, Vec<u8>>,
    /// The program of each thing, and under `None` that of the book.
    pub programs: BTreeMap<Option<Id>, ProgramRow>,
}
impl StateRows {
    fn topics(&self) -> BTreeSet<LedgerTopic> {
        let programs = self.programs.keys().map(|at| at.map_or(LedgerTopic::TheBook, |id| LedgerTopic::Book(Topic::Thing(id))));
        self.book.keys().map(|(t, ..)| LedgerTopic::Book(*t)).chain(self.frozen.keys().map(|id| LedgerTopic::Frozen(*id))).chain(programs).collect()
    }
    fn program_at(&self, topic: &LedgerTopic) -> Option<&ProgramRow> {
        match topic {
            LedgerTopic::TheBook => self.programs.get(&None),
            LedgerTopic::Book(Topic::Thing(id)) => self.programs.get(&Some(*id)),
            _ => None,
        }
    }
    fn is_empty(&self, topic: &LedgerTopic) -> bool {
        self.program_at(topic).is_none()
            && match topic {
                LedgerTopic::TheBook => true,
                LedgerTopic::Frozen(id) => !self.frozen.contains_key(id),
                LedgerTopic::Book(t) => self.book.range((*t, Table::ALL[0], Vec::new())..).next().is_none_or(|((at, ..), _)| at != t),
            }
    }
}

fn set_edits(store: &mut Store, tree: Tree, at: &[(Vec<Vec<u8>>, Vec<u8>)]) -> Tree {
    let edits: Vec<Edit> = at.iter().map(|(path, val)| Edit { path, what: What::Value(val) }).collect();
    if edits.is_empty() { tree } else { store.edit(tree, &edits, None).expect("rows of a ledger") }
}

/// The tree of one topic. `None`: nothing is there.
fn root_of(state: &StateRows, topic: &LedgerTopic) -> Option<Digest> {
    if state.is_empty(topic) {
        return None;
    }
    let mut store = Store::new();
    let mut tree = store.build(&[0xa0], None).expect("empty map");
    if let Some(row) = state.program_at(topic) {
        tree = set_edits(&mut store, tree, &[(vec![layout::text("")], encode(row))]);
    }
    match topic {
        LedgerTopic::TheBook => {}
        LedgerTopic::Frozen(id) => {
            let mut row = Vec::new();
            book::cbor::write_bytes(&mut row, &state.frozen[id]);
            tree = set_edits(&mut store, tree, &[(named_row_path(FROZEN_ROW), row)]);
        }
        LedgerTopic::Book(t) => {
            let of: Vec<_> = state.book.range((*t, Table::ALL[0], Vec::new())..).take_while(|((at, ..), _)| at == t).collect();
            let tables: BTreeSet<_> = of.iter().map(|((_, table, _), _)| *table).filter(|table| !table.is_row() && *table != Table::State).collect();
            let tables: Vec<_> = tables.into_iter().map(|table| (vec![table_step(table)], vec![0xa0])).collect();
            tree = set_edits(&mut store, tree, &tables);
            let rows: Vec<_> = of.into_iter().map(|((_, table, key), row)| (row_path(*table, key), value(*table, row))).collect();
            tree = set_edits(&mut store, tree, &rows);
        }
    }
    Some(store.digest(tree))
}

/// Path for a topic name under `place`: `["tree", ...place_segs, ...topic_segs, ""]` (or without `"tree"` for branch root).
fn hierarchical_path(prefix: &[&str], topic_name: &str) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for seg in prefix {
        if !seg.is_empty() && *seg != "/" {
            for part in seg.split('/').filter(|s| !s.is_empty()) {
                out.push(layout::text(part));
            }
        }
    }
    for seg in topic_name.split('/').filter(|s| !s.is_empty()) {
        out.push(layout::text(seg));
    }
    out.push(layout::text(""));
    out
}

/// Insert or delete a topic leaf, creating missing intermediate maps on insert
/// and pruning empty intermediate maps on delete (mirrors Chronolog's `topic-tree.ts`).
fn edit_hierarchical(store: &mut Store, mut tree: Tree, path: &[Vec<u8>], what: What) -> Tree {
    if !matches!(what, What::Gone) {
        // Ensure every proper prefix map exists
        for depth in 1..path.len() {
            let prefix = &path[..depth];
            if matches!(store.place(tree, prefix), Ok(None)) {
                tree = store
                    .edit(tree, &[Edit { path: prefix, what: What::Value(&[0xa0]) }], None)
                    .expect("intermediate map");
            }
        }
        store.edit(tree, &[Edit { path, what }], None).expect("leaf")
    } else {
        if matches!(store.place(tree, path), Ok(None)) {
            return tree;
        }
        tree = store.edit(tree, &[Edit { path, what: What::Gone }], None).expect("remove leaf");
        // Prune empty intermediate maps (`0xa0`) from bottom up
        for depth in (1..path.len()).rev() {
            let prefix = &path[..depth];
            if matches!(store.holds(tree, prefix, &[0xa0]), Ok(true)) {
                tree = store.edit(tree, &[Edit { path: prefix, what: What::Gone }], None).expect("prune empty");
            } else {
                break;
            }
        }
        tree
    }
}

/// Incremental root tracker for both the full domain tree and the `book` branch root.
pub struct Roots {
    place: Rc<str>,
    store: Store,
    tree: Tree,
    book_tree: Tree,
    of: BTreeMap<LedgerTopic, Digest>,
}

impl Roots {
    pub fn of(place: &str, state: &StateRows) -> Self {
        let mut store = Store::new();
        let tree = store.build(&[0xa0], None).expect("empty map");
        let book_tree = store.build(&[0xa0], None).expect("empty map");
        let mut roots = Self { place: place.into(), store, tree, book_tree, of: BTreeMap::new() };
        roots.renew(state, state.topics());
        roots
    }

    pub fn renew(&mut self, state: &StateRows, topics: BTreeSet<LedgerTopic>) {
        for topic in topics {
            let root = root_of(state, &topic);
            let was = match root {
                Some(r) => self.of.insert(topic, r),
                None => self.of.remove(&topic),
            };
            if was != root {
                let what = root.as_ref().map_or(What::Gone, |r| What::Known { root: r, private: false });
                let full_path = hierarchical_path(&["tree", &self.place], &topic.name());
                self.tree = edit_hierarchical(&mut self.store, self.tree, &full_path, what.clone());
                if let Some(name) = topic.in_book() {
                    let bpath = hierarchical_path(&[], &name);
                    self.book_tree = edit_hierarchical(&mut self.store, self.book_tree, &bpath, what);
                }
            }
        }
    }

    pub fn root(&self) -> Digest {
        self.store.digest(self.tree)
    }

    /// Branch root of `book` and everything below it.
    pub fn book_root(&self) -> Digest {
        self.store.digest(self.book_tree)
    }
}
