//! The state of a ledger as Chronolog's tree has it, made from its rows alone.
use chronolog_tree::{layout, Digest, Edit, Id as Tree, Store, What};
use ledger::paths::{row_path, table_step, value};
use ledger::state::{name_in, Key, Rows, Table, Topic};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// The rows of one topic.
fn of<'a>(rows: &'a Rows, topic: &'a Topic) -> impl Iterator<Item = (&'a Key, &'a Vec<u8>)> {
    rows.range((*topic, Table::ALL[0], Vec::new())..).take_while(move |((of, ..), _)| of == topic)
}
fn set(store: &mut Store, tree: Tree, at: &[(Vec<Vec<u8>>, Vec<u8>)]) -> Tree {
    let edits: Vec<Edit> = at.iter().map(|(path, value)| Edit { path, what: What::Value(value) }).collect();
    if edits.is_empty() { tree } else { store.edit(tree, &edits, None).expect("rows of a ledger") }
}
/// Puts a topic's rows below `top`, which is there.
fn plant(store: &mut Store, tree: Tree, top: &[Vec<u8>], rows: &Rows, topic: &Topic) -> Tree {
    let below = |steps: Vec<Vec<u8>>| [top, &steps].concat();
    let tables: BTreeSet<_> = of(rows, topic).filter(|((_, table, _), _)| !table.is_row()).map(|((_, table, _), _)| *table).collect();
    let tables: Vec<_> = tables.into_iter().map(|table| (below(vec![table_step(table)]), vec![0xa0])).collect();
    let tree = set(store, tree, &tables);
    let all: Vec<_> = of(rows, topic).map(|((_, table, key), row)| (below(row_path(*table, key)), value(*table, row))).collect();
    set(store, tree, &all)
}

/// The tree of all topics, each under its whole name, of which only the roots are kept.
pub struct Roots {
    place: Rc<str>,
    store: Store,
    tree: Tree,
    of: BTreeMap<Topic, Digest>,
}
impl Roots {
    pub fn of(place: &str, rows: &Rows) -> Self {
        let mut store = Store::new();
        let tree = store.build(&[0xa0], None).expect("an empty map");
        let mut roots = Self { place: place.into(), store, tree, of: BTreeMap::new() };
        roots.renew(rows, rows.keys().map(|(topic, ..)| *topic).collect());
        roots
    }
    /// Something changed in these.
    pub fn renew(&mut self, rows: &Rows, topics: BTreeSet<Topic>) {
        for topic in topics {
            let root = of(rows, &topic).next().is_some().then(|| {
                let mut store = Store::new();
                let empty = store.build(&[0xa0], None).expect("an empty map");
                let tree = plant(&mut store, empty, &[], rows, &topic);
                store.digest(tree)
            });
            let was = match root {
                Some(root) => self.of.insert(topic, root),
                None => self.of.remove(&topic),
            };
            if was != root {
                let what = root.as_ref().map_or(What::Gone, |root| What::Known { root, private: false });
                self.tree = self.store.edit(self.tree, &[Edit { path: &[name(&self.place, &topic)], what }], None).expect("a topic");
            }
        }
    }
    pub fn root(&self) -> Digest {
        self.store.digest(self.tree)
    }
}
fn name(place: &str, topic: &Topic) -> Vec<u8> {
    layout::text(&name_in(place, &topic.name()))
}

/// The root of a state with these rows, and what shows each of these places, or that nothing is there. It is made as one tree, which has the same root.
pub fn prove(place: &str, rows: &Rows, keys: &[Key]) -> Option<(Digest, Vec<Vec<u8>>)> {
    let mut store = Store::new();
    let empty = store.build(&[0xa0], None).ok()?;
    let topics: BTreeSet<Topic> = rows.keys().map(|(topic, ..)| *topic).collect();
    let names: Vec<_> = topics.iter().map(|topic| (vec![name(place, topic)], vec![0xa0])).collect();
    let mut tree = set(&mut store, empty, &names);
    for topic in &topics {
        tree = plant(&mut store, tree, &[name(place, topic)], rows, topic);
    }
    let shown = |(topic, table, key): &Key| {
        store.start_recording();
        store.get(tree, &[vec![name(place, topic)], row_path(*table, key)].concat()).ok()?;
        store.recorded(tree, false).ok()
    };
    let proofs = keys.iter().map(shown).collect::<Option<_>>()?;
    let root = store.digest(tree);
    (root == Roots::of(place, rows).root()).then_some((root, proofs))
}
