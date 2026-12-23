//! What memory it takes to look at rows of a large topic and to change them, with every node on the way (`size::room`).
use chronolog_tree::layout::Key;
use ledger::ids::{sha256, Id};
use ledger::size::ROW_ROOM;
use ledger::state::Table;
use ledger::tree::{StateKeys, Tree};
use std::alloc::{GlobalAlloc, Layout, System};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

struct Counting;
static HERE: AtomicUsize = AtomicUsize::new(0);
static MOST: AtomicUsize = AtomicUsize::new(0);
// SAFETY: all is left to the system's allocator
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        MOST.fetch_max(HERE.fetch_add(l.size(), Relaxed) + l.size(), Relaxed);
        System.alloc(l)
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        HERE.fetch_sub(l.size(), Relaxed);
        System.dealloc(p, l)
    }
}
#[global_allocator]
static ALL: Counting = Counting;

fn key(n: usize) -> Id {
    sha256(&(n as u64).to_be_bytes())
}
/// The most that is held at once while `some` rows are read, changed and written, and the nodes it took.
fn room(root: &Id, keys: Option<&StateKeys>, nodes: &BTreeMap<Id, Vec<u8>>, some: &[Id], table: Table, row: &[u8]) -> (usize, usize) {
    let (before, mut loaded) = (HERE.load(Relaxed), 0);
    MOST.store(before, Relaxed);
    let mut tree = Tree::open(Some(root), keys).unwrap();
    loop {
        let lacking: BTreeSet<Id> = some.iter().flat_map(|key| tree.lacking(table, key).unwrap()).collect();
        if lacking.is_empty() {
            break;
        }
        for digest in lacking {
            loaded += 1;
            assert!(tree.load(&digest, &nodes[&digest]).unwrap());
        }
    }
    let changed = some.iter().map(|key| {
        tree.get(table, key).unwrap();
        ((table, key.to_vec()), Some(row.to_vec()))
    }).collect();
    tree.write(BTreeSet::new(), changed);
    tree.commit(keys.is_some()).unwrap();
    let new = tree.nodes().unwrap();
    assert!(!new.is_empty());
    (MOST.load(Relaxed) - before, loaded)
}

/// Rows that are far apart, so that they share as little of the way as rows can, there or not.
#[test]
fn a_row_takes_no_more_than_is_counted() {
    for (table, size, count) in [(Table::Balances, 17, 1_000), (Table::Balances, 17, 300_000), (Table::Marks, 79, 300_000), (Table::Objects, 6_000, 20_000)] {
        for private in [false, true] {
            let keys = private.then(|| StateKeys { all: vec![(1, Key::root(&[7; 32]))], write: 1 });
            let mut tree = Tree::open(None, keys.as_ref()).unwrap();
            tree.write(BTreeSet::new(), (0..count).map(|n| ((table, key(n).to_vec()), Some(vec![n as u8; size]))).collect());
            tree.commit(false).unwrap();
            let nodes: BTreeMap<Id, Vec<u8>> = tree.nodes().unwrap().into_iter().map(|n| (n.digest, n.bytes)).collect();
            let root = tree.root().unwrap();
            drop(tree);
            for many in [1, 16, 512] {
                for from in [0, count] {
                    let some: Vec<Id> = (from..from + many).map(key).collect();
                    let (most, loaded) = room(&root, keys.as_ref(), &nodes, &some, table, &vec![200; size]);
                    println!("{} of {size} among {count}, {many} at once: {loaded} nodes, {} each, {} a row", table.name(), most / loaded, most / many);
                    // Five nodes on the way, where these have four at most
                    assert!(most <= loaded * (48 << 10) && 5 * (48 << 10) <= ROW_ROOM as usize && most as u64 <= ROW_ROOM * many as u64);
                }
            }
        }
    }
}
