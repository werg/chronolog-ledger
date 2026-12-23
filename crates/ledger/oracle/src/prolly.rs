//! Chronolog's prolly tree over the ledger's rows: the root of a whole tree, and checking a path in one
//! (`formal/lean/ChronologLedger/Prolly.lean`, `ProllyPath.lean`). The suites compare roots with it.
use crl_core::cbor::V;
use ledger::ids::{content_ref, hex, prefixed, sha256, Id};
use ledger::state::{Key, Rows};

const FORMAT: &str = "chronolog-prolly-node/v1";
const DOMAIN: &str = "chronolog-ledger/tables/v1";
const TARGET: u32 = 32;
const MIN: usize = 4;
const MAX: usize = 256;

fn id(x: &Id) -> V {
    V::bytes(x)
}
fn uint(n: usize) -> V {
    V::Uint(n as u64)
}
fn record(all: Vec<(&str, V)>) -> Vec<u8> {
    V::map(all.into_iter().map(|(k, v)| (V::text(k), v)).collect()).encode()
}
fn cas(bytes: &[u8], mut links: Vec<Id>) -> Id {
    links.sort();
    links.dedup();
    let node = V::array(vec![V::bytes(bytes), V::array(links.iter().map(id).collect())]).encode();
    let name = "chronolog/cas/v1";
    sha256(&[&(name.len() as u32).to_be_bytes()[..], name.as_bytes(), &[0], &node].concat())
}
fn entry_hash(key: &[u8], value: &Id) -> Id {
    prefixed("chronolog-prolly-entry/v1:", &V::array(vec![V::bytes(key), id(value)]).encode())
}
fn inner_hash((lc, lh): (usize, Id), (rc, rh): (usize, Id)) -> Id {
    prefixed("chronolog-prolly-inner/v1:", &V::array(vec![uint(lc), id(&lh), uint(rc), id(&rh)]).encode())
}
fn node_hash(level: usize, count: usize, root: &Id) -> Id {
    prefixed("chronolog-prolly-node/v1:", &V::array(vec![uint(level), uint(count), id(root)]).encode())
}
fn empty_root() -> Id {
    sha256(b"chronolog-prolly-empty/v1")
}

fn binary_root(items: &[(usize, Id)]) -> (usize, Id) {
    match items {
        [one] => *one,
        _ => {
            let (left, right) = items.split_at(items.len().next_power_of_two() / 2);
            let (l, r) = (binary_root(left), binary_root(right));
            (l.0 + r.0, inner_hash(l, r))
        }
    }
}
fn is_boundary(key: &[u8], level: usize) -> bool {
    let h = prefixed("chronolog-prolly-boundary/v1:", &[&(level as u32).to_be_bytes()[..], key].concat());
    u32::from_be_bytes([h[0], h[1], h[2], h[3]]) < ((1u64 << 32) / TARGET as u64) as u32
}
fn chunks<T>(items: Vec<T>, key: impl Fn(&T) -> &[u8], level: usize) -> Vec<Vec<T>> {
    let mut all = vec![vec![]];
    for item in items {
        let ends = is_boundary(key(&item), level);
        let open = all.last_mut().expect("one is open");
        open.push(item);
        if open.len() >= MAX || open.len() >= MIN && ends {
            all.push(vec![]);
        }
    }
    all.retain(|c| !c.is_empty());
    all
}
struct Child {
    max_key: Vec<u8>,
    cas: Id,
    merkle: Id,
    count: usize,
}
fn node(kind: &str, level: usize, items: &[(usize, Id)], rows: (&str, Vec<V>), links: Vec<Id>, max_key: Vec<u8>) -> Child {
    let (count, root) = binary_root(items);
    let merkle = node_hash(level, count, &root);
    let bytes =
        record(vec![("format", V::text(FORMAT)), ("kind", V::text(kind)), ("level", uint(level)), (rows.0, V::array(rows.1)), ("merkleHash", id(&merkle))]);
    Child { max_key, cas: cas(&bytes, links), merkle, count }
}

struct Header {
    chunker: [usize; 3],
    count: usize,
    height: usize,
    merkle: Id,
    node: Vec<u8>,
}
impl Header {
    fn root(&self) -> Id {
        let bytes = record(vec![
            ("format", V::text(FORMAT)),
            ("kind", V::text("root")),
            ("keyMode", V::text("order-keyed")),
            ("domain", V::text(DOMAIN)),
            ("chunker", V::array(self.chunker.iter().map(|n| uint(*n)).collect())),
            ("count", uint(self.count)),
            ("height", uint(self.height)),
            ("merkleRoot", id(&self.merkle)),
            ("node", V::bytes(&self.node)),
        ]);
        cas(&bytes, Id::try_from(&self.node[..]).into_iter().collect())
    }
}
fn storage_key((table, key): &Key) -> Vec<u8> {
    format!("{}/{}", table.name(), hex(key)).into_bytes()
}
fn stored(value: &[u8]) -> Vec<u8> {
    hex(value).into_bytes()
}
pub fn root(rows: &Rows) -> Id {
    let mut entries: Vec<(Vec<u8>, Id)> = rows.iter().map(|(k, v)| (storage_key(k), content_ref(&stored(v)))).collect();
    entries.sort();
    if entries.is_empty() {
        return Header { chunker: [TARGET as usize, MIN, MAX], count: 0, height: 0, merkle: empty_root(), node: vec![] }.root();
    }
    let leaf = |c: Vec<(Vec<u8>, Id)>| {
        let items: Vec<_> = c.iter().map(|(k, v)| (1, entry_hash(k, v))).collect();
        let rows = c.iter().map(|(k, v)| V::array(vec![V::bytes(k), id(v)])).collect();
        let last = c.last().expect("a chunk holds something").0.clone();
        node("leaf", 0, &items, ("entries", rows), c.iter().map(|e| e.1).collect(), last)
    };
    let mut row: Vec<Child> = chunks(entries, |e| &e.0, 0).into_iter().map(leaf).collect();
    let mut height = 0;
    while row.len() > 1 {
        height += 1;
        let branch = |c: Vec<Child>| {
            let items: Vec<_> = c.iter().map(|x| (x.count, x.merkle)).collect();
            let rows = c.iter().map(|x| V::array(vec![V::bytes(&x.max_key), id(&x.cas), id(&x.merkle), uint(x.count)])).collect();
            let last = c.last().expect("a chunk holds something").max_key.clone();
            node("branch", height, &items, ("children", rows), c.iter().map(|x| x.cas).collect(), last)
        };
        row = chunks(row, |c| &c.max_key, height).into_iter().map(branch).collect();
    }
    let top = &row[0];
    Header { chunker: [TARGET as usize, MIN, MAX], count: top.count, height, merkle: top.merkle, node: top.cas.to_vec() }.root()
}

/// An entry and the way up from it.
struct Path {
    key: Vec<u8>,
    value: Id,
    levels: Vec<Vec<(bool, usize, Id)>>,
}
impl Path {
    fn read(v: &V) -> Option<Self> {
        let [key, value, levels] = v.items().ok()? else { return None };
        let step = |v: &V| -> Option<(bool, usize, Id)> {
            let [side, count, hash] = v.items().ok()? else { return None };
            let side = side.num().ok().filter(|s| *s < 2)?;
            Some((side == 0, safe(count)?, read_id(hash)?))
        };
        let level = |v: &V| v.items().ok()?.iter().map(step).collect::<Option<Vec<_>>>();
        let levels = levels.items().ok()?.iter().map(level).collect::<Option<Vec<_>>>()?;
        Some(Self { key: key.raw().ok()?.to_vec(), value: read_id(value)?, levels })
    }
    /// The place of the entry in the tree with this header, if the way leads to its root.
    fn place(&self, h: &Header) -> Option<usize> {
        if self.levels.len() != h.height + 1 {
            return None;
        }
        let (mut hash, mut count, mut before) = (entry_hash(&self.key, &self.value), 1, 0);
        for (level, steps) in self.levels.iter().enumerate() {
            for (left, n, sibling) in steps {
                if *n == 0 || count + n > h.count {
                    return None;
                }
                hash = if *left { inner_hash((*n, *sibling), (count, hash)) } else { inner_hash((count, hash), (*n, *sibling)) };
                before += if *left { *n } else { 0 };
                count += n;
            }
            hash = node_hash(level, count, &hash);
        }
        (count == h.count && hash == h.merkle && before < h.count).then_some(before)
    }
}
fn safe(v: &V) -> Option<usize> {
    v.num().ok().filter(|n| *n < 1 << 53)?.try_into().ok()
}
fn read_id(v: &V) -> Option<Id> {
    v.raw().ok()?.try_into().ok()
}
fn is_text(v: Option<&V>, s: &str) -> bool {
    v.is_some_and(|v| v.string() == Ok(s))
}
/// Whether a `chronolog-prolly-proof/v1` shows that the row in the tree with this root is `value`, or that
/// there is none.
pub fn proves(root: &Id, key: &Key, value: Option<&[u8]>, proof: &[u8]) -> bool {
    check(root, &storage_key(key), value.map(stored), proof).unwrap_or(false)
}
pub fn check(root: &Id, key: &[u8], value: Option<Vec<u8>>, proof: &[u8]) -> Option<bool> {
    let proof = crl_core::cbor::decode(proof).ok()?;
    let field = |name| proof.field(name).ok();
    let [mode, domain, chunker, count, height, merkle, node] = field("rootHeader")?.items().ok()? else { return None };
    let [target, min, max] = chunker.items().ok()? else { return None };
    let h = Header {
        chunker: [safe(target)?, safe(min)?, safe(max)?],
        count: safe(count)?,
        height: safe(height)?,
        merkle: read_id(merkle)?,
        node: node.raw().ok()?.to_vec(),
    };
    let [target, min, max] = h.chunker;
    let formed = is_text(field("format"), "chronolog-prolly-proof/v1")
        && is_text(Some(mode), "order-keyed")
        && is_text(Some(domain), DOMAIN)
        && 2 <= min
        && min <= target
        && target <= max
        && if h.count == 0 { h.height == 0 && h.node.is_empty() } else { h.node.len() == 32 };
    if !formed || h.root() != *root || field("key")?.raw() != Ok(key) {
        return None;
    }
    let path = |name| field(name).map(Path::read);
    if let Some(value) = value {
        let e = Path::read(field("entry")?)?;
        let same = is_text(field("kind"), "inclusion") && field("value")?.raw() == Ok(&value) && e.key == key && e.value == content_ref(&value);
        return Some(same && e.place(&h).is_some());
    }
    if !is_text(field("kind"), "absence") {
        return None;
    }
    Some(match (field("reason")?.string().ok()?, path("left"), path("right")) {
        ("empty", None, None) => h.count == 0 && h.merkle == empty_root(),
        ("below-min", None, Some(r)) => key < &r.as_ref()?.key[..] && r?.place(&h)? == 0,
        ("above-max", Some(l), None) => &l.as_ref()?.key[..] < key && l?.place(&h)? + 1 == h.count,
        ("between", Some(l), Some(r)) => {
            let (l, r) = (l?, r?);
            &l.key[..] < key && key < &r.key[..] && l.place(&h)? + 1 == r.place(&h)?
        }
        _ => return None,
    })
}
