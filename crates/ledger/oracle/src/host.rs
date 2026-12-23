//! Whoever runs the program: it keeps the nodes, answers what the program asks for, and refuses what no host would take.
use ledger::cbor::{decode, ensure, write_bytes, Cbor, Malformed, Read};
use ledger::ids::{hex, sha256, Id};
use ledger::messages::{write_nodes, Fields, Map};
use ledger::program::Program;
use ledger::tree::Tree;
use std::collections::{BTreeMap, HashMap};

/// Numbers by chance, the same each time.
pub struct Random(pub u64);
impl Random {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 16
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    pub fn id(&mut self) -> Id {
        sha256(&self.next().to_le_bytes())
    }
}

/// The suites' double of a signature: they have no keys to sign with.
pub fn sign(key: &[u8], message: &Id) -> Vec<u8> {
    let mut signature = sha256(&[key, message].concat()).to_vec();
    signature.resize(3309, 0);
    signature
}

#[derive(Clone)]
pub struct Place {
    pub log: Id,
    pub domain: String,
    pub creator: Vec<u8>,
    pub module: Id,
    pub config: Vec<u8>,
    /// Number, secret, inside; the last one is written with.
    pub keys: Vec<(u32, Id, Id)>,
}
impl Place {
    pub fn message(&self, kind: &'static str, keys: bool, writes: bool) -> Map {
        let place = Map::new().bytes("log", &self.log).text("domain", &self.domain).bytes("creator", &self.creator).bytes("module", &self.module);
        let map = Map::of(kind).bytes("config", &self.config).put("place", |out| place.write(out));
        let Some((last, ..)) = self.keys.last().filter(|_| keys) else { return map };
        let map = map.list("keys", &self.keys, |(n, secret, inside), out| Map::new().number("number", u64::from(*n)).bytes("secret", secret).bytes("inside", inside).write(out));
        if writes { map.number("stateKey", u64::from(*last)) } else { map }
    }
}
#[derive(Clone, Debug)]
pub struct Fact {
    pub id: Id,
    pub request: Id,
    pub at_ms: u64,
    pub payload: Vec<u8>,
}
impl Fact {
    pub fn write(&self, out: &mut Vec<u8>) {
        Map::new().bytes("id", &self.id).bytes("request", &self.request).bytes("author", &[7; 32]).number("atMs", self.at_ms).bytes("payload", &self.payload).write(out);
    }
}

/// An answer, taken apart.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Judged {
    pub code: String,
    pub stage: String,
    pub fuel: u64,
    pub answer: Vec<u8>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Traced {
    pub root: Id,
    pub edit_keys: Option<Id>,
    pub witness: Option<Vec<u8>>,
    pub keys: Option<Vec<u8>>,
}
#[derive(Clone, Debug)]
pub struct Done {
    pub root: Id,
    pub judged: Vec<Judged>,
    pub trace: Vec<Traced>,
    pub nodes: usize,
}
pub type Table = BTreeMap<Vec<u8>, (Vec<u8>, BTreeMap<String, Vec<Id>>)>;

type NodeId = Id;
/// Nodes by what they are called in the store, and the top one of each state.
#[derive(Default)]
pub struct Shelf {
    nodes: HashMap<NodeId, (Vec<u8>, Vec<NodeId>)>,
    pub tops: HashMap<Id, NodeId>,
}
/// One instance with the names it uses.
#[derive(Default)]
pub struct Host {
    program: Program,
    /// Which node of the store each digest was in this instance.
    known: HashMap<Id, NodeId>,
    /// What other programs answer: by module.
    pub others: HashMap<Id, Box<Other>>,
    /// Nodes that were given in all, how often something was asked, and how many signatures.
    pub given: usize,
    pub asked: usize,
    pub checked: usize,
    /// All that was said, message and answer.
    pub said: Option<Vec<(Vec<u8>, Vec<u8>)>>,
    /// Give another node instead of every one so many, once.
    pub mistakes: Option<usize>,
}
/// What another program says to a `judge` message.
pub type Other = dyn Fn(&[u8]) -> Option<Vec<u8>>;

pub fn kind(answer: &[u8]) -> String {
    Fields::open(answer).unwrap().text("kind").unwrap().into()
}
pub fn fault(answer: &[u8]) -> String {
    let mut f = Fields::open(answer).unwrap();
    assert_eq!(f.text("kind").unwrap(), "fault");
    f.text("code").unwrap().into()
}

impl Host {
    fn call(&mut self, message: &[u8]) -> Vec<u8> {
        let answer = self.program.call(message);
        if let Some(said) = &mut self.said {
            said.push((message.into(), answer.clone()));
        }
        answer
    }
    /// Puts a state on the shelf that no program started.
    pub fn put(&mut self, shelf: &mut Shelf, tree: &mut Tree) -> Id {
        let nodes = tree.nodes().unwrap();
        let answer = Map::of("done").bytes("root", &tree.root()).put("nodes", |out| write_nodes(&nodes, out)).encode();
        self.done(shelf, &answer, Vec::new()).root
    }
    /// Sends a message, and answers `needs` until there is something else.
    pub fn send(&mut self, shelf: &Shelf, message: &[u8]) -> Vec<u8> {
        let mut answer = self.call(message);
        let mut last_wrong = Vec::new();
        while kind(&answer) == "needs" {
            self.asked += 1;
            let mut f = Fields::open(&answer).unwrap();
            f.text("kind").unwrap();
            type Need = (Id, Option<Id>, Option<u32>, bool);
            let nodes: Vec<Need> = f.maps("nodes", |n| Ok((n.get("digest")?, n.some("from")?, n.some("at")?, n.some("wrong")?.unwrap_or(false)))).unwrap();
            let signatures: Vec<bool> = f.maps("signatures", |s| {
                let (key, message, signature) = (s.bytes("key")?, s.get("message")?, s.bytes("signature")?);
                Ok(sign(key, &message) == signature)
            }).unwrap();
            let judges = f.maps("judges", |j| Ok((j.get::<Id>("module")?, j.bytes("message")?.to_vec()))).unwrap();
            f.end().unwrap();
            assert!(nodes.len() <= 1024);
            self.checked += signatures.len();
            let (mut bytes, mut wrong_now) = (Vec::new(), Vec::new());
            for (digest, from, at, wrong) in &nodes {
                let node = match (from, at) {
                    (Some(from), Some(at)) => shelf.nodes[&self.known[from]].1[*at as usize],
                    (None, None) => shelf.tops[digest],
                    _ => panic!("half a place"),
                };
                self.known.insert(*digest, node);
                assert_eq!(*wrong, last_wrong.contains(digest));
                self.given += 1;
                if !wrong && self.mistakes.is_some_and(|n| self.given.is_multiple_of(n)) {
                    let mut other = shelf.nodes[&node].0.clone();
                    *other.last_mut().unwrap() ^= 1;
                    wrong_now.push(*digest);
                    bytes.push(other);
                } else {
                    bytes.push(shelf.nodes[&node].0.clone());
                }
            }
            last_wrong = wrong_now;
            let said: Vec<Option<Vec<u8>>> = judges.iter().map(|(module, message)| self.others.get(module).and_then(|other| other(message))).collect();
            let more = Map::of("more").some("nodes", &bytes, |b, out| write_bytes(out, b)).some("signatures", &signatures, |s, out| s.write(out));
            let more = more.some("judges", &said, |v, out| match v {
                Some(v) => write_bytes(out, v),
                None => out.push(0xf6),
            });
            answer = self.call(&more.encode());
        }
        answer
    }
    pub fn next(&mut self, shelf: &Shelf) -> Vec<u8> {
        // What was still missing is taken in apart from the judging
        loop {
            let answer = self.send(shelf, &Map::of("next").encode());
            if kind(&answer) != "ready" {
                return answer;
            }
        }
    }

    /// Takes `done`: puts the new nodes in the store, and checks that every link names one that is there.
    fn done(&mut self, shelf: &mut Shelf, answer: &[u8], judged: Vec<Judged>) -> Done {
        let mut f = Fields::open(answer).unwrap();
        assert_eq!(f.text("kind").unwrap(), "done", "{:?}", String::from_utf8_lossy(answer));
        let root: Id = f.get("root").unwrap();
        enum Link { New(u32), From(Id, u32, u32) }
        let nodes: Vec<(Id, Vec<u8>, Vec<Link>)> = f.maps("nodes", |n| {
            let links = n.maps("links", |l| Ok(match l.some("new")? {
                Some(new) => Link::New(new),
                None => {
                    let (from, at, count) = (l.get("from")?, l.get("at")?, l.some::<u32>("count")?);
                    ensure(count != Some(1))?;
                    Link::From(from, at, count.unwrap_or(1))
                }
            }))?;
            Ok((n.get("digest")?, n.bytes("bytes")?.to_vec(), links))
        }).unwrap();
        let trace = f.maps("trace", |t| Ok(Traced {
            root: t.get("root")?, edit_keys: t.some("editKeys")?, witness: t.maybe_bytes("witness")?.map(<[u8]>::to_vec), keys: t.maybe_bytes("keys")?.map(<[u8]>::to_vec),
        })).unwrap();
        f.end().unwrap();
        let mut made = Vec::new();
        for (digest, bytes, links) in &nodes {
            assert!(bytes.len() <= 8 * 1024 && links.len() <= 256, "{} bytes, {} links", bytes.len(), links.len());
            let links: Vec<NodeId> = links.iter().flat_map(|l| match l {
                Link::New(n) => vec![made[*n as usize]],
                Link::From(node, at, count) => shelf.nodes[&self.known[node]].1[*at as usize..(*at + *count) as usize].to_vec(),
            }).collect();
            let id = sha256(&[&sha256(bytes)[..], &links.concat()].concat());
            self.known.insert(*digest, id);
            shelf.nodes.insert(id, (bytes.clone(), links));
            made.push(id);
        }
        // Without new nodes it is a state that was there
        if let Some(top) = made.last() {
            shelf.tops.insert(root, *top);
        }
        assert!(shelf.tops.contains_key(&root), "no top for {}", hex(&root));
        Done { root, judged, trace, nodes: nodes.len() }
    }
    pub fn start(&mut self, shelf: &mut Shelf, place: &Place, genesis: &[u8]) -> Done {
        let answer = self.send(shelf, &place.message("start", true, true).bytes("genesis", genesis).encode());
        self.done(shelf, &answer, Vec::new())
    }
    pub fn run(&mut self, shelf: &mut Shelf, place: &Place, root: &Id, facts: &[Fact], trace: &str) -> Done {
        let since = facts.first().map_or(0, |f| f.at_ms);
        let message = place.message("run", true, true).number("sinceMs", since).bytes("root", root).list("facts", facts, Fact::write).text("trace", trace);
        let message = if trace == "evidence" { message.value("neighbours", &true) } else { message };
        let ready = self.send(shelf, &message.encode());
        assert_eq!(kind(&ready), "ready", "{:?}", String::from_utf8_lossy(&ready));
        let judged = facts.iter().map(|_| {
            let answer = self.next(shelf);
            let mut f = Fields::open(&answer).unwrap();
            assert_eq!(f.text("kind").unwrap(), "judged", "{:?}", String::from_utf8_lossy(&answer));
            let judged = Judged { code: f.text("code").unwrap().into(), stage: f.text("stage").unwrap().into(), fuel: f.get("fuel").unwrap(), answer: f.bytes("answer").unwrap().into() };
            f.end().unwrap();
            judged
        }).collect();
        let answer = self.next(shelf);
        self.done(shelf, &answer, judged)
    }
    /// What it says of a step, in its own words.
    pub fn judge(&mut self, shelf: &Shelf, place: &Place, root: &Id, fact: &Fact, evidence: &[u8], keys: Option<&[u8]>, committed: Option<&Id>) -> Vec<u8> {
        let message = place.message("judge", false, false).bytes("root", root).put("fact", |out| fact.write(out)).bytes("evidence", evidence);
        let answer = self.send(shelf, &message.maybe("editKeys", keys).maybe("committed", committed.map(|c| &c[..])).encode());
        if kind(&answer) == "ready" { self.next(shelf) } else { answer }
    }
    pub fn query(&mut self, shelf: &Shelf, place: &Place, root: &Id, ask: &[u8]) -> Vec<u8> {
        let answer = self.send(shelf, &place.message("query", true, false).bytes("root", root).text("interface", "ledger/read/1").bytes("ask", ask).encode());
        let mut f = Fields::open(&answer).unwrap();
        assert_eq!(f.text("kind").unwrap(), "answer");
        f.bytes("bytes").unwrap().into()
    }
    /// Brings a device's tables from one state to another, and says how many rows and answers that took.
    pub fn follow(&mut self, shelf: &Shelf, place: &Place, from: Option<&Id>, to: &Id, tables: &mut BTreeMap<String, Table>) -> (usize, usize) {
        let message = place.message("changes", true, false).maybe("from", from.map(|f| &f[..])).bytes("to", to).text("interface", "ledger/rows/1");
        let mut answer = self.send(shelf, &message.encode());
        let (mut rows, mut answers) = (0, 1);
        loop {
            let last = take_rows(&answer, tables, &mut rows).unwrap();
            if last {
                return (rows, answers);
            }
            answers += 1;
            answer = self.next(shelf);
        }
    }
}
fn take_rows(answer: &[u8], tables: &mut BTreeMap<String, Table>, count: &mut usize) -> Read<bool> {
    let mut f = Fields::open(answer)?;
    assert_eq!(f.text("kind")?, "rows");
    for table in f.list("emptied", |r| Ok(r.text()?.to_owned()))? {
        tables.remove(&table);
    }
    f.maps("rows", |r| {
        *count += 1;
        let (table, key) = (r.text("table")?.to_owned(), r.bytes("key")?.to_vec());
        let labels = r.map("labels", |l| {
            let mut labels = BTreeMap::new();
            for name in ["asset", "contract", "grantor", "named", "owner"] {
                if let Some(ids) = l.some::<Vec<Id>>(name)? {
                    ensure(!ids.is_empty())?;
                    labels.insert(name.to_owned(), ids);
                }
            }
            Ok(labels)
        })?;
        let table = tables.entry(table).or_default();
        match r.maybe_bytes("value")? {
            Some(value) => table.insert(key, (value.to_vec(), labels)),
            None => Some(table.remove(&key).ok_or(Malformed)?),
        };
        Ok(())
    })?;
    let last = f.get("last")?;
    f.end()?;
    Ok(last)
}
pub fn read<T: Cbor>(bytes: &[u8]) -> T {
    decode(bytes).unwrap()
}
