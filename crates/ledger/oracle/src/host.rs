//! Whoever runs the program: it keeps the nodes, answers what the program asks for, and refuses what no host would take.
use ledger::cbor::{decode, ensure, write_bytes, Cbor, Malformed, Read};
use ledger::ids::{content_ref, hex, sha256, Id};
use ledger::imports::{write_shown_parts, ShownPart};
use ledger::messages::{write_nodes, Fields, Map, NewNode};
use ledger::program::Program;
use ledger::tree::Tree;
use ledger::work::UNIT;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// A ledger's state: the root of each topic with something in it, by name.
pub type State = BTreeMap<String, Id>;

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
pub fn sign(by: &[u8], message: &[u8]) -> Vec<u8> {
    let mut signature = sha256(&[by, message].concat()).to_vec();
    signature.resize(3309, 0);
    signature
}

#[derive(Clone)]
pub struct Place {
    pub log: Id,
    pub domain: String,
    pub creator: Id,
    pub module: Id,
    pub config: Vec<u8>,
    /// Number, and what every topic's own two secrets are made from; the last one is written with.
    pub keys: Vec<(u32, Id)>,
}
impl Place {
    /// `writes`: whether the call says which key it writes with.
    pub fn message(&self, kind: &'static str, writes: bool) -> Map {
        let place = Map::new().bytes("log", &self.log).text("domain", &self.domain).bytes("creator", &self.creator).bytes("module", &self.module);
        let map = Map::of(kind).bytes("config", &self.config).put("place", |out| place.write(out));
        match self.keys.last().filter(|_| writes) {
            Some((last, _)) => map.number("stateKey", u64::from(*last)),
            None => map,
        }
    }
    /// The keys of a topic, each with its number.
    pub fn keys_of(&self, topic: &str) -> Vec<(u32, Id, Id)> {
        let of = |secret: &Id, part: u8| sha256(&[&secret[..], &[part], topic.as_bytes()].concat());
        self.keys.iter().map(|(n, secret)| (*n, of(secret, 1), of(secret, 2))).collect()
    }
    /// A topic as a call names it.
    pub fn topic(&self, name: &str, root: Option<&Id>, keys: bool) -> Map {
        let keys = if keys { self.keys_of(name) } else { Vec::new() };
        Map::new().text("name", name).maybe("root", root.map(|r| &r[..])).some("keys", &keys, |(n, secret, inside), out| {
            Map::new().number("number", u64::from(*n)).bytes("secret", secret).bytes("inside", inside).write(out);
        })
    }
}
#[derive(Clone, Debug)]
pub struct Fact {
    pub id: Id,
    pub at_ms: u64,
    /// The key that signed it, by the word of this host.
    pub author: Option<Vec<u8>>,
    pub payload: Vec<u8>,
    pub shown: Vec<ShownPart>,
}
impl Fact {
    pub fn write(&self, out: &mut Vec<u8>) {
        let m = Map::new().bytes("id", &self.id).maybe("author", self.author.as_deref()).number("atMs", self.at_ms).bytes("payload", &self.payload).bytes("seal", &[]);
        if self.shown.is_empty() { m } else { m.put("shown", |out| write_shown_parts(&self.shown, out)) }.write(out);
    }
}

/// An answer, taken apart.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Judged {
    pub code: String,
    pub stage: String,
    pub fuel: u64,
    pub answer: Vec<u8>,
    /// Refused for good.
    pub lasts: bool,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Traced {
    pub edit_keys: Option<Id>,
    pub witness: Option<Vec<u8>>,
    pub keys: Option<Vec<u8>>,
}
#[derive(Clone, Debug, Default)]
pub struct Done {
    pub state: State,
    pub judged: Vec<Judged>,
    pub trace: Vec<Traced>,
    /// The state after each fact, if that was asked for.
    pub each: Vec<State>,
    pub nodes: usize,
    /// The names of the topics it was about, and where the nodes lie that it brought.
    pub topics: Vec<String>,
    pub made: Vec<Id>,
}
/// What a batch is to give beside the outcomes.
#[derive(Clone, Copy, Default)]
pub struct Wants {
    pub each: bool,
    /// Topics that are only added to are not looked at, and get the adds in calls of their own.
    pub merges: bool,
    pub trace: Option<&'static str>,
}
pub type Table = BTreeMap<Vec<u8>, (Vec<u8>, BTreeMap<String, Vec<Id>>)>;

type NodeId = Id;
/// Nodes by what they are called in the store, and the top one of each state.
#[derive(Default)]
pub struct Shelf {
    pub nodes: HashMap<NodeId, (Vec<u8>, Vec<NodeId>)>,
    pub tops: HashMap<(String, Id), NodeId>,
}
/// Which node of the store each digest of a topic is.
#[derive(Default)]
pub struct Known(HashMap<(String, Id), NodeId>);
impl Known {
    /// The node with `digest`, by the link that names it, or the top one of a state.
    pub fn find(&mut self, shelf: &Shelf, topic: &str, digest: &Id, place: Option<(Id, u32)>) -> NodeId {
        let of = |digest: &Id| (topic.to_owned(), *digest);
        let node = match place {
            Some((from, at)) => shelf.nodes[&self.0[&of(&from)]].1[at as usize],
            None => shelf.tops[&of(digest)],
        };
        self.0.insert(of(digest), node);
        node
    }
}
/// What the program says of a fact before anybody runs it.
pub struct Bound {
    pub fuel: u64,
    /// The most memory it takes, in bytes.
    pub room: u64,
    /// Each topic, how it is used, and in which turn.
    pub uses: Vec<(String, String, u64)>,
    /// Whose signatures it holds beside its author's.
    pub signers: Vec<Vec<u8>>,
}
/// The hash by which a ledger's rules name the program that is here. Any other is one that nobody has.
pub const MODULE: Id = [7; 32];
thread_local! {
    /// Whose signatures were asked for, by any instance, until somebody looks whether that was to be expected.
    static WANTED: RefCell<BTreeSet<Vec<u8>>> = const { RefCell::new(BTreeSet::new()) };
}
/// What the program here answers when another ledger asks it. It has the same host to ask, and nothing of the state.
pub fn other(verify: Verify, message: &[u8]) -> Option<Vec<u8>> {
    let (mut host, nothing) = (Host::with(verify), Shelf::default());
    let answer = host.send(&nothing, message);
    Some(if kind(&answer) == "ready" { host.next(&nothing) } else { answer })
}
/// Whether a signature is one of `by` for a message. The host has their key, or finds it.
pub type Verify = fn(by: &[u8], message: &[u8], signature: &[u8]) -> bool;
/// One instance with the names it uses.
pub struct Host {
    program: Program,
    known: Known,
    pub verify: Verify,
    /// What the program of a thing answers.
    pub runs: Runs,
    /// The topics of the open call.
    open: Vec<String>,
    /// How many facts the open call has.
    facts: usize,
    /// What other programs answer: by module.
    pub others: HashMap<Id, Box<Other>>,
    /// Whose signatures the facts of the open run hold: a log has their keys, and nobody else's that it could be sure of.
    signers: Option<BTreeSet<Vec<u8>>>,
    /// The programs of things that the open call has given.
    modules: HashMap<Id, Vec<u8>>,
    /// Nodes that were given in all, how often something was asked, and how many signatures.
    pub given: usize,
    /// Those of the last run that were asked for after everything was judged.
    pub late: usize,
    pub asked: usize,
    pub checked: usize,
    /// All that was said, message and answer.
    pub said: Option<Vec<(Vec<u8>, Vec<u8>)>>,
    /// Give another node instead of every one so many, or with a content that it does not have, once.
    pub mistakes: Option<usize>,
    /// Takes `needs` for the answer once a node is called wrong that was the right one.
    pub gives_up: bool,
}
/// The bytes of a module, the work it may take, and the message it is asked with.
pub type Runs = fn(module: &[u8], units: u32, message: &[u8]) -> Option<Vec<u8>>;
impl Default for Host {
    fn default() -> Self {
        Self {
            program: Program::default(), known: Known::default(), verify: |by, message, signature| sign(by, message) == signature, runs: crate::things::run, open: Vec::new(), facts: 1, others: HashMap::new(), signers: None, modules: HashMap::new(),
            given: 0, late: 0, asked: 0, checked: 0, said: None, mistakes: None, gives_up: false,
        }
    }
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
    pub fn with(verify: Verify) -> Self {
        Self { verify, ..Self::default() }
    }
    /// A host that can ask the program that is here about another ledger's steps.
    pub fn among_others(verify: Verify) -> Self {
        let mut host = Self::with(verify);
        host.others.insert(MODULE, Box::new(move |message| other(verify, message)));
        host
    }
    fn call(&mut self, message: &[u8]) -> Vec<u8> {
        let answer = self.program.call(message);
        if let Some(said) = &mut self.said {
            said.push((message.into(), answer.clone()));
        }
        answer
    }
    /// Says which topics a message is about that is sent as it is.
    pub fn open_for(&mut self, topics: &[&String]) {
        self.open = topics.iter().map(|name| (*name).clone()).collect();
    }
    /// Puts a topic on the shelf that no program wrote.
    pub fn put(&mut self, shelf: &mut Shelf, state: &mut State, topic: &str, tree: &mut Tree) -> Done {
        let nodes: Vec<NewNode> = tree.nodes().unwrap().into_iter().map(|node| NewNode { topic: 0, before: 0, node }).collect();
        let roots = [(0, tree.root())];
        let answer = Map::of("done").put("topics", |out| ledger::messages::write_roots(&roots, out)).put("nodes", |out| write_nodes(&nodes, out)).encode();
        self.open = vec![topic.into()];
        self.done(shelf, &answer, state)
    }
    pub fn find(&mut self, shelf: &Shelf, topic: &str, digest: &Id, place: Option<(Id, u32)>) -> NodeId {
        self.known.find(shelf, topic, digest, place)
    }
    /// Sends a message, and answers `needs` until there is something else.
    pub fn send(&mut self, shelf: &Shelf, message: &[u8]) -> Vec<u8> {
        if message != Map::of("next").encode() {
            self.modules.clear();
        }
        let mut answer = self.call(message);
        let mut last_wrong = Vec::new();
        while kind(&answer) == "needs" {
            self.asked += 1;
            let mut f = Fields::open(&answer).unwrap();
            f.text("kind").unwrap();
            type Need = (usize, Id, Option<Id>, Option<u32>, bool);
            let nodes: Vec<Need> = f.maps("nodes", |n| Ok((n.get::<u32>("topic")? as usize, n.get("digest")?, n.some("from")?, n.some("at")?, n.some("wrong")?.unwrap_or(false)))).unwrap();
            let signatures: Vec<bool> = f.maps("signatures", |s| {
                let (by, message, signature) = (s.bytes("by")?, s.bytes("message")?, s.bytes("signature")?);
                WANTED.with_borrow_mut(|all| all.insert(by.to_vec()));
                Ok((self.verify)(by, message, signature))
            }).unwrap();
            for bytes in f.list("modules", |r| Ok(r.bytes()?.to_vec())).unwrap() {
                // Each once
                assert!(self.modules.insert(content_ref(&bytes), bytes).is_none());
            }
            type Ask = (Id, Option<u32>, Vec<u8>);
            let asks: Vec<Ask> = f.maps("asks", |j| {
                // Only whoever has a fact there to declare it may ask another module
                assert!((j.get::<u32>("fact")? as usize) < self.facts);
                Ok((j.get("module")?, j.some::<u64>("instructions")?.map(|n| (n / UNIT) as u32), j.bytes("message")?.to_vec()))
            }).unwrap();
            f.end().unwrap();
            assert!(nodes.len() <= 1024);
            self.checked += signatures.len();
            let (mut bytes, mut wrong_now) = (Vec::new(), Vec::new());
            for (topic, digest, from, at, wrong) in &nodes {
                let of = |digest: &Id| (self.open[*topic].clone(), *digest);
                assert_eq!(from.is_some(), at.is_some());
                let node = self.known.find(shelf, &self.open[*topic], digest, from.zip(*at));
                if *wrong && self.gives_up {
                    return answer;
                }
                assert_eq!(*wrong, last_wrong.contains(&of(digest)));
                self.given += 1;
                if !wrong && self.mistakes.is_some_and(|n| self.given.is_multiple_of(n)) {
                    // Either other bytes, or a content beside them that no node of this ledger has
                    let (mut other, named) = (shelf.nodes[&node].0.clone(), self.given.is_multiple_of(2));
                    if !named {
                        *other.last_mut().unwrap() ^= 1;
                    }
                    wrong_now.push(of(digest));
                    bytes.push((other, named));
                } else {
                    bytes.push((shelf.nodes[&node].0.clone(), false));
                }
            }
            last_wrong = wrong_now;
            let said: Vec<Option<Vec<u8>>> = asks.iter().map(|(module, units, message)| match units {
                Some(units) => (self.runs)(&self.modules[module], *units, message),
                None => self.others.get(module).and_then(|other| other(message)),
            }).collect();
            // Also of those that another program asked for just now
            let wanted = WANTED.take();
            match &self.signers {
                Some(all) => assert!(wanted.is_subset(all), "nobody said that this one signs"),
                None => WANTED.with_borrow_mut(|all| all.extend(wanted)),
            }
            let more = Map::of("more").some("nodes", &bytes, |(b, named), out| {
                let node = Map::new().bytes("bytes", b);
                if *named { node.list("content", &[[0u8; 32]], |c, out| write_bytes(out, c)) } else { node }.write(out);
            }).some("signatures", &signatures, |s, out| s.write(out));
            let more = more.some("asks", &said, |v, out| match v {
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

    /// Takes `done`: puts the new nodes in the store, checks that every link names one that is there, and brings the topics up to date.
    fn done(&mut self, shelf: &mut Shelf, answer: &[u8], state: &mut State) -> Done {
        let mut f = Fields::open(answer).unwrap();
        assert_eq!(f.text("kind").unwrap(), "done", "{:?}", String::from_utf8_lossy(answer));
        type Roots = Vec<(u32, Option<Id>)>;
        fn roots(f: &mut Fields, name: &str) -> Read<Roots> {
            f.maps(name, |t| Ok((t.get("at")?, t.some("root")?)))
        }
        let topics = roots(&mut f, "topics").unwrap();
        enum Link { New(u32), From(Id, u32, u32) }
        type New = (usize, Id, Vec<u8>, Vec<Link>, u8);
        let nodes: Vec<New> = f.maps("nodes", |n| {
            let links = n.maps("links", |l| Ok(match l.some("new")? {
                Some(new) => Link::New(new),
                None => {
                    let (from, at, count) = (l.get("from")?, l.get("at")?, l.some::<u32>("count")?);
                    ensure(count != Some(1))?;
                    Link::From(from, at, count.unwrap_or(1))
                }
            }))?;
            n.get::<u16>("near")?;
            Ok((n.get::<u32>("topic")? as usize, n.get("digest")?, n.bytes("bytes")?.to_vec(), links, n.get::<u32>("level")? as u8))
        }).unwrap();
        let trace = f.maps("trace", |t| Ok(Traced {
            edit_keys: t.some("editKeys")?, witness: t.maybe_bytes("witness")?.map(<[u8]>::to_vec), keys: t.maybe_bytes("keys")?.map(<[u8]>::to_vec),
        })).unwrap();
        let each: Vec<Roots> = f.list("each", |r| (0..r.array()?).map(|_| {
            ledger::cbor::Reader::any(r).and_then(|one| { let mut f = Fields::open(one)?; let one = (f.get("at")?, f.some("root")?); f.end()?; Ok(one) })
        }).collect()).unwrap();
        // Adds are read by whoever merges
        f.list("adds", |r| r.any().map(|_| ())).unwrap();
        f.end().unwrap();
        let set = |state: &mut State, roots: &Roots, open: &[String]| {
            assert!(roots.windows(2).all(|two| two[0].0 < two[1].0));
            for (at, root) in roots {
                match root {
                    Some(root) => state.insert(open[*at as usize].clone(), *root),
                    None => state.remove(&open[*at as usize]),
                };
            }
        };
        let each = each.iter().scan(state.clone(), |state, roots| {
            set(state, roots, &self.open);
            Some(state.clone())
        }).collect();
        let mut made: Vec<(NodeId, u8)> = Vec::new();
        for (topic, digest, bytes, links, level) in &nodes {
            let name = &self.open[*topic];
            assert!(bytes.len() <= 8 * 1024 && links.len() <= 256, "{} bytes, {} links", bytes.len(), links.len());
            let links: Vec<NodeId> = links.iter().flat_map(|l| match l {
                Link::New(n) => {
                    let (id, below) = made[*n as usize];
                    assert!(below <= *level && nodes[*n as usize].0 == *topic);
                    vec![id]
                }
                Link::From(node, at, count) => shelf.nodes[&self.known.0[&(name.clone(), *node)]].1[*at as usize..(*at + *count) as usize].to_vec(),
            }).collect();
            let id = sha256(&[&sha256(bytes)[..], &links.concat()].concat());
            self.known.0.insert((name.clone(), *digest), id);
            // The top one of a state is called by its root
            if bytes[0] == 2 {
                shelf.tops.insert((name.clone(), *digest), id);
            }
            shelf.nodes.insert(id, (bytes.clone(), links));
            made.push((id, *level));
        }
        set(state, &topics, &self.open);
        for (name, root) in state.iter() {
            assert!(shelf.tops.contains_key(&(name.clone(), *root)), "no top for {name} {}", hex(root));
        }
        Done { state: state.clone(), judged: Vec::new(), trace, each, nodes: nodes.len(), topics: self.open.clone(), made: made.into_iter().map(|(id, _)| id).collect() }
    }
    pub fn start(&mut self, shelf: &mut Shelf, place: &Place, genesis: &[u8]) -> Done {
        let answer = self.send(shelf, &place.message("start", true).bytes("genesis", genesis).encode());
        let mut f = Fields::open(&answer).unwrap();
        assert_eq!(f.text("kind").unwrap(), "topics", "{:?}", String::from_utf8_lossy(&answer));
        self.open = f.list("names", |r| r.text().map(str::to_owned)).unwrap();
        let topics = |name: &String, out: &mut Vec<u8>| place.topic(name, None, true).write(out);
        let answer = self.send(shelf, &place.message("start", true).bytes("genesis", genesis).list("topics", &self.open.clone(), topics).encode());
        self.done(shelf, &answer, &mut State::new())
    }
    /// The topics that each payload can reach and how, and what it counts at most.
    pub fn bound(&mut self, place: &Place, payloads: &[&[u8]]) -> Vec<Bound> {
        let fact = |payload: &&[u8], out: &mut Vec<u8>| Map::new().bytes("payload", payload).bytes("seal", &[]).write(out);
        let answer = self.call(&place.message("bound", false).list("facts", payloads, fact).encode());
        let mut f = Fields::open(&answer).unwrap();
        assert_eq!(f.text("kind").unwrap(), "bounds");
        f.maps("facts", |f| {
            let uses = f.list("uses", |r| {
                let n = r.array()?;
                let (name, how, turn) = (r.text()?.to_owned(), r.text()?.to_owned(), if n > 2 { u64::read(r)? } else { 0 });
                assert!(n == 2 || (n == 3 && turn > 0));
                assert!(["read", "fixed", "write", "spend", "add"].contains(&&how[..]));
                Ok((name, how, turn))
            })?;
            assert!(uses.windows(2).all(|two| two[0].0 < two[1].0));
            let room = f.get("room")?;
            assert!(room >= 16 << 20);
            let signers = f.list("signers", |r| Ok(r.bytes()?.to_vec()))?;
            assert!(signers.windows(2).all(|two| two[0] < two[1]));
            Ok(Bound { fuel: f.get("fuel")?, room, uses, signers })
        }).unwrap()
    }
    pub fn run(&mut self, shelf: &mut Shelf, place: &Place, state: &State, facts: &[Fact], wants: Wants) -> Done {
        let mut state = state.clone();
        let bounds = self.bound(place, &facts.iter().map(|f| &f.payload[..]).collect::<Vec<_>>());
        // Each with whether anybody looks what is there
        let mut topics = BTreeMap::<String, bool>::new();
        for (name, how, _) in bounds.iter().flat_map(|b| &b.uses) {
            *topics.entry(name.clone()).or_default() |= how != "add" || !wants.merges;
        }
        self.open = topics.keys().cloned().collect();
        WANTED.take();
        self.signers = Some(facts.iter().filter_map(|f| f.author.clone()).chain(bounds.iter().flat_map(|b| b.signers.clone())).collect());
        let named: Vec<Vec<u8>> = topics.iter().map(|(name, seen)| if *seen { place.topic(name, state.get(name), true) } else { Map::new().text("name", name).value("unseen", &true) }.encode()).collect();
        self.facts = facts.len();
        let message = place.message("run", true).number("sinceMs", facts.first().map_or(0, |f| f.at_ms)).list("facts", facts, Fact::write).value("each", &wants.each);
        let message = message.list("topics", &named, |topic, out| out.extend(topic));
        let message = if let Some(trace) = wants.trace { message.text("trace", trace) } else { message };
        let message = if wants.trace == Some("evidence") { message.value("neighbours", &true) } else { message };
        let ready = self.send(shelf, &message.encode());
        assert_eq!(kind(&ready), "ready", "{:?}", String::from_utf8_lossy(&ready));
        let judged: Vec<Judged> = facts.iter().zip(&bounds).map(|(_, Bound { fuel: most, .. })| {
            let answer = self.next(shelf);
            let mut f = Fields::open(&answer).unwrap();
            assert_eq!(f.text("kind").unwrap(), "judged", "{:?}", String::from_utf8_lossy(&answer));
            let judged = Judged { code: f.text("code").unwrap().into(), stage: f.text("stage").unwrap().into(), fuel: f.get("fuel").unwrap(), answer: f.bytes("answer").unwrap().into(), lasts: f.some("lasts").unwrap().unwrap_or(false) };
            f.end().unwrap();
            assert!(judged.fuel <= *most);
            judged
        }).collect();
        let before = self.given;
        let answer = self.next(shelf);
        self.late = self.given - before;
        self.signers = None;
        let mut done = Done { judged, ..self.done(shelf, &answer, &mut state) };
        // What only came in, in the order of the facts
        let mut adds = BTreeMap::<String, Vec<Vec<u8>>>::new();
        let mut f = Fields::open(&answer).unwrap();
        f.list("adds", |r| (0..r.array()?).try_for_each(|_| {
            let mut one = Fields::open(r.any()?)?;
            let (at, add) = (one.get::<u32>("at")?, one.bytes("add")?.to_vec());
            one.end()?;
            adds.entry(self.open[at as usize].clone()).or_default().push(add);
            Ok(())
        })).unwrap();
        for (name, adds) in adds.into_iter().filter(|(name, _)| !topics[name]) {
            let merged = self.merge(shelf, place, &mut state, &name, &adds);
            done.nodes += merged.nodes;
            done.made.extend(merged.made);
        }
        Done { state, ..done }
    }
    pub fn merge(&mut self, shelf: &mut Shelf, place: &Place, state: &mut State, topic: &str, adds: &[Vec<u8>]) -> Done {
        let message = place.message("merge", true).put("topic", |out| place.topic(topic, state.get(topic), true).write(out));
        self.open = vec![topic.into()];
        let answer = self.send(shelf, &message.list("adds", adds, |add, out| write_bytes(out, add)).encode());
        self.done(shelf, &answer, state)
    }
    /// What it says of a step, in its own words.
    pub fn judge(&mut self, shelf: &Shelf, place: &Place, state: &State, fact: &Fact, evidence: &[u8], keys: Option<&[u8]>, committed: Option<&Id>) -> Vec<u8> {
        self.signers = None;
        self.open = self.bound(place, &[&fact.payload]).remove(0).uses.into_iter().map(|(name, ..)| name).collect();
        let topics: Vec<Vec<u8>> = self.open.iter().map(|name| place.topic(name, state.get(name), false).encode()).collect();
        self.facts = 1;
        let message = place.message("judge", false).list("topics", &topics, |t, out| out.extend(t)).put("fact", |out| fact.write(out)).bytes("evidence", evidence);
        let answer = self.send(shelf, &message.maybe("editKeys", keys).maybe("committed", committed.map(|c| &c[..])).encode());
        if kind(&answer) == "ready" { self.next(shelf) } else { answer }
    }
    /// Asks, with more topics each time it says that one is lacking.
    pub fn query(&mut self, shelf: &Shelf, place: &Place, state: &State, ask: &[u8]) -> Vec<u8> {
        self.open.clear();
        loop {
            let topics: Vec<Vec<u8>> = self.open.iter().map(|name| place.topic(name, state.get(name), true).encode()).collect();
            let message = place.message("query", false).list("topics", &topics, |t, out| out.extend(t)).text("interface", "ledger/read/1").bytes("ask", ask);
            let answer = self.send(shelf, &message.encode());
            let mut f = Fields::open(&answer).unwrap();
            if f.text("kind").unwrap() == "answer" {
                return f.bytes("bytes").unwrap().into();
            }
            assert_eq!(f.text("code").unwrap(), "topics");
            let name = f.text("name").unwrap().to_owned();
            assert!(!self.open.contains(&name));
            self.open.push(name);
        }
    }
    /// Brings a device's tables from one state to another, and says how many rows and answers that took.
    pub fn follow(&mut self, shelf: &Shelf, place: &Place, from: &State, to: &State, tables: &mut BTreeMap<String, Table>) -> (usize, usize) {
        let (mut rows, mut answers) = (0, 0);
        let names: std::collections::BTreeSet<&String> = from.keys().chain(to.keys()).collect();
        for name in names.into_iter().filter(|name| from.get(*name) != to.get(*name)) {
            self.open = vec![name.clone()];
            let message = place.message("changes", false).maybe("from", from.get(name).map(|f| &f[..])).text("interface", "ledger/rows/1");
            let mut answer = self.send(shelf, &message.put("topic", |out| place.topic(name, to.get(name), true).write(out)).encode());
            loop {
                answers += 1;
                if take_rows(&answer, tables, &mut rows).unwrap() {
                    break;
                }
                answer = self.next(shelf);
            }
        }
        (rows, answers)
    }
}
fn take_rows(answer: &[u8], tables: &mut BTreeMap<String, Table>, count: &mut usize) -> Read<bool> {
    let mut f = Fields::open(answer)?;
    assert_eq!(f.text("kind")?, "rows");
    f.maps("rows", |r| {
        *count += 1;
        let (table, key) = (r.text("table")?.to_owned(), r.bytes("key")?.to_vec());
        let labels = r.map("labels", |l| {
            let mut labels = BTreeMap::new();
            for name in ["asset", "named", "owner", "price", "thing", "program"] {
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
