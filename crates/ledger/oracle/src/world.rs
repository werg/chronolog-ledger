//! Ledgers for the suites: public states that stay as they were, and one instance of the program that takes a transaction from one to the next
//! by the messages a replica sends it. What a host keeps and shows of a history is here too: steps with their evidence, rows with their proofs.
use crate::entries;
use crate::host::{Fact, Host, Known, Place, Shelf, State, Verify, Wants};
use crate::Rowed;
use chronolog_tree::nodes::Nodes;
use chronolog_tree::seat::{slots_bytes, Person};
use chronolog_tree::{layout, Edit, Error, Store, What};
use ledger::cbor::{decode, write_bytes, Cbor, Malformed, Read};
use ledger::entry::ShownEntry;
use ledger::findings::{Above, TopicRoot};
use ledger::ids::Id;
use ledger::imports::ShownPart;
use ledger::messages::{Fields, Map};
use ledger::state::{Fault, Rule, Stop, Table, Topic};
use ledger::tree::{path, Part, Tree};
use std::collections::{BTreeMap, HashMap};

pub struct World {
    pub host: Host,
    shelf: Shelf,
    states: Vec<Option<State>>,
    /// How many states need each node, and which ones each state brought.
    uses: HashMap<Id, u32>,
    brought: Vec<Vec<Id>>,
}
impl World {
    pub fn new(verify: Verify) -> Self {
        Self { host: Host::among_others(verify), shelf: Shelf::default(), states: vec![Some(State::new())], uses: HashMap::new(), brought: vec![Vec::new()] }
    }
    fn state(&self, at: usize) -> &State {
        self.states[at].as_ref().expect("a state that is still kept")
    }
    fn keep(&mut self, state: State, made: Vec<Id>) -> usize {
        for node in &made {
            *self.uses.entry(*node).or_default() += 1;
        }
        self.states.push(Some(state));
        self.brought.push(made);
        self.states.len() - 1
    }
    /// Lets a state go that no other was made from.
    fn drop_state(&mut self, at: usize) {
        for node in std::mem::take(&mut self.brought[at]) {
            let uses = self.uses.get_mut(&node).expect("a node in use");
            *uses -= 1;
            if *uses == 0 {
                self.uses.remove(&node);
                self.shelf.nodes.remove(&node);
            }
        }
        for top in self.states[at].take().into_iter().flatten() {
            if self.shelf.tops.get(&top).is_some_and(|node| !self.shelf.nodes.contains_key(node)) {
                self.shelf.tops.remove(&top);
            }
        }
    }

    /// One topic of a state, and what `read` finds in it.
    fn topic<T>(&mut self, at: usize, topic: &Topic, mut read: impl FnMut(&mut Tree) -> Rule<T>) -> (Tree, T) {
        let (name, mut tree) = (topic.name(), Tree::open(None, None).unwrap());
        tree.go(self.state(at).get(&name)).unwrap();
        loop {
            let missing = match read(&mut tree) {
                Ok(found) => return (tree, found),
                Err(Stop::Fault(Fault::Missing(_, digest))) => digest,
                Err(stop) => panic!("{name}: {stop:?}"),
            };
            let node = self.host.find(&self.shelf, &name, &missing, tree.place_of(&missing));
            assert!(tree.load(&missing, &self.shelf.nodes[&node].0).unwrap());
        }
    }
    /// Another state, with these rows in place of what was there.
    pub fn set(&mut self, at: usize, rows: Vec<Rowed>) -> usize {
        let mut topics: BTreeMap<Topic, Vec<_>> = BTreeMap::new();
        for ((topic, table, key), row) in rows {
            topics.entry(topic).or_default().push(((table, key), row));
        }
        let (mut state, mut made) = (self.state(at).clone(), Vec::new());
        for (topic, rows) in topics {
            let (mut tree, _) = self.topic(at, &topic, |tree| {
                tree.write(Default::default(), rows.clone());
                tree.commit(false).map(|_| ())
            });
            made.extend(self.host.put(&mut self.shelf, &mut state, &topic.name(), &mut tree).made);
        }
        self.keep(state, made)
    }
    pub fn row(&mut self, at: usize, (topic, table, key): &ledger::state::Key) -> Option<Vec<u8>> {
        self.topic(at, topic, |tree| tree.get(*table, key)).1
    }
    /// All rows but the marks that go after their time.
    pub fn rows(&mut self, at: usize) -> Vec<Rowed> {
        let mut all = Vec::new();
        for name in self.state(at).keys().cloned().collect::<Vec<_>>() {
            let topic = Topic::read(&name).unwrap();
            let (_, rows) = self.topic(at, &topic, |tree| {
                let is = tree.root();
                let (is, mut rows, mut after) = (tree.state(is.as_ref())?, Vec::new(), None);
                loop {
                    match tree.differ(None, is, after.as_ref(), 1000)? {
                        Part::Lacking(parts) => return Err(Stop::Fault(Fault::Missing(None, parts[0]))),
                        Part::Rows(some, more) => {
                            rows.extend(some);
                            match more {
                                Some(place) => after = Some(place),
                                None => return Ok(rows),
                            }
                        }
                    }
                }
            });
            all.extend(rows.into_iter().map(|((table, key), row)| ((topic, table, key), row)));
        }
        all
    }

    /// The tree of all topics, of which each is only known by its root.
    fn names(&self, at: usize) -> (Store, Nodes, chronolog_tree::Id) {
        let (mut store, mut nodes) = (Store::new(), Nodes::public());
        let empty = nodes.build(&mut store, &[0xa0]).unwrap();
        let paths: Vec<_> = self.state(at).iter().map(|(name, root)| ([layout::text(name)], root)).collect();
        let edits: Vec<Edit> = paths.iter().map(|(path, root)| Edit { path, what: What::Known { root, private: false } }).collect();
        let tree = if edits.is_empty() { empty } else { nodes.edit(&mut store, empty, &edits).unwrap() };
        (store, nodes, tree)
    }
    pub fn root(&self, at: usize) -> Id {
        let (store, _, tree) = self.names(at);
        store.digest(tree)
    }
    /// What shows a row in the tree of all topics, or that there is none.
    pub fn prove(&self, at: usize, (topic, table, key): &ledger::state::Key) -> Vec<u8> {
        let (mut store, mut nodes, tree) = self.names(at);
        let (name, mut known) = (topic.name(), Known::default());
        let path = [vec![layout::text(&name)], path(*table, key)].concat();
        loop {
            match store.get(tree, &path) {
                Ok(_) => break,
                Err(Error::Missing(digest)) => {
                    let node = known.find(&self.shelf, &name, &digest, nodes.place_of(&digest));
                    nodes.load(&mut store, &digest, &self.shelf.nodes[&node].0).unwrap();
                }
                Err(e) => panic!("{name}: {e:?}"),
            }
        }
        store.start_recording();
        store.get(tree, &path).unwrap();
        store.recorded(tree, false).unwrap()
    }
    /// Where the topics of a step stand, for whoever sees that some of them get other roots.
    fn above(&self, at: usize, topics: &[String], after: &State) -> Above {
        let (mut store, _, tree) = self.names(at);
        store.start_recording();
        let paths: Vec<_> = topics.iter().map(|name| [layout::text(name)]).collect();
        let topics: Vec<TopicRoot> = topics.iter().zip(&paths).map(|(name, path)| TopicRoot { name: name[..].into(), root: store.root_at(tree, path).unwrap() }).collect();
        let edits: Vec<Edit> = topics.iter().zip(&paths).filter(|(topic, _)| after.get(&topic.name[..]) != topic.root.as_ref()).map(|(topic, path)| {
            Edit { path, what: after.get(&topic.name[..]).map_or(What::Gone, |root| What::Known { root, private: false }) }
        }).collect();
        if !edits.is_empty() {
            store.edit(tree, &edits, None).unwrap();
        }
        Above { keys: None, topics, witness: store.recorded(tree, true).unwrap().into() }
    }

    /// Runs one fact, and says what a member has to keep of it if others are to see it.
    pub fn run(&mut self, at: usize, place: &Place, fact: &Fact, shows: bool) -> Ran {
        let before = self.state(at).clone();
        let wants = Wants { trace: shows.then_some("evidence"), ..Wants::default() };
        let mut done = self.host.run(&mut self.shelf, place, &before, std::slice::from_ref(fact), wants);
        let judged = done.judged.remove(0);
        let shown = shows.then(|| Seen { above: self.above(at, &done.topics, &done.state), witness: done.trace.remove(0).witness.unwrap_or_default().into() });
        // What was refused leaves everything as it was, but for what it paid
        let state = if done.state == before { at } else { self.keep(done.state, done.made) };
        Ran { code: judged.code, stage: judged.stage, fuel: judged.fuel, lasts: judged.lasts, state, shown }
    }

    /// The answer to one request: a map with its `kind` and what that takes.
    pub fn answer(&mut self, raw: &[u8]) -> Read<Vec<u8>> {
        let mut f = Fields::open(raw)?;
        let asks = f.text("kind")?.to_owned();
        let at = f.get::<u32>("state")? as usize;
        let is = |world: &Self, at: usize| Map::new().number("state", at as u64).bytes("root", &world.root(at)).encode();
        let answer = match &asks[..] {
            "set" => {
                let rows = f.list("rows", |r| {
                    r.tuple(2)?;
                    Ok((crate::key_at(r)?, Cbor::read(r)?))
                })?;
                let rows = rows.into_iter().map(|(key, row): (_, Option<std::rc::Rc<[u8]>>)| (key, row.map(|row| row.to_vec()))).collect();
                let at = self.set(at, rows);
                is(self, at)
            }
            "drop" => {
                self.drop_state(at);
                Map::new().encode()
            }
            "rows" => {
                let rows = self.rows(at);
                Map::new().list("rows", &rows, |((topic, table, key), row), out| {
                    Map::new().text("topic", &topic.name()).text("table", table.name()).bytes("key", key).bytes("row", row.as_ref().unwrap()).write(out);
                }).encode()
            }
            "row" => {
                let key = f.list("key", |r| Ok(r.any()?.to_vec()))?;
                let row = self.row(at, &named(&key)?);
                Map::new().maybe("row", row.as_deref()).encode()
            }
            "prove" => {
                let key = f.list("key", |r| Ok(r.any()?.to_vec()))?;
                Map::new().bytes("proof", &self.prove(at, &named(&key)?)).encode()
            }
            "ask" => {
                let place = place(&mut f)?;
                let state = self.state(at).clone();
                Map::new().bytes("answers", &self.host.query(&self.shelf, &place, &state, f.bytes("questions")?)).encode()
            }
            "bound" => {
                let place = place(&mut f)?;
                let bound = self.host.bound(&place, &[f.bytes("payload")?]).remove(0);
                Map::new().number("fuel", bound.fuel).number("room", bound.room).list("signers", &bound.signers, |id, out| write_bytes(out, id)).encode()
            }
            // An entry in which somebody brings a payload, with nothing yet where its signature goes, and what is to be signed
            "entry" => {
                let (log, domain, by) = (f.get("log")?, f.text("domain")?, f.get("by")?);
                let (id, message, entry) = entries::entry(&log, domain, &by, f.get("atMs")?, f.text("topic")?, f.bytes("payload")?);
                Map::new().bytes("id", &id).bytes("message", &message).value("entry", &entry).encode()
            }
            // The id of an entry that is shown with this input, and what its author signed; nothing if there is none
            "entered" => {
                let (log, domain, entry) = (f.get("log")?, f.text("domain")?, decode::<ShownEntry>(f.bytes("entry")?)?);
                let is = entry.among(&log, domain, f.bytes("input")?, &f.list("others", Cbor::read)?);
                Map::new().maybe("id", is.as_ref().map(|(id, _)| &id[..])).maybe("message", is.as_ref().map(|(_, message)| &message[..])).encode()
            }
            // The seat that a log has for a person: its record in the list, and the two slots that one of their devices shows for a cohort
            "seat" => {
                let person = Person { fact: f.get("fact")?, seat: f.get("seat")?, devices: f.get("devices")?, cohorts: Vec::from([(f.get("cohort")?, f.get("until")?)]) };
                let slots = person.show(&f.get("device")?, person.cohorts[0].0).ok_or(Malformed)?;
                Map::new().bytes("record", &person.record(&[0; 64]).ok_or(Malformed)?).bytes("slots", &slots_bytes(&slots)).encode()
            }
            "run" => {
                let place = place(&mut f)?;
                let shown: Vec<ShownPart> = f.some::<Vec<std::rc::Rc<[u8]>>>("shown")?.unwrap_or_default().into_iter().map(|b| decode(&b)).collect::<Read<_>>()?;
                let fact = Fact { id: f.get("id")?, at_ms: f.get("atMs")?, author: f.maybe_bytes("author")?.map(<[u8]>::to_vec), payload: f.bytes("payload")?.into(), shown, right: None };
                let ran = self.run(at, &place, &fact, f.get("shows")?);
                let said = Map::new().text("code", &ran.code).text("stage", &ran.stage).number("fuel", ran.fuel).put("after", |out| out.extend(is(self, ran.state)));
                match &ran.shown {
                    Some(seen) => said.value("above", &seen.above).bytes("witness", &seen.witness).encode(),
                    None => said.encode(),
                }
            }
            _ => return Err(Malformed),
        };
        f.end()?;
        Ok(answer)
    }
}
fn place(f: &mut Fields) -> Read<Place> {
    Ok(Place { log: f.get("log")?, domain: f.text("domain")?.into(), creator: [0; 32], module: crate::host::MODULE, config: f.bytes("config")?.into(), keys: Vec::new() })
}
fn named(key: &[Vec<u8>]) -> Read<ledger::state::Key> {
    let [topic, table, key] = key else { return Err(Malformed) };
    let (topic, table): (std::rc::Rc<str>, std::rc::Rc<str>) = (decode(topic)?, decode(table)?);
    let key: std::rc::Rc<[u8]> = decode(key)?;
    Ok((Topic::read(&topic).ok_or(Malformed)?, *Table::ALL.iter().find(|t| t.name() == &*table).ok_or(Malformed)?, key.to_vec()))
}
/// What shows a step to others.
pub struct Seen {
    pub above: Above,
    pub witness: std::rc::Rc<[u8]>,
}
pub struct Ran {
    pub code: String,
    pub stage: String,
    pub fuel: u64,
    pub lasts: bool,
    pub state: usize,
    pub shown: Option<Seen>,
}
