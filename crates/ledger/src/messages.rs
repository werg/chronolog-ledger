//! The messages between a host and a batch program (Spec 11 §2): canonical CBOR, maps with texts as keys. A field that does not apply is left
//! out, and one that nobody knows is refused, so no message has a part that one side reads and the other does not.
use crate::cbor::{all_of, encode, ensure, head, write_bytes, write_text, Cbor, Malformed, Read, Reader};
use crate::findings::{LedgerRules, TopicRoot};
use crate::ids::Id;
use crate::imports::write_shown_parts;
use crate::judge::Fact;
use crate::state::{Fault, Verdict};
use alloc::vec::Vec;
use chronolog_tree::nodes::{Link, Node};

/// The most a message may have. Its parts have limits of their own.
const MAX_MESSAGE: usize = 64 << 20;

/// One map of a message, field by field, whichever are there.
pub struct Fields<'a>(Vec<(&'a str, &'a [u8])>);
impl<'a> Fields<'a> {
    fn read(r: &mut Reader<'a>) -> Read<Self> {
        let mut all: Vec<(&str, &[u8])> = Vec::new();
        for _ in 0..r.map()? {
            let name = r.text()?;
            ensure(all.last().is_none_or(|(last, _)| crate::reader::before(last, name)))?;
            all.push((name, r.any()?));
        }
        Ok(Self(all))
    }
    pub fn open(message: &'a [u8]) -> Read<Self> {
        ensure(message.len() <= MAX_MESSAGE)?;
        all_of(message, Self::read)
    }
    pub fn has(&self, name: &str) -> bool {
        self.0.iter().any(|(n, _)| *n == name)
    }
    /// The bytes of a field's value.
    pub fn raw(&mut self, name: &str) -> Option<&'a [u8]> {
        let at = self.0.iter().position(|(n, _)| *n == name)?;
        Some(self.0.remove(at).1)
    }
    fn by<T>(&mut self, name: &str, read: impl FnOnce(&mut Reader<'a>) -> Read<T>) -> Read<Option<T>> {
        self.raw(name).map(|raw| all_of(raw, read)).transpose()
    }
    pub fn some<T: Cbor>(&mut self, name: &str) -> Read<Option<T>> {
        self.by(name, |r| T::read(r))
    }
    pub fn get<T: Cbor>(&mut self, name: &str) -> Read<T> {
        self.some(name)?.ok_or(Malformed)
    }
    pub fn text(&mut self, name: &str) -> Read<&'a str> {
        self.by(name, |r| r.text())?.ok_or(Malformed)
    }
    pub fn maybe_bytes(&mut self, name: &str) -> Read<Option<&'a [u8]>> {
        self.by(name, |r| r.bytes())
    }
    pub fn bytes(&mut self, name: &str) -> Read<&'a [u8]> {
        self.maybe_bytes(name)?.ok_or(Malformed)
    }
    /// A list that is left out when nothing is in it.
    pub fn list<T>(&mut self, name: &str, mut read: impl FnMut(&mut Reader<'a>) -> Read<T>) -> Read<Vec<T>> {
        Ok(self.by(name, |r| (0..r.array()?).map(|_| read(r)).collect())?.unwrap_or_default())
    }
    pub fn maps<T>(&mut self, name: &str, mut read: impl FnMut(&mut Self) -> Read<T>) -> Read<Vec<T>> {
        self.list(name, |r| Self::read(r)?.whole(&mut read))
    }
    pub fn map<T>(&mut self, name: &str, read: impl FnOnce(&mut Self) -> Read<T>) -> Read<T> {
        self.by(name, Self::read)?.ok_or(Malformed)?.whole(read)
    }
    fn whole<T>(mut self, read: impl FnOnce(&mut Self) -> Read<T>) -> Read<T> {
        let x = read(&mut self)?;
        self.end()?;
        Ok(x)
    }
    pub fn end(self) -> Read<()> {
        ensure(self.0.is_empty())
    }
}

/// A map that is written: its fields in any order, each with its value in CBOR.
pub struct Map(Vec<(&'static str, Vec<u8>)>);
impl Map {
    pub fn new() -> Self {
        Self(Vec::new())
    }
    pub fn of(kind: &'static str) -> Self {
        Self::new().text("kind", kind)
    }
    pub fn put(mut self, name: &'static str, write: impl FnOnce(&mut Vec<u8>)) -> Self {
        let mut out = Vec::new();
        write(&mut out);
        self.0.push((name, out));
        self
    }
    pub fn text(self, name: &'static str, text: &str) -> Self {
        self.put(name, |out| write_text(out, text))
    }
    pub fn bytes(self, name: &'static str, bytes: &[u8]) -> Self {
        self.put(name, |out| write_bytes(out, bytes))
    }
    pub fn number(self, name: &'static str, n: u64) -> Self {
        self.put(name, |out| n.write(out))
    }
    pub fn value(self, name: &'static str, x: &impl Cbor) -> Self {
        self.put(name, |out| x.write(out))
    }
    pub fn maybe(self, name: &'static str, bytes: Option<&[u8]>) -> Self {
        match bytes {
            Some(bytes) => self.bytes(name, bytes),
            None => self,
        }
    }
    pub fn list<T>(self, name: &'static str, all: &[T], write: impl Fn(&T, &mut Vec<u8>)) -> Self {
        self.put(name, |out| {
            head(out, 4, all.len() as u64);
            all.iter().for_each(|x| write(x, out));
        })
    }
    /// Left out when nothing is in it.
    pub fn some<T>(self, name: &'static str, all: &[T], write: impl Fn(&T, &mut Vec<u8>)) -> Self {
        if all.is_empty() { self } else { self.list(name, all, write) }
    }
    pub fn write(mut self, out: &mut Vec<u8>) {
        self.0.sort_by_key(|(name, _)| (name.len(), *name));
        head(out, 5, self.0.len() as u64);
        for (name, value) in self.0 {
            write_text(out, name);
            out.extend(value);
        }
    }
    pub fn encode(self) -> Vec<u8> {
        let mut out = Vec::new();
        self.write(&mut out);
        out
    }
}
impl Default for Map {
    fn default() -> Self {
        Self::new()
    }
}

/// What convinces a judge of one step.
pub struct Shown<'a> {
    pub witness: &'a [u8],
    /// Of a private ledger: the keys of this one edit, and the hash of them that the step's signer committed to.
    pub edit_keys: Option<&'a [u8]>,
    pub committed: Option<Id>,
}
/// The input of the command that brings a transaction without evidence, as every one of a ledger does that others check.
pub fn payload(transaction: &[u8]) -> Vec<u8> {
    encode(&crate::program::Payload { pays: None, evidence: Vec::new(), transaction: transaction.into() })
}
/// What is asked of another ledger's own program about one of its steps. It is not told who made that log, since only a genesis says something of them.
pub fn judge_message(rules: &LedgerRules, topics: &[TopicRoot], transaction: &[u8], fact: &Fact, shown: &Shown) -> Vec<u8> {
    // Only a genesis asks who made the log
    let place = Map::new().bytes("log", &rules.log_id).text("domain", &rules.domain_id).bytes("creator", &[0; 32]).bytes("module", &rules.module);
    let author = fact.author.as_ref().map(|by| &by[..]);
    let fact_map = Map::new().bytes("id", &fact.id).maybe("author", author).number("atMs", fact.at_ms).bytes("payload", &payload(transaction)).bytes("seal", &[]);
    let fact_map = if fact.shown.is_empty() { fact_map } else { fact_map.put("shown", |out| write_shown_parts(&fact.shown, None, out)) };
    let message = Map::of("judge").bytes("config", &rules.config).put("place", |out| place.write(out)).put("fact", |out| fact_map.write(out));
    let message = message.list("topics", topics, |TopicRoot { name, root }, out| Map::new().text("name", name).maybe("root", root.as_ref().map(|id| &id[..])).write(out));
    message.bytes("evidence", shown.witness).maybe("editKeys", shown.edit_keys).maybe("committed", shown.committed.as_ref().map(|id| &id[..])).encode()
}

pub fn verdict(v: &Verdict) -> Vec<u8> {
    let says = |word| Map::of("verdict").text("says", word);
    match v {
        Verdict::None => says("none"),
        Verdict::Short => says("short"),
        Verdict::Keys => says("keys"),
        Verdict::Outcome { code, stage, fuel, answer, roots } => {
            let root = |root: &Option<Id>, out: &mut Vec<u8>| Map::new().maybe("root", root.as_ref().map(|id| &id[..])).write(out);
            says("outcome").text("code", code).text("stage", stage).number("fuel", *fuel).bytes("answer", answer).list("topics", roots, root)
        }
    }
    .encode()
}
/// What a call made of its topics: the root of each by its place among them, none if nothing is in it.
pub fn write_roots(roots: &[(usize, Option<Id>)], out: &mut Vec<u8>) {
    head(out, 4, roots.len() as u64);
    for (at, root) in roots {
        Map::new().number("at", *at as u64).maybe("root", root.as_ref().map(|id| &id[..])).write(out);
    }
}
/// The longest answer to an author that a host takes.
const MAX_ANSWER: usize = 65_536;
/// Another program's verdict. It may have been written by anybody.
pub fn read_verdict(bytes: &[u8]) -> Read<Verdict> {
    let mut f = Fields::open(bytes)?;
    ensure(f.text("kind")? == "verdict")?;
    let v = match f.text("says")? {
        "none" => Verdict::None,
        "short" => Verdict::Short,
        "keys" => Verdict::Keys,
        "outcome" => {
            let (code, stage, fuel, answer) = (f.text("code")?.into(), f.text("stage")?.into(), f.get("fuel")?, f.bytes("answer")?.to_vec());
            ensure(answer.len() <= MAX_ANSWER)?;
            Verdict::Outcome { code, stage, fuel, answer, roots: f.maps("topics", |t| t.some("root"))? }
        }
        _ => return Err(Malformed),
    };
    f.end()?;
    Ok(v)
}

pub fn fault(f: &Fault) -> Vec<u8> {
    if let Fault::Topic(name) = f {
        return Map::of("fault").text("code", "topics").text("name", name).encode();
    }
    let (code, digest) = match f {
        Fault::State(_) => ("state", None),
        Fault::Key(digest) => ("key", Some(digest)),
        Fault::Neighbours => ("neighbours", None),
        Fault::Time => ("time", None),
        // Neither is an answer; it would be a mistake here, and nothing may be decided on it
        Fault::Memory | Fault::Missing(..) | Fault::Asked | Fault::Topic(_) => ("memory", None),
    };
    Map::of("fault").text("code", code).maybe("digest", digest.map(|d| &d[..])).encode()
}
/// A node that a call has made for a topic. `before`: how many there were before those that came with it.
pub struct NewNode {
    pub topic: usize,
    pub before: usize,
    pub node: Node,
}
/// The nodes that a call has made, each with the number of its topic and with links that stand side by side in one.
pub fn write_nodes(nodes: &[NewNode], out: &mut Vec<u8>) {
    head(out, 4, nodes.len() as u64);
    // A new one is named by its place among all, and the tree counts those of one call for one topic
    for NewNode { topic, before, node } in nodes {
        let mut links: Vec<(Link, u64)> = Vec::new();
        for link in &node.links {
            match (links.last_mut(), link) {
                (Some((Link::From { node, at }, count)), Link::From { node: next, at: to }) if node == next && u64::from(*at) + *count == u64::from(*to) => *count += 1,
                _ => links.push((*link, 1)),
            }
        }
        let link = |(link, count): &(Link, u64), out: &mut Vec<u8>| match link {
            Link::New(n) => Map::new().number("new", u64::from(*n) + *before as u64).write(out),
            // No state lies in another one here
            Link::Root(root) => Map::new().bytes("root", root).write(out),
            Link::From { node, at } => {
                let from = Map::new().bytes("from", node).number("at", u64::from(*at));
                if *count == 1 { from } else { from.number("count", *count) }.write(out);
            }
        };
        let map = Map::new().number("topic", *topic as u64).bytes("digest", &node.digest).bytes("bytes", &node.bytes).list("links", &links, link);
        map.number("level", u64::from(node.level)).number("near", u64::from(node.near)).write(out);
    }
}

/// What one topic shows of a step: the tree's own witness for all that was read and written, none if nothing was there, and the bytes of the rows that
/// stand in it by their length and root only.
pub type TopicShown<'a> = (Option<&'a [u8]>, Vec<Vec<u8>>);
/// The evidence of a step, topic by topic in the order it names them.
pub fn write_evidence(topics: &[(Option<Vec<u8>>, Vec<Vec<u8>>)]) -> Vec<u8> {
    let topic = |(witness, long): &(Option<Vec<u8>>, Vec<Vec<u8>>), out: &mut Vec<u8>| {
        Map::new().some("long", long, |row, out| write_bytes(out, row)).maybe("witness", witness.as_deref()).write(out);
    };
    Map::new().list("topics", topics, topic).encode()
}
pub fn read_evidence(bytes: &[u8]) -> Read<Vec<TopicShown<'_>>> {
    let mut f = Fields::open(bytes)?;
    let topics = f.maps("topics", |t| Ok((t.maybe_bytes("witness")?, t.list("long", |r| Ok(r.bytes()?.to_vec()))?)))?;
    f.end()?;
    Ok(topics)
}

/// The words of a refusal or a stage, for whoever shows them.
pub fn stage(n: u8) -> &'static str {
    ["bytes", "syntax", "signatures", "reading", "asking", "deal", "commit"].get(n as usize).copied().unwrap_or("commit")
}
/// `lasts`: whether it is refused for good.
pub fn outcome(code: &str, at: u8, fuel: u64, answer: &[u8], lasts: bool) -> Vec<u8> {
    let judged = Map::of("judged").text("code", code).text("stage", stage(at)).number("fuel", fuel).bytes("answer", answer);
    if lasts { judged.value("lasts", &true) } else { judged }.encode()
}
