//! The log's entry that brought a transaction, as a step shows it (Chronolog's `docs/ENTRY_FORMAT.md`; Spec 07 §3).
//!
//! An entry is a head and some parts under one root, each part with a salt of its own, so one can be shown without the others. A step shows two: the
//! command, which holds the transaction, and the approval, which names that command. Nothing of them is taken at its word. What they must have said is
//! written down here, from the ledger, the transaction and the author, and hashed; the signature holds only if just that was signed.
use crate::cbor::{head, write_bytes, write_text};
use crate::ids::Id;
use crate::record;
use alloc::{rc::Rc, vec::Vec};
use chronolog_tree::hash::pair;

record! {
    /// How a part leads to its entry's root: its salt, its place among the sorted leaves, and the digests beside its way up.
    Way { salt: Id = "salt", place: u64 = "place", beside: Vec<Id> = "beside", }
}
record! {
    /// The command, but for its input: that is the transaction.
    ShownCommand { way: Way = "way", fuel: Option<u64> = "fuel", name: Rc<str> = "name", topic: Rc<str> = "topic", }
}
record! {
    /// The author's signature. It may be one for several entries, among which this is number `index`.
    ShownSeal {
        path: Vec<Id> = "path",
        count: u32 = "count",
        index: u32 = "index",
        /// In a private ledger, the digest of what the entry was sealed into; the author signed that along with it.
        sealing: Option<Id> = "sealing",
        signature: Rc<[u8]> = "signature",
    }
}
record! {
    /// The entry that its author signed. Of one within a pseudonym's entry it is this one that programs go by, so the other needs no showing.
    ShownEntry {
        /// The date its author gave it.
        at: u64 = "at",
        /// Its author, whose key travels beside.
        by: Id = "by",
        seal: ShownSeal = "seal",
        command: ShownCommand = "command",
        approval: Way = "approval",
    }
}

/// `BLAKE3("chronolog/entry/v2/<use>")`
pub fn used_for(name: &str) -> Id {
    plain(&["chronolog/entry/v2/", name].concat().into_bytes())
}
pub fn plain(bytes: &[u8]) -> Id {
    *blake3::hash(bytes).as_bytes()
}
/// A part's leaf. An approval names a command by it.
pub fn leaf(part: &[u8], salt: &Id) -> Id {
    pair(&used_for("part"), salt, &plain(part))
}
const MOST_BESIDE: usize = 10;
impl Way {
    fn root(&self, part: &[u8]) -> Option<Id> {
        let up = self.beside.len();
        if !(2..=MOST_BESIDE).contains(&up) || self.place >> up != 0 {
            return None;
        }
        let inner = used_for("inner");
        let one_up = |own: Id, (level, beside): (usize, &Id)| if self.place >> level & 1 == 1 { pair(&inner, beside, &own) } else { pair(&inner, &own, beside) };
        Some(self.beside.iter().enumerate().fold(leaf(part, &self.salt), one_up))
    }
}
/// The root over `count` digests to which `path` leads from the one at `index`: the larger left half is a power of two.
fn together(own: &Id, index: u32, count: u32, path: &[Id]) -> Option<Id> {
    let Some((beside, rest)) = path.split_last() else { return (count == 1).then_some(*own) };
    if count < 2 {
        return None;
    }
    let left = count.next_power_of_two() / 2;
    let key = used_for("together");
    Some(if index < left { pair(&key, &together(own, index, left, rest)?, beside) } else { pair(&key, beside, &together(own, index - left, count - left, rest)?) })
}

/// What an author signs for `count` entries at once.
pub fn signed(count: u32, root: &Id) -> Vec<u8> {
    [&b"chronolog/entries/v2"[..], &count.to_le_bytes(), root].concat()
}
/// The id of the entry with this head and root.
pub fn entry_id(log: &Id, domain: &str, by: &Id, at: u64, root: &Id) -> Id {
    let mut out = Vec::new();
    head(&mut out, 4, 5);
    head(&mut out, 0, 2);
    write_bytes(&mut out, log);
    write_text(&mut out, domain);
    write_bytes(&mut out, by);
    head(&mut out, 0, at);
    pair(&used_for("id"), &plain(&out), root)
}
/// The part that holds the command, with `input` as canonical CBOR.
pub fn command_part(topic: &str, name: &str, input: &[u8], fuel: Option<u64>) -> Vec<u8> {
    let mut out = Vec::with_capacity(input.len() + 200);
    head(&mut out, 4, 4 + u64::from(fuel.is_some()));
    write_text(&mut out, "do/0");
    write_text(&mut out, topic);
    write_text(&mut out, name);
    out.extend_from_slice(input);
    if let Some(fuel) = fuel {
        head(&mut out, 0, fuel);
    }
    out
}
/// The part by which its author agreed to the commands with these leaves, and to no other.
pub fn approval_part(commands: &[Id]) -> Vec<u8> {
    let mut out = Vec::new();
    head(&mut out, 4, 2);
    write_text(&mut out, "approved");
    head(&mut out, 4, commands.len() as u64);
    commands.iter().for_each(|leaf| write_bytes(&mut out, leaf));
    out
}

impl ShownEntry {
    /// The entry's id, and what its author's signature has to be on if it was in this log and domain, and brought `input` and nothing else, to which its
    /// author had agreed. None if there is no such entry.
    pub fn of(&self, log: &Id, domain: &str, input: &[u8]) -> Option<(Id, Vec<u8>)> {
        self.among(log, domain, input, &[])
    }
    /// The same of an entry with more commands, which have these leaves. A log refuses such an entry to a ledger.
    pub fn among(&self, log: &Id, domain: &str, input: &[u8], others: &[Id]) -> Option<(Id, Vec<u8>)> {
        let c = &self.command;
        let command = command_part(&c.topic, &c.name, input, c.fuel);
        let root = c.way.root(&command)?;
        if self.approval.root(&approval_part(&[&[leaf(&command, &c.way.salt)], others].concat()))? != root {
            return None;
        }
        let s = &self.seal;
        let id = entry_id(log, domain, &self.by, self.at, &root);
        let copy = s.sealing.map_or(id, |sealing| pair(&used_for("sent"), &id, &sealing));
        if s.index >= s.count || s.path.len() > MOST_BESIDE {
            return None;
        }
        Some((id, signed(s.count, &together(&copy, s.index, s.count, &s.path)?)))
    }
}
