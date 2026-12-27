//! Entries as Chronolog makes them (`docs/ENTRY_FORMAT.md`), for whoever tests what a step shows of one.
use chronolog_tree::hash::{node, pair};
use ledger::cbor::{decode, encode, Cbor, Malformed};
use ledger::entry::{approval_part, command_part, entry_id, leaf, plain, signed, used_for, ShownCommand, ShownEntry, ShownSeal, Way};
use ledger::ids::Id;
use ledger::maps::{Fields, Map};

/// An entry with one command and what else its author put into it, each part as its CBOR in the order of the entry.
pub struct Made {
    pub root: Id,
    ways: Vec<Way>,
}
fn salt(seed: &Id, index: u32) -> Id {
    let mut block = [0; 64];
    block[..32].copy_from_slice(seed);
    block[32..36].copy_from_slice(&index.to_le_bytes());
    node(&used_for("salt"), &block)
}
/// The leaf that part `index` has under this seed.
pub fn leaf_of(seed: &Id, index: u32, part: &[u8]) -> Id {
    leaf(part, &salt(seed, index))
}
pub fn parts(seed: &Id, parts: &[Vec<u8>]) -> Made {
    let size = parts.len().next_power_of_two().max(4);
    let mut leaves: Vec<(Id, usize)> = (0..size)
        .map(|i| {
            let salt = salt(seed, i as u32);
            (parts.get(i).map_or_else(|| pair(&used_for("empty"), &salt, &[0; 32]), |part| leaf(part, &salt)), i)
        })
        .collect();
    leaves.sort_unstable();
    let mut ways: Vec<Way> = (0..parts.len())
        .map(|i| Way { salt: salt(seed, i as u32), place: leaves.iter().position(|(_, at)| *at == i).unwrap_or_default() as u64, beside: Vec::new() })
        .collect();
    let mut row: Vec<Id> = leaves.into_iter().map(|(digest, _)| digest).collect();
    for level in 0.. {
        let [root] = row[..] else {
            ways.iter_mut().for_each(|way| way.beside.push(row[(way.place >> level ^ 1) as usize]));
            row = row.chunks_exact(2).map(|two| pair(&used_for("inner"), &two[0], &two[1])).collect();
            continue;
        };
        return Made { root, ways };
    }
    unreachable!()
}
impl Made {
    pub fn way(&self, part: usize) -> Way {
        self.ways[part].clone()
    }
}
/// The entry in which somebody brings `payload` and agrees to it, still without a signature, and what is to be signed for it.
pub fn entry(log: &Id, domain: &str, by: &Id, at: u64, topic: &str, payload: &[u8]) -> (Id, Vec<u8>, ShownEntry) {
    let seed = plain(&[&by[..], payload, &encode(&at)].concat());
    let input = encode(&std::rc::Rc::<[u8]>::from(payload));
    let command = command_part(topic, "transition", &input, None);
    let approval = approval_part(&[leaf_of(&seed, 0, &command)]);
    let made = parts(&seed, &[command, approval]);
    let shown = ShownEntry {
        at,
        by: *by,
        seal: ShownSeal { path: Vec::new(), count: 1, index: 0, sealing: None, signature: Vec::new().into() },
        command: ShownCommand { way: made.way(0), fuel: None, name: "transition".into(), topic: topic.into() },
        approval: made.way(1),
    };
    let id = entry_id(log, domain, by, at, &made.root);
    (id, signed(1, &id), shown)
}

/// Asked with the entry's log and domain, who signs it, its time, its topic and its payload: the entry with nothing yet where its signature goes, and what is to be signed.
pub fn made(raw: &[u8]) -> Option<Vec<u8>> {
    let answer = || {
        let mut f = Fields::open(raw)?;
        let (log, domain, by) = (f.get("log")?, f.text("domain")?, f.get("by")?);
        let (id, message, entry) = entry(&log, domain, &by, f.get("atMs")?, f.text("topic")?, f.bytes("payload")?);
        f.end()?;
        Ok::<_, Malformed>(Map::new().bytes("id", &id).bytes("message", &message).value("entry", &entry).encode())
    };
    answer().ok()
}
/// Asked with a log and domain, an entry shown and its input: the entry's id and what its author signed; nothing in it if there is no such entry.
pub fn entered(raw: &[u8]) -> Option<Vec<u8>> {
    let answer = || {
        let mut f = Fields::open(raw)?;
        let (log, domain, entry) = (f.get("log")?, f.text("domain")?, decode::<ShownEntry>(f.bytes("entry")?)?);
        let is = entry.among(&log, domain, f.bytes("input")?, &f.list("others", Cbor::read)?);
        f.end()?;
        Ok::<_, Malformed>(Map::new().maybe("id", is.as_ref().map(|(id, _)| &id[..])).maybe("message", is.as_ref().map(|(_, message)| &message[..])).encode())
    };
    answer().ok()
}
