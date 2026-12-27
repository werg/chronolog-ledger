//! What the ledger says to another ledger's program about one of its steps, and hears of it (Chronolog's docs/BATCH_PROGRAMS.md).
use crate::cbor::{encode, ensure, Malformed, Read};
use crate::findings::{LedgerRules, TopicRoot};
use crate::ids::Id;
use crate::imports::write_shown_parts;
use crate::judge::Fact;
use crate::maps::{Fields, Map};
use alloc::{string::String, vec::Vec};

/// What a judged step comes to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// This is no evidence for that step.
    None,
    /// It shows too little.
    Short,
    /// The keys that the step's signer committed to do not fit it.
    Keys,
    /// `answer`: what the program told the transaction's author. `roots`: of the topics that were shown, in their order; none for one with nothing in it.
    Outcome { code: String, stage: String, fuel: u64, answer: Vec<u8>, roots: Vec<Option<Id>> },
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
    encode(&crate::program::Payload { evidence: Vec::new(), transaction: transaction.into() })
}
/// What is asked of another ledger's own program about one of its steps. It is not told who made that log, since only a genesis says something of them.
pub fn judge_message(rules: &LedgerRules, topics: &[TopicRoot], transaction: &[u8], fact: &Fact, shown: &Shown) -> Vec<u8> {
    // Only a genesis asks who made the log
    let place = Map::new().bytes("log", &rules.log_id).text("domain", &rules.domain_id).bytes("creator", &[0; 32]).bytes("module", &rules.module);
    let author = fact.author.as_ref().map(|by| &by[..]);
    let fact_map = Map::new().bytes("id", &fact.id).maybe("author", author).number("atMs", fact.at_ms).bytes("payload", &payload(transaction)).bytes("seal", &[]);
    let fact_map = if fact.shown.is_empty() { fact_map } else { fact_map.put("shown", |out| write_shown_parts(&fact.shown, out)) };
    let message = Map::of("judge").bytes("config", &rules.config).put("place", |out| place.write(out)).put("fact", |out| fact_map.write(out));
    let message = message.list("topics", topics, |TopicRoot { name, root }, out| Map::new().text("name", name).maybe("root", root.as_ref().map(|id| &id[..])).write(out));
    message.bytes("evidence", shown.witness).maybe("editKeys", shown.edit_keys).maybe("committed", shown.committed.as_ref().map(|id| &id[..])).encode()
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

/// The words of a refusal or a stage, for whoever shows them.
pub fn stage(n: u8) -> &'static str {
    ["bytes", "syntax", "signatures", "reading", "asking", "deal", "commit"].get(n as usize).copied().unwrap_or("commit")
}
