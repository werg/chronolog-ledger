//! Layer-3 Chronolog batch program shell for contracts (Spec 04 §5 and §6.1).
//!
//! A contract is the program of an account. It is three functions, wrapped by `contract::program!(needs, begin, run)`:
//! ```text
//! contract::program!(needs, begin, run);
//! fn needs(first: Option<&[u8]>, input: Option<&[u8]>) -> Needs { … }
//! fn begin(first: &[u8], q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> { … }
//! fn run(input: &[u8], q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> { … }
//! ```
//! An account's id is the hash of its program, a salt and `first`, so whoever begins it chooses nothing in it and anybody may. `begin` sets it up from
//! `first`, once: Chronolog lets nothing begin where something stands. `run` is what is wanted of it. An entry can have both.
//! Contracts that have parts (such as `examples/fund`) use `contract::program_with_parts!`.
pub use book::ask::{
    Agrees, Begins, Gives, Keep, Mine, Pays, ShownAsk, ShownDefinition, ShownRead, ShownRow, ShownStatement,
    ShownTake, StateKey, Told, Word, MAX_KEY_BYTES, MAX_VALUE_BYTES,
};
pub use book::cbor::{decode, encode, ensure, head, whole, write_bytes, write_text, Cbor, Malformed, Read, Reader};
pub use book::ids::{account_id, asset_principal, can_freeze, plan_id, prefixed, sha256, statement_type, Amount, DomainId, First, Id};
pub use book::imports::{
    is_state_row, parse_balance_row, parse_branch_row, parse_tree_row, state_row_at, PathStep, ShownEntryRow,
    ShownFrom, ShownPart,
};
pub use book::maps::{Fields, Map};
pub use book::rows::{Goes, Laid, Terms, Want};
pub use book::types::MintedBy;
pub use book::{choice, names, record};
pub use door;
use std::collections::BTreeSet;
use std::rc::Rc;

pub mod account;
#[doc(hidden)]
pub mod words;

pub const CONTRACT_READ: &str = "ledger/contract/1";
pub const CONTRACT_ROWS: &str = "ledger/rows/1";

/// Why a contract refuses, as a code of its own (`no:<number>`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct No(pub u32);

/// The entry did not name something that the program has to see.
pub const NOT_NAMED: No = No(1);
/// What was asked can't be read, or makes no sense.
pub const MALFORMED: No = No(2);

/// Convenience builders on `Word`. Every give says whether it is owed: there is no default, since a payout that wasn't marked could be counted as the price
/// of something else.
pub trait WordExt {
    /// So much goes to whom it belongs, or is destroyed: it pays for nothing that is asked for them.
    fn pays_out(&mut self, row: u32, amount: u128, to: Goes);
    /// So much goes for something: it counts for what `to` is to get.
    fn spends(&mut self, row: u32, amount: u128, to: Goes);
    /// `to` gets at least so much of `of`, from others, in this deal.
    fn want(&mut self, to: Id, of: Id, amount: u128);
    /// At least so much of `of` is left here.
    fn keep(&mut self, of: Id, amount: u128);
}
fn gives(word: &mut Word, row: u32, amount: u128, to: Goes, owed: bool) {
    if amount > 0 {
        word.gives.push(Gives { to, row, laid: None, owed, amount: Amount::from_u128(amount) });
    }
}
impl WordExt for Word {
    fn pays_out(&mut self, row: u32, amount: u128, to: Goes) {
        let owed = !matches!(to, Goes::Supply { .. });
        gives(self, row, amount, to, owed);
    }
    fn spends(&mut self, row: u32, amount: u128, to: Goes) {
        gives(self, row, amount, to, false);
    }
    fn want(&mut self, to: Id, of: Id, amount: u128) {
        if amount > 0 {
            self.wants.push(Want { of, to, form: None, n: Amount::from_u128(amount) });
        }
    }
    fn keep(&mut self, of: Id, amount: u128) {
        if amount > 0 {
            self.keeps.push(Keep { of, amount: Amount::from_u128(amount) });
        }
    }
}

/// A word that says nothing but yes.
pub fn yes() -> Word {
    Word { gives: Vec::new(), keeps: Vec::new(), wants: Vec::new(), agrees: Agrees::No {}, relies: Vec::new() }
}

/// Fuel and signers declared by a plain contract in `bound`.
#[derive(Clone, Debug)]
pub struct Needs {
    pub fuel: u64,
    pub signers: Vec<Id>,
}
impl Needs {
    /// `fuel` for its own work, in units of 10,000 instructions, and one more for each byte that it is begun and asked with. The book adds what it takes to
    /// read the deal.
    pub fn of(fuel: u64, first: Option<&[u8]>, input: Option<&[u8]>) -> Self {
        Self { fuel: fuel + (first.map_or(0, <[u8]>::len) + input.map_or(0, <[u8]>::len)) as u64, signers: Vec::new() }
    }
    pub fn signed_by(mut self, mut signers: Vec<Id>) -> Self {
        signers.sort();
        signers.dedup();
        self.signers = signers;
        self
    }
}

/// A child part invocation declared by a contract that has parts (§2.7).
#[derive(Clone, Debug)]
pub struct ChildAsk {
    pub topic: String,
    pub program: Id,
    pub fuel: u64,
    pub input: Vec<u8>,
    pub begins: Option<(Vec<u8>, u64)>,
}
/// Fuel, signers, and child asks for a contract using `program_with_parts!`.
#[derive(Clone, Debug, Default)]
pub struct NeedsWithParts {
    pub fuel: u64,
    pub signers: Vec<Id>,
    pub asks: Vec<ChildAsk>,
}
/// Output of `admit` for a contract that has parts.
#[derive(Clone, Debug, Default)]
pub struct AdmitParts {
    pub all: Option<Vec<u8>>,
    pub each: Vec<(String, Vec<u8>)>,
    pub note: Option<Vec<u8>>,
}
/// One layer-4 child's answer delivered to `settle`.
#[derive(Clone, Debug)]
pub struct PartAnswer {
    pub topic: String,
    pub program: Id,
    pub answer: Vec<u8>,
    pub up: Option<Vec<u8>>,
}

/// Direct access to this contract's own topic state (Chronolog host words).
pub struct State {
    topic: u32,
}
impl State {
    pub fn own() -> Self {
        Self { topic: words::own_topic() }
    }
    pub fn get_bytes(&self, key: &[u8]) -> Option<Vec<u8>> {
        words::get_raw(self.topic, key)
    }
    pub fn get<T: Cbor>(&self, key: &[u8]) -> Result<Option<T>, No> {
        self.get_bytes(key).map(|b| decode(&b).map_err(|_| MALFORMED)).transpose()
    }
    pub fn has(&self, key: &[u8]) -> bool {
        words::has_raw(self.topic, key)
    }
    pub fn list(&self, prefix: &[u8]) -> Vec<Vec<u8>> {
        words::list_keys(self.topic, prefix)
    }
    pub fn set_bytes(&mut self, key: &[u8], value: &[u8]) -> Result<(), No> {
        if !(1..=MAX_KEY_BYTES).contains(&key.len()) || value.len() > MAX_VALUE_BYTES {
            return Err(MALFORMED);
        }
        words::set_raw(self.topic, key, value);
        Ok(())
    }
    pub fn set<T: Cbor>(&mut self, key: &[u8], value: &T) -> Result<(), No> {
        let bytes = encode(value);
        self.set_bytes(key, &bytes)
    }
    pub fn drop(&mut self, key: &[u8]) {
        words::drop_raw(self.topic, key);
    }
    /// Ask Chronolog's runner for the verdict of another module on a `judge` message (§2.8).
    pub fn verdict(&self, module: &Id, judge_message: &[u8]) -> Option<Vec<u8>> {
        words::ask_verdict(module, judge_message)
    }
}

/// What a contract is told: what the money book tells all that are asked, and the rows of other logs that Chronolog checked for this entry.
pub struct Question {
    pub deal: book::ask::Question,
    pub shown: Vec<ShownPart>,
}
impl std::ops::Deref for Question {
    type Target = book::ask::Question;
    fn deref(&self) -> &Self::Target {
        &self.deal
    }
}

impl Question {
    /// Whether somebody agrees to the entry: they sign it (as far as this contract is shown), or they are asked before it, and then the word rests on their
    /// agreement, which the book looks at once all have answered.
    pub fn speaks(&self, who: &Id, mine: &Mine, word: &mut Word) -> bool {
        mine.signers.contains(who) || self.asked_before(&mine.me, who) && {
            if let Err(at) = word.relies.binary_search(who) {
                word.relies.insert(at, *who);
            }
            true
        }
    }
    pub fn asked_before(&self, me: &Id, who: &Id) -> bool {
        self.asks.iter().take_while(|a| a.at != *me).any(|a| a.at == *who)
    }
}

/// Lookups on `Question` + `Mine`.
pub trait Look {
    /// The thing's own balance row in `Question.rows` (free of terms) for this asset.
    fn mine(&self, me: &Id, what: &Id) -> Result<u32, No>;
    /// What there isn't yet of an asset (its supply row).
    fn unmade(&self, what: &Id) -> Result<u32, No>;
    /// What the entry asked this thing (`asks` entry for `me`).
    fn input_of(&self, me: &Id) -> &[u8];
}
impl Look for Question {
    fn mine(&self, me: &Id, what: &Id) -> Result<u32, No> {
        self.rows
            .iter()
            .position(|r| r.owner == *me && r.laid.is_none() && r.resource_id == *what)
            .map(|i| i as u32)
            .ok_or(NOT_NAMED)
    }
    fn unmade(&self, what: &Id) -> Result<u32, No> {
        let issuer = asset_principal(what);
        self.rows
            .iter()
            .position(|r| r.owner == issuer && r.resource_id == *what)
            .map(|i| i as u32)
            .ok_or(NOT_NAMED)
    }
    fn input_of(&self, me: &Id) -> &[u8] {
        self.input(me)
    }
}

/// Reads another account's state, from `Mine`.
pub trait MineLook {
    fn read_bytes(&self, at: &Id, key: &[u8]) -> Result<Option<&[u8]>, No>;
    fn read<T: Cbor>(&self, at: &Id, key: &[u8]) -> Result<Option<T>, No>;
}
impl MineLook for Mine {
    fn read_bytes(&self, at: &Id, key: &[u8]) -> Result<Option<&[u8]>, No> {
        self.reads
            .iter()
            .find(|r| r.at == *at && *r.key == *key)
            .map(|r| r.value.as_deref())
            .ok_or(NOT_NAMED)
    }
    fn read<T: Cbor>(&self, at: &Id, key: &[u8]) -> Result<Option<T>, No> {
        self.read_bytes(at, key)?.map(|b| decode(b).map_err(|_| MALFORMED)).transpose()
    }
}

// ---- Chronolog batch program dispatch for plain contracts ----

fn about_msg(below: &[&str], functions: &[&str]) -> Vec<u8> {
    let texts = |t: &&str, out: &mut Vec<u8>| write_text(out, t);
    let mut m = Map::of("about")
        .list("interfaces", &[CONTRACT_READ, CONTRACT_ROWS], texts)
        .list("adopts", &[(); 0], |_, _| {})
        .list("functions", functions, texts);
    if !below.is_empty() {
        m = m.list("below", below, texts);
    }
    m.encode()
}

/// An account begins by being asked, with nothing put into its topic beforehand.
fn handle_start(genesis: &[u8]) -> Vec<u8> {
    if genesis.is_empty() {
        Map::of("done").encode()
    } else {
        Map::of("refused").text("code", "genesis:malformed").encode()
    }
}

fn handle_query(interface: &str, ask: &[u8]) -> Vec<u8> {
    if interface != CONTRACT_READ {
        return Map::of("fault").text("code", "interface").encode();
    }
    let Ok(keys) = decode::<Vec<Rc<[u8]>>>(ask) else {
        return Map::of("fault").text("code", "message").encode();
    };
    let topic = words::own_topic();
    let answers: Vec<Option<Rc<[u8]>>> = keys.iter().map(|k| words::get_raw(topic, k).map(Rc::from)).collect();
    Map::of("answer").bytes("bytes", &encode(&answers)).encode()
}

const CHANGES_PART: u32 = 256;
fn handle_changes(interface: &str, at: Option<&[u8]>) -> Vec<u8> {
    if interface != CONTRACT_ROWS {
        return Map::of("fault").text("code", "interface").encode();
    }
    let steps = words::differ_keys(CHANGES_PART, at.unwrap_or(&[]));
    let next = steps.last().filter(|_| steps.len() == CHANGES_PART as usize).cloned();
    let mut rows = Vec::with_capacity(steps.len());
    for step in &steps {
        let Some(key) = step.strip_prefix(&[2u8]) else {
            return Map::of("fault").text("code", "state").encode();
        };
        let val = words::get_raw(0, key);
        let row = match val {
            None => Map::new().text("table", "state").bytes("key", key).put("labels", |out| head(out, 5, 0)).encode(),
            Some(bytes) => {
                let mut named = BTreeSet::new();
                if whole(&bytes, |r| ids_in(r, &mut named)).is_err() {
                    named.clear();
                }
                let labels_map = if named.is_empty() {
                    Map::new()
                } else {
                    let ids: Vec<Id> = named.into_iter().collect();
                    Map::new().value("named", &ids)
                };
                Map::new()
                    .text("table", "state")
                    .bytes("key", key)
                    .bytes("value", &bytes)
                    .put("labels", |out| labels_map.write(out))
                    .encode()
            }
        };
        rows.push(row);
    }
    Map::of("rows")
        .list("rows", &rows, |r, out| out.extend(r))
        .maybe("next", next.as_deref())
        .encode()
}

fn ids_in(r: &mut Reader, out: &mut BTreeSet<Id>) -> Read<()> {
    match r.kind() {
        Some(2) => {
            out.extend(Id::try_from(r.bytes()?).ok());
            Ok(())
        }
        Some(4) => (0..r.array()?).try_for_each(|_| ids_in(r, out)),
        Some(5) => (0..r.map()?).try_for_each(|_| {
            r.text()?;
            ids_in(r, out)
        }),
        kind => {
            ensure(kind.is_some())?;
            r.any().map(|_| ())
        }
    }
}

fn read_question(f: &mut Fields) -> Read<(Question, Mine)> {
    let shown = f.map("fact", |fact| {
        let _: Id = fact.get("id")?;
        let _: Option<Id> = fact.some("author")?;
        let _: u64 = fact.get("atMs")?;
        let _ = fact.bytes("payload")?;
        let _ = fact.bytes("seal")?;
        book::imports::read_shown_parts(fact)
    })?;
    f.map("given", |g| {
        let all = g.bytes("all")?;
        let each = g.bytes("each")?;
        Ok((Question { deal: decode(all)?, shown }, decode(each)?))
    })
}

fn skip_place_config(f: &mut Fields) -> Read<()> {
    f.map("place", |p| {
        let _: Id = p.get("log")?;
        let _: DomainId = p.get("domain")?;
        let _: Id = p.get("creator")?;
        let _: Id = p.get("module")?;
        Ok(())
    })?;
    let _ = f.bytes("config")?;
    Ok(())
}

/// What two words of one account say, as one.
fn joined(mut said: Word, more: Word) -> Word {
    said.gives.extend(more.gives);
    said.keeps.extend(more.keeps);
    said.wants.extend(more.wants);
    said.agrees = match (said.agrees, more.agrees) {
        (Agrees::Deal {}, _) | (_, Agrees::Deal {}) => Agrees::Deal {},
        (Agrees::To { accounts: a }, Agrees::To { accounts: b }) => Agrees::To { accounts: a.into_iter().chain(b).collect::<BTreeSet<_>>().into_iter().collect() },
        (to @ Agrees::To { .. }, Agrees::No {}) | (_, to) => to,
    };
    // One of the two lists alone stands as it was written, for the book to judge
    if said.relies.is_empty() {
        said.relies = more.relies;
    } else if !more.relies.is_empty() {
        said.relies.extend(more.relies);
        said.relies.sort();
        said.relies.dedup();
    }
    said
}
/// What an entry says to this account: what it begins with, and what is wanted of it.
fn said_to<'a>(q: &'a Question, me: &Id) -> Option<&'a ShownAsk> {
    q.asks.iter().find(|a| a.at == *me)
}

fn encode_outcome(res: Result<Word, No>) -> Vec<u8> {
    match res {
        Ok(word) => Map::of("judged")
            .text("code", "accepted")
            .text("stage", "done")
            .bytes("answer", &[])
            .bytes("up", &encode(&word))
            .encode(),
        Err(No(n)) => Map::of("judged")
            .text("code", &format!("no:{n}"))
            .text("stage", "run")
            .bytes("answer", &[])
            .encode(),
    }
}

#[doc(hidden)]
pub fn dispatch(
    message: &[u8],
    needs_fn: fn(Option<&[u8]>, Option<&[u8]>) -> Needs,
    begin_fn: fn(&[u8], &Question, &Mine, &mut State) -> Result<Word, No>,
    run_fn: fn(&[u8], &Question, &Mine, &mut State) -> Result<Word, No>,
) -> Vec<u8> {
    let Ok(mut f) = Fields::open(message) else {
        return Map::of("fault").text("code", "message").encode();
    };
    let Ok(kind) = f.text("kind") else {
        return Map::of("fault").text("code", "message").encode();
    };
    if kind == "about" {
        return about_msg(&[], &["run"]);
    }
    if skip_place_config(&mut f).is_err() {
        return Map::of("fault").text("code", "message").encode();
    }
    match kind {
        "bound" => {
            let Ok(payload) = f.bytes("payload") else {
                return Map::of("fault").text("code", "message").encode();
            };
            let _ = f.bytes("seal");
            let told = decode::<Told>(payload).unwrap_or(Told { first: None, input: None });
            let mut needs = needs_fn(told.first.as_deref(), told.input.as_deref());
            needs.signers.sort();
            needs.signers.dedup();
            Map::of("bound")
                .number("fuel", needs.fuel)
                .list("uses", &[("", "write")], |(name, how), out| {
                    head(out, 4, 2);
                    write_text(out, name);
                    write_text(out, how);
                })
                .list("signers", &needs.signers, |id, out| write_bytes(out, id))
                .encode()
        }
        "start" => {
            let Ok(genesis) = f.bytes("genesis") else {
                return Map::of("fault").text("code", "message").encode();
            };
            handle_start(genesis)
        }
        "run" => {
            let Ok((q, mine)) = read_question(&mut f) else {
                return Map::of("fault").text("code", "message").encode();
            };
            let Some(ask) = said_to(&q, &mine.me) else {
                return Map::of("fault").text("code", "message").encode();
            };
            let mut state = State::own();
            let begun = ask.first.as_ref().map_or_else(|| Ok(yes()), |f| begin_fn(&f.input, &q, &mine, &mut state));
            encode_outcome(begun.and_then(|said| match &ask.input {
                None => Ok(said),
                Some(input) => Ok(joined(said, run_fn(input, &q, &mine, &mut state)?)),
            }))
        }
        "query" => {
            let Ok(interface) = f.text("interface") else {
                return Map::of("fault").text("code", "message").encode();
            };
            let Ok(ask) = f.bytes("ask") else {
                return Map::of("fault").text("code", "message").encode();
            };
            handle_query(interface, ask)
        }
        "changes" => {
            let Ok(interface) = f.text("interface") else {
                return Map::of("fault").text("code", "message").encode();
            };
            let _ = f.text("topic");
            let at = f.maybe_bytes("at").ok().flatten();
            handle_changes(interface, at)
        }
        _ => Map::of("fault").text("code", "message").encode(),
    }
}

#[doc(hidden)]
pub fn dispatch_with_parts(
    message: &[u8],
    below: &[&str],
    needs_fn: fn(Option<&[u8]>, Option<&[u8]>) -> NeedsWithParts,
    begin_fn: fn(&[u8], &Question, &Mine, &mut State) -> Result<Word, No>,
    admit_fn: fn(&[u8], &Question, &Mine, &State) -> Result<AdmitParts, No>,
    settle_fn: fn(&[u8], &Question, &Mine, &[u8], &[PartAnswer], &mut State) -> Result<Word, No>,
) -> Vec<u8> {
    let Ok(mut f) = Fields::open(message) else {
        return Map::of("fault").text("code", "message").encode();
    };
    let Ok(kind) = f.text("kind") else {
        return Map::of("fault").text("code", "message").encode();
    };
    if kind == "about" {
        return about_msg(below, &["admit", "settle"]);
    }
    if skip_place_config(&mut f).is_err() {
        return Map::of("fault").text("code", "message").encode();
    }
    match kind {
        "bound" => {
            let Ok(payload) = f.bytes("payload") else {
                return Map::of("fault").text("code", "message").encode();
            };
            let _ = f.bytes("seal");
            let told = decode::<Told>(payload).unwrap_or(Told { first: None, input: None });
            let mut needs = needs_fn(told.first.as_deref(), told.input.as_deref());
            needs.signers.sort();
            needs.signers.dedup();
            needs.asks.sort_by(|a, b| a.topic.as_bytes().cmp(b.topic.as_bytes()));
            let mut m = Map::of("bound")
                .number("fuel", needs.fuel)
                .list("uses", &[("", "write")], |(name, how), out| {
                    head(out, 4, 2);
                    write_text(out, name);
                    write_text(out, how);
                })
                .list("signers", &needs.signers, |id, out| write_bytes(out, id));
            if !needs.asks.is_empty() {
                m = m.list("asks", &needs.asks, |a, out| {
                    let mut am = Map::new()
                        .text("topic", &a.topic)
                        .bytes("program", &a.program)
                        .number("fuel", a.fuel)
                        .bytes("input", &a.input);
                    if let Some((cfg, notice)) = &a.begins {
                        am = am.put("begins", |out| {
                            Map::new().bytes("config", cfg).number("notice", *notice).write(out);
                        });
                    }
                    am.write(out);
                });
            }
            m.encode()
        }
        "start" => {
            let Ok(genesis) = f.bytes("genesis") else {
                return Map::of("fault").text("code", "message").encode();
            };
            handle_start(genesis)
        }
        "admit" => {
            let Ok((q, mine)) = read_question(&mut f) else {
                return Map::of("fault").text("code", "message").encode();
            };
            let Some(ask) = said_to(&q, &mine.me) else {
                return Map::of("fault").text("code", "message").encode();
            };
            let state = State::own();
            // What only begins asks nothing below
            match ask.input.as_deref().map_or_else(|| Ok(AdmitParts::default()), |input| admit_fn(input, &q, &mine, &state)) {
                Err(No(n)) => Map::of("judged")
                    .text("code", &format!("no:{n}"))
                    .text("stage", "admit")
                    .bytes("answer", &[])
                    .encode(),
                Ok(mut parts) => {
                    parts.each.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
                    let mut m = Map::of("admitted");
                    if let Some(all) = &parts.all {
                        m = m.bytes("all", all);
                    }
                    if !parts.each.is_empty() {
                        m = m.list("each", &parts.each, |(topic, given), out| {
                            Map::new().text("topic", topic).bytes("given", given).write(out);
                        });
                    }
                    if let Some(note) = &parts.note {
                        m = m.bytes("note", note);
                    }
                    m.encode()
                }
            }
        }
        "settle" => {
            let Ok((q, mine)) = read_question(&mut f) else {
                return Map::of("fault").text("code", "message").encode();
            };
            let note = f.maybe_bytes("note").ok().flatten().unwrap_or(&[]).to_vec();
            let below_res: Read<Vec<PartAnswer>> = f.maps("below", |b| {
                Ok(PartAnswer {
                    topic: b.text("topic")?.to_string(),
                    program: b.get("program")?,
                    answer: b.bytes("answer")?.to_vec(),
                    up: b.maybe_bytes("up")?.map(|u| u.to_vec()),
                })
            });
            let Ok(parts) = below_res else {
                return Map::of("fault").text("code", "message").encode();
            };
            let Some(ask) = said_to(&q, &mine.me) else {
                return Map::of("fault").text("code", "message").encode();
            };
            let mut state = State::own();
            let begun = ask.first.as_ref().map_or_else(|| Ok(yes()), |f| begin_fn(&f.input, &q, &mine, &mut state));
            encode_outcome(begun.and_then(|said| match &ask.input {
                None => Ok(said),
                Some(input) => Ok(joined(said, settle_fn(input, &q, &mine, &note, &parts, &mut state)?)),
            }))
        }
        "query" => {
            let Ok(interface) = f.text("interface") else {
                return Map::of("fault").text("code", "message").encode();
            };
            let Ok(ask) = f.bytes("ask") else {
                return Map::of("fault").text("code", "message").encode();
            };
            handle_query(interface, ask)
        }
        "changes" => {
            let Ok(interface) = f.text("interface") else {
                return Map::of("fault").text("code", "message").encode();
            };
            let _ = f.text("topic");
            let at = f.maybe_bytes("at").ok().flatten();
            handle_changes(interface, at)
        }
        _ => Map::of("fault").text("code", "message").encode(),
    }
}

/// Makes `(needs, begin, run)` a Chronolog batch program module.
#[macro_export]
macro_rules! program {
    ($needs:path, $begin:path, $run:path) => {
        $crate::door::door!(|message: &[u8]| $crate::dispatch(message, $needs, $begin, $run));
    };
}

/// Makes `(below, needs, begin, admit, settle)` a Chronolog batch program module that has parts (§2.7).
#[macro_export]
macro_rules! program_with_parts {
    ($below:expr, $needs:path, $begin:path, $admit:path, $settle:path) => {
        $crate::door::door!(|message: &[u8]| $crate::dispatch_with_parts(message, $below, $needs, $begin, $admit, $settle));
    };
}
