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
    Agrees, Begins, Keep, Mine, Pays, ShownAsk, ShownDefinition, ShownRead, ShownStatement, StateKey, Told, Word, MAX_KEY_BYTES,
    MAX_VALUE_BYTES,
};
pub use book::cbor::{decode, encode, ensure, head, whole, write_bytes, write_text, Cbor, Malformed, Read, Reader};
pub use book::ids::{account_id, asset_principal, can_freeze, plan_id, prefixed, sha256, statement_type, Amount, DomainId, First, Id};
pub use book::imports::{
    is_state_row, parse_balance_row, parse_branch_row, parse_tree_row, state_row_at, PathStep, ShownEntryRow,
    ShownFrom, ShownPart, ShownZk,
};
pub use book::maps::{Fields, Map};
pub use book::gives::{Give, Source, To, Want};
pub use book::types::MintedBy;
pub use book::{choice, names, record};
pub use door;
use std::collections::BTreeSet;
use std::rc::Rc;

pub mod account;
pub mod terms;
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
    fn pays_out(&mut self, from: u32, amount: u128, to: To);
    /// So much goes for something: it counts for what `to` is to get.
    fn spends(&mut self, from: u32, amount: u128, to: To);
    /// `to` gets at least so much of `of`, from others, in this deal.
    fn want(&mut self, to: Id, of: Id, amount: u128);
    /// At least so much of `of` is left here.
    fn keep(&mut self, of: Id, amount: u128);
}
fn gives(word: &mut Word, from: u32, amount: u128, to: To, owed: bool) {
    if amount > 0 {
        word.gives.push(Give { to, from, owed, amount: Amount::from_u128(amount) });
    }
}
impl WordExt for Word {
    fn pays_out(&mut self, from: u32, amount: u128, to: To) {
        let owed = !matches!(to, To::Supply { .. });
        gives(self, from, amount, to, owed);
    }
    fn spends(&mut self, from: u32, amount: u128, to: To) {
        gives(self, from, amount, to, false);
    }
    fn want(&mut self, to: Id, of: Id, amount: u128) {
        if amount > 0 {
            self.wants.push(Want { of, to, amount: Amount::from_u128(amount) });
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

/// One runtime-tested `'answer'` law attached to a child topic on `begins` (C5 part 3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestedLaw {
    /// Optional Chronolog authority law id; when already shown for the child's program, the test is skipped at zero fuel.
    pub law: Option<Id>,
    /// Wasm checker module hash (32 bytes) called with CBOR `{ input, answer, given? }`.
    pub module: Id,
}

/// What a parent program says when beginning a child topic below it (`bound.asks[].begins`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ChildBegins {
    pub config: Vec<u8>,
    pub notice: u64,
    /// Authority law ids (`lawId`) that the child's program must keep on `enter` and `change` (C5 part 2).
    pub laws: Vec<Id>,
    /// Runtime-tested `'answer'` laws checked on each child answer unless already shown (C5 part 3).
    pub tested: Vec<TestedLaw>,
}
impl ChildBegins {
    pub fn new(config: Vec<u8>, notice: u64) -> Self {
        Self { config, notice, laws: Vec::new(), tested: Vec::new() }
    }
    pub fn with_laws(mut self, laws: Vec<Id>) -> Self {
        self.laws = laws;
        self
    }
    pub fn with_tested(mut self, tested: Vec<TestedLaw>) -> Self {
        self.tested = tested;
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
    pub begins: Option<ChildBegins>,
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

/// Verified result of an on-chain `state.zk_verify` call (`wasm-native/v1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedZkRun {
    pub run: Id,
    pub place: Id,
    pub program: Id,
    pub exit_code: u64,
    pub fuel_used: u64,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

fn decode_verified_zk(bytes: &[u8]) -> Option<VerifiedZkRun> {
    let mut f = Fields::open(bytes).ok()?;
    let run: Id = f.get("run").ok()?;
    let place: Id = f.get("place").ok()?;
    let stdout = f.bytes("stdout").ok()?.to_vec();
    let stderr = f.bytes("stderr").ok()?.to_vec();
    let program: Id = f.get("program").ok()?;
    let exit_code: u64 = f.get("exitCode").ok()?;
    let fuel_used: u64 = f.get("fuelUsed").ok()?;
    f.end().ok()?;
    Some(VerifiedZkRun { run, place, program, exit_code, fuel_used, stdout, stderr })
}

/// Direct access to this contract's own topic state (Chronolog host words).
pub struct State {
    topic: u32,
    over: bool,
}
impl State {
    pub fn own() -> Self {
        Self { topic: words::own_topic(), over: false }
    }
    /// Ask Chronolog's runner to reclaim this child topic's row once the state is empty (`judged.over = true`, C11).
    pub fn end_topic(&mut self) {
        self.over = true;
    }
    pub fn is_over(&self) -> bool {
        self.over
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
    /// Ask Chronolog's runner whether `program` is currently shown to keep `law` in this log's authority state (C5 part 2).
    pub fn law_shown(&self, program: &Id, law: &Id) -> bool {
        words::law_shown(program, law)
    }
    /// Synchronously verify a declared `wasm-native/v1` process proof bundle (`cert_hash`) bound to `place`
    /// and optionally pinned to `program` (`state.zk_verify`).
    pub fn zk_verify(&self, cert_hash: &Id, place: &Id, program: Option<&Id>, allow_nonzero: bool) -> Option<VerifiedZkRun> {
        let prog = program.copied().unwrap_or([0u8; 32]);
        let flags = u32::from(allow_nonzero);
        let raw = words::zk_verify_raw(cert_hash, place, &prog, flags)?;
        decode_verified_zk(&raw)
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
    /// Whether `who` can speak for this entry (signed directly or asked earlier), without mutating `word.relies`.
    pub fn can_speak(&self, who: &Id, mine: &Mine) -> bool {
        mine.signers.contains(who) || self.asked_before(&mine.me, who)
    }
    /// Whether somebody agrees to the entry: they sign it (as far as this contract is shown), or they are asked before it, and then the word rests on their
    /// agreement, which the book looks at once all have answered.
    ///
    /// Note: calling this on an earlier-asked contract unconditionally records a reliance in `word.relies`; never call it speculatively in a disjunction before
    /// checking direct signers, signed statements, or expiration.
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
    /// The place in `Question.from` of the account's own balance of this asset.
    fn mine(&self, me: &Id, what: &Id) -> Result<u32, No>;
    /// That of what there isn't yet of an asset, or of one unit of a collection.
    fn unmade(&self, what: &Id) -> Result<u32, No>;
    /// What the entry asked this thing (`asks` entry for `me`).
    fn input_of(&self, me: &Id) -> &[u8];
}
impl Look for Question {
    fn mine(&self, me: &Id, what: &Id) -> Result<u32, No> {
        let is_it = |s: &Source| matches!(s, Source::Account { owner, resource_id } if owner == me && resource_id == what);
        self.from.iter().position(is_it).map(|i| i as u32).ok_or(NOT_NAMED)
    }
    fn unmade(&self, what: &Id) -> Result<u32, No> {
        let is_it = |s: &Source| s.supply().is_some_and(|of| of.what() == *what);
        self.from.iter().position(is_it).map(|i| i as u32).ok_or(NOT_NAMED)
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
                if whole(&bytes, |r| ids_in(r, &mut named, 0)).is_err() {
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

const MAX_IDS_DEPTH: usize = 32;
fn ids_in(r: &mut Reader, out: &mut BTreeSet<Id>, depth: usize) -> Read<()> {
    ensure(depth <= MAX_IDS_DEPTH)?;
    match r.kind() {
        Some(2) => {
            out.extend(Id::try_from(r.bytes()?).ok());
            Ok(())
        }
        Some(4) => (0..r.array()?).try_for_each(|_| ids_in(r, out, depth + 1)),
        Some(5) => (0..r.map()?).try_for_each(|_| {
            r.text()?;
            ids_in(r, out, depth + 1)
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

fn encode_outcome(res: Result<Word, No>, over: bool) -> Vec<u8> {
    match res {
        Ok(word) => {
            let m = Map::of("judged")
                .text("code", "accepted")
                .text("stage", "done")
                .bytes("answer", &[])
                .bytes("up", &encode(&word));
            let m = if over { m.value("over", &true) } else { m };
            m.encode()
        }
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
        if f.end().is_err() {
            return Map::of("fault").text("code", "message").encode();
        }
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
            if f.bytes("seal").is_err() || f.end().is_err() {
                return Map::of("fault").text("code", "message").encode();
            }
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
            if f.end().is_err() {
                return Map::of("fault").text("code", "message").encode();
            }
            handle_start(genesis)
        }
        "run" => {
            let Ok((q, mine)) = read_question(&mut f) else {
                return Map::of("fault").text("code", "message").encode();
            };
            if f.end().is_err() {
                return Map::of("fault").text("code", "message").encode();
            }
            let Some(ask) = said_to(&q, &mine.me) else {
                return Map::of("fault").text("code", "message").encode();
            };
            let mut state = State::own();
            let begun = ask.first.as_ref().map_or_else(|| Ok(yes()), |f| begin_fn(&f.input, &q, &mine, &mut state));
            let res = begun.and_then(|said| match &ask.input {
                None => Ok(said),
                Some(input) => Ok(joined(said, run_fn(input, &q, &mine, &mut state)?)),
            });
            encode_outcome(res, state.is_over())
        }
        "query" => {
            let Ok(interface) = f.text("interface") else {
                return Map::of("fault").text("code", "message").encode();
            };
            let Ok(ask) = f.bytes("ask") else {
                return Map::of("fault").text("code", "message").encode();
            };
            if f.end().is_err() {
                return Map::of("fault").text("code", "message").encode();
            }
            handle_query(interface, ask)
        }
        "changes" => {
            let Ok(interface) = f.text("interface") else {
                return Map::of("fault").text("code", "message").encode();
            };
            if f.text("topic").is_err() {
                return Map::of("fault").text("code", "message").encode();
            }
            let Ok(at) = f.maybe_bytes("at") else {
                return Map::of("fault").text("code", "message").encode();
            };
            if f.end().is_err() {
                return Map::of("fault").text("code", "message").encode();
            }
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
        if f.end().is_err() {
            return Map::of("fault").text("code", "message").encode();
        }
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
            if f.bytes("seal").is_err() || f.end().is_err() {
                return Map::of("fault").text("code", "message").encode();
            }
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
                    if let Some(begins) = &a.begins {
                        am = am.put("begins", |out| {
                            let mut bm = Map::new().bytes("config", &begins.config).number("notice", begins.notice);
                            if !begins.laws.is_empty() {
                                let mut laws = begins.laws.clone();
                                laws.sort();
                                laws.dedup();
                                bm = bm.list("laws", &laws, |id, out| write_bytes(out, id));
                            }
                            if !begins.tested.is_empty() {
                                let mut tested = begins.tested.clone();
                                tested.sort_by(|x, y| x.module.cmp(&y.module));
                                tested.dedup_by(|x, y| x.module == y.module);
                                bm = bm.list("tested", &tested, |t, out| {
                                    let mut tm = Map::new().bytes("module", &t.module);
                                    if let Some(law) = &t.law {
                                        tm = tm.bytes("law", law);
                                    }
                                    tm.write(out);
                                });
                            }
                            bm.write(out);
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
            if f.end().is_err() {
                return Map::of("fault").text("code", "message").encode();
            }
            handle_start(genesis)
        }
        "admit" => {
            let Ok((q, mine)) = read_question(&mut f) else {
                return Map::of("fault").text("code", "message").encode();
            };
            if f.end().is_err() {
                return Map::of("fault").text("code", "message").encode();
            }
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
            let Ok(note) = f.maybe_bytes("note") else {
                return Map::of("fault").text("code", "message").encode();
            };
            let note = note.unwrap_or(&[]).to_vec();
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
            if f.end().is_err() {
                return Map::of("fault").text("code", "message").encode();
            }
            let Some(ask) = said_to(&q, &mine.me) else {
                return Map::of("fault").text("code", "message").encode();
            };
            let mut state = State::own();
            let begun = ask.first.as_ref().map_or_else(|| Ok(yes()), |f| begin_fn(&f.input, &q, &mine, &mut state));
            let res = begun.and_then(|said| match &ask.input {
                None => Ok(said),
                Some(input) => Ok(joined(said, settle_fn(input, &q, &mine, &note, &parts, &mut state)?)),
            });
            encode_outcome(res, state.is_over())
        }
        "query" => {
            let Ok(interface) = f.text("interface") else {
                return Map::of("fault").text("code", "message").encode();
            };
            let Ok(ask) = f.bytes("ask") else {
                return Map::of("fault").text("code", "message").encode();
            };
            if f.end().is_err() {
                return Map::of("fault").text("code", "message").encode();
            }
            handle_query(interface, ask)
        }
        "changes" => {
            let Ok(interface) = f.text("interface") else {
                return Map::of("fault").text("code", "message").encode();
            };
            if f.text("topic").is_err() {
                return Map::of("fault").text("code", "message").encode();
            }
            let Ok(at) = f.maybe_bytes("at") else {
                return Map::of("fault").text("code", "message").encode();
            };
            if f.end().is_err() {
                return Map::of("fault").text("code", "message").encode();
            }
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
