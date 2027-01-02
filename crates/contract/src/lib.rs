//! Layer-3 Chronolog batch program shell for contracts (Spec 04 §5 and §6.1).
//!
//! A contract is the program of an account. It is three functions, wrapped by `contract::program!`:
//! ```text
//! contract::program! { needs, begin, run, first: Opening, input: Wish, rows: ROWS }
//! fn needs(first: Option<&[u8]>, input: Option<&[u8]>) -> Needs { … }
//! fn begin(first: Opening, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> { … }
//! fn run(input: Wish, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> { … }
//! ```
//! The macro is told the types that `first` and `input` are read as, and the module carries their description (Spec 04 §5.1), by which a window shows somebody what
//! their signature tells it. `rows!` makes the keys of its state together with theirs.
//!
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
pub use book::cbor::Raw;
pub use book::{choice, described, names, record};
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

// ---- Chronolog batch program dispatch ----

fn fault(code: &str) -> Vec<u8> {
    Map::of("fault").text("code", code).encode()
}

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
        return fault("interface");
    }
    let Ok(keys) = decode::<Vec<Rc<[u8]>>>(ask) else {
        return fault("message");
    };
    let topic = words::own_topic();
    let answers: Vec<Option<Rc<[u8]>>> = keys.iter().map(|k| words::get_raw(topic, k).map(Rc::from)).collect();
    Map::of("answer").bytes("bytes", &encode(&answers)).encode()
}

const CHANGES_PART: u32 = 256;
fn handle_changes(interface: &str, at: Option<&[u8]>) -> Vec<u8> {
    if interface != CONTRACT_ROWS {
        return fault("interface");
    }
    let steps = words::differ_keys(CHANGES_PART, at.unwrap_or(&[]));
    let next = steps.last().filter(|_| steps.len() == CHANGES_PART as usize).cloned();
    let mut rows = Vec::with_capacity(steps.len());
    for step in &steps {
        let Some(key) = step.strip_prefix(&[2u8]) else {
            return fault("state");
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

/// What an ask of it needs, as far as every contract says so.
fn bound_msg(fuel: u64, mut signers: Vec<Id>) -> Map {
    signers.sort();
    signers.dedup();
    Map::of("bound")
        .number("fuel", fuel)
        .list("uses", &[("", "write")], |(name, how), out| {
            head(out, 4, 2);
            write_text(out, name);
            write_text(out, how);
        })
        .list("signers", &signers, |id, out| write_bytes(out, id))
}
fn ask_below(a: &ChildAsk, out: &mut Vec<u8>) {
    let mut ask = Map::new().text("topic", &a.topic).bytes("program", &a.program).number("fuel", a.fuel).bytes("input", &a.input);
    if let Some(begins) = &a.begins {
        let (mut laws, mut tested) = (begins.laws.clone(), begins.tested.clone());
        laws.sort();
        laws.dedup();
        tested.sort_by(|x, y| x.module.cmp(&y.module));
        tested.dedup_by(|x, y| x.module == y.module);
        ask = ask.put("begins", |out| {
            Map::new()
                .bytes("config", &begins.config)
                .number("notice", begins.notice)
                .some("laws", &laws, |id, out| write_bytes(out, id))
                .some("tested", &tested, |t, out| Map::new().bytes("module", &t.module).maybe("law", t.law.as_ref().map(|law| &law[..])).write(out))
                .write(out);
        });
    }
    ask.write(out);
}

/// What it was told, in the type that its description names.
fn told<T: Cbor>(bytes: &[u8]) -> Result<T, No> {
    decode(bytes).map_err(|_| MALFORMED)
}
/// What the account says to an entry: as it begins, where it does, and then to what is wanted of it.
fn judged<F: Cbor, I: Cbor>(
    (q, mine): (&Question, &Mine),
    begin: impl FnOnce(F, &Question, &Mine, &mut State) -> Result<Word, No>,
    run: impl FnOnce(I, &mut State) -> Result<Word, No>,
) -> Read<Vec<u8>> {
    let ask = said_to(q, &mine.me).ok_or(Malformed)?;
    let mut state = State::own();
    let begun = ask.first.as_ref().map_or_else(|| Ok(yes()), |f| begin(told(&f.input)?, q, mine, &mut state));
    let res = begun.and_then(|said| match &ask.input {
        None => Ok(said),
        Some(input) => Ok(joined(said, run(told(input)?, &mut state)?)),
    });
    Ok(encode_outcome(res, state.is_over()))
}

/// What every contract answers alike. `bound`: what an ask needs. `run`: whatever is left, which are the `functions`.
fn answer(
    message: &[u8],
    below: &[&str],
    functions: &[&str],
    bound: impl FnOnce(Told) -> Vec<u8>,
    run: impl FnOnce(&str, Fields<'_>) -> Read<Vec<u8>>,
) -> Read<Vec<u8>> {
    let mut f = Fields::open(message)?;
    let kind = f.text("kind")?;
    if kind == "about" {
        f.end()?;
        return Ok(about_msg(below, functions));
    }
    skip_place_config(&mut f)?;
    Ok(match kind {
        "bound" => {
            let payload = f.bytes("payload")?;
            f.bytes("seal")?;
            f.end()?;
            bound(decode(payload).unwrap_or(Told { first: None, input: None }))
        }
        "start" => {
            let genesis = f.bytes("genesis")?;
            f.end()?;
            handle_start(genesis)
        }
        "query" => {
            let (interface, ask) = (f.text("interface")?, f.bytes("ask")?);
            f.end()?;
            handle_query(interface, ask)
        }
        "changes" => {
            let (interface, _topic, at) = (f.text("interface")?, f.text("topic")?, f.maybe_bytes("at")?);
            f.end()?;
            handle_changes(interface, at)
        }
        _ => run(kind, f)?,
    })
}

// What a contract hands over is a function of its own type each, and no pointer: a call through one is another thing in WebAssembly
#[doc(hidden)]
pub fn dispatch<F: Cbor, I: Cbor>(
    message: &[u8],
    needs_fn: impl FnOnce(Option<&[u8]>, Option<&[u8]>) -> Needs,
    begin_fn: impl FnOnce(F, &Question, &Mine, &mut State) -> Result<Word, No>,
    run_fn: impl FnOnce(I, &Question, &Mine, &mut State) -> Result<Word, No>,
) -> Vec<u8> {
    let bound = |told: Told| {
        let needs = needs_fn(told.first.as_deref(), told.input.as_deref());
        bound_msg(needs.fuel, needs.signers).encode()
    };
    answer(message, &[], &["run"], bound, |kind, mut f| {
        ensure(kind == "run")?;
        let (q, mine) = read_question(&mut f)?;
        f.end()?;
        judged((&q, &mine), begin_fn, |input, state| run_fn(input, &q, &mine, state))
    })
    .unwrap_or_else(|_| fault("message"))
}

#[doc(hidden)]
pub fn dispatch_with_parts<F: Cbor, I: Cbor>(
    message: &[u8],
    below: &[&str],
    needs_fn: impl FnOnce(Option<&[u8]>, Option<&[u8]>) -> NeedsWithParts,
    begin_fn: impl FnOnce(F, &Question, &Mine, &mut State) -> Result<Word, No>,
    admit_fn: impl FnOnce(I, &Question, &Mine, &State) -> Result<AdmitParts, No>,
    settle_fn: impl FnOnce(I, &Question, &Mine, &[u8], &[PartAnswer], &mut State) -> Result<Word, No>,
) -> Vec<u8> {
    let bound = |told: Told| {
        let mut needs = needs_fn(told.first.as_deref(), told.input.as_deref());
        needs.asks.sort_by(|a, b| a.topic.as_bytes().cmp(b.topic.as_bytes()));
        bound_msg(needs.fuel, needs.signers).some("asks", &needs.asks, ask_below).encode()
    };
    answer(message, below, &["admit", "settle"], bound, |kind, mut f| {
        let (q, mine) = read_question(&mut f)?;
        if kind == "admit" {
            f.end()?;
            let ask = said_to(&q, &mine.me).ok_or(Malformed)?;
            let state = State::own();
            // What only begins asks nothing below
            return Ok(match ask.input.as_deref().map_or_else(|| Ok(AdmitParts::default()), |input| admit_fn(told(input)?, &q, &mine, &state)) {
                Err(No(n)) => Map::of("judged").text("code", &format!("no:{n}")).text("stage", "admit").bytes("answer", &[]).encode(),
                Ok(mut parts) => {
                    parts.each.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
                    Map::of("admitted")
                        .maybe("all", parts.all.as_deref())
                        .some("each", &parts.each, |(topic, given), out| Map::new().text("topic", topic).bytes("given", given).write(out))
                        .maybe("note", parts.note.as_deref())
                        .encode()
                }
            });
        }
        ensure(kind == "settle")?;
        let note = f.maybe_bytes("note")?.unwrap_or(&[]).to_vec();
        let parts = f.maps("below", |b| {
            Ok(PartAnswer {
                topic: b.text("topic")?.to_string(),
                program: b.get("program")?,
                answer: b.bytes("answer")?.to_vec(),
                up: b.maybe_bytes("up")?.map(<[u8]>::to_vec),
            })
        })?;
        f.end()?;
        judged((&q, &mine), begin_fn, |input, state| settle_fn(input, &q, &mine, &note, &parts, state))
    })
    .unwrap_or_else(|_| fault("message"))
}

/// Makes `(needs, begin, run)` a Chronolog batch program module, with the description of what it is told: `first` and `input`, and where it has them `rows` (`rows!`),
/// `brings` and the `statements` that it goes by, each by the name of its type, and `also` types that hold themselves (`Box`).
#[macro_export]
macro_rules! program {
    { $needs:path, $begin:path, $run:path, first: $first:ty, input: $input:ty $(, rows: $rows:expr)? $(, brings: [$($brings:ty),+])? $(, statements: { $($name:expr => $of:ty),+ $(,)? })? $(, also: [$($also:ty),+])? $(,)? } => {
        $crate::describe!($first, $input, [$($rows)?], [$($($brings),+)?], [$($($name => $of),+)?], [$($($also),+)?]);
        $crate::door::door!(|message: &[u8]| $crate::dispatch::<$first, $input>(message, $needs, $begin, $run));
    };
}

/// Makes `(below, needs, begin, admit, settle)` a Chronolog batch program module that has parts (§2.7), described like the others.
#[macro_export]
macro_rules! program_with_parts {
    { $below:expr, $needs:path, $begin:path, $admit:path, $settle:path, first: $first:ty, input: $input:ty $(, rows: $rows:expr)? $(, brings: [$($brings:ty),+])? $(, statements: { $($name:expr => $of:ty),+ $(,)? })? $(, also: [$($also:ty),+])? $(,)? } => {
        $crate::describe!($first, $input, [$($rows)?], [$($($brings),+)?], [$($($name => $of),+)?], [$($($also),+)?]);
        $crate::door::door!(|message: &[u8]| $crate::dispatch_with_parts::<$first, $input>(message, $below, $needs, $begin, $admit, $settle));
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! describe {
    (@rows) => { &[] };
    (@rows $rows:expr) => { $rows };
    ($first:ty, $input:ty, [$($rows:expr)?], [$($brings:ty),*], [$($name:expr => $of:ty),*], [$($also:ty),*]) => {
        const __SAID: $crate::described::Words = $crate::described::Words {
            first: <$first as $crate::Cbor>::SHAPE,
            input: <$input as $crate::Cbor>::SHAPE,
            brings: &[$(<$brings as $crate::Cbor>::SHAPE),*],
            statements: &[$($crate::described::Statement { name: $name, shape: <$of as $crate::Cbor>::SHAPE }),*],
            rows: $crate::describe!(@rows $($rows)?),
            also: &[$(<$also as $crate::Cbor>::SHAPE),*],
        };
        #[allow(long_running_const_eval)]
        const __SIZE: usize = $crate::described::size(&__SAID);
        #[allow(long_running_const_eval)]
        #[cfg_attr(target_arch = "wasm32", link_section = "words")]
        #[cfg_attr(not(target_arch = "wasm32"), used)]
        static __WORDS: [u8; __SIZE] = $crate::described::write(&__SAID);
    };
}

/// The rows of a contract's state: for each the name for its key in the source, what stands in front of it, its type, and a label for people. One that there are many of has a
/// function for its key, of an `id`, of a number (`u64`, `u32`, `u16`) or of `rest`, which is any bytes. `_`: the source has another name for that key. A prefix may stand here
/// more than once, with each type that there is under it:
/// ```text
/// contract::rows! { pub ROWS;
///     TERMS = "terms": Terms,
///     deal_key(id) = "deal/": Deal as "A task that somebody has run",
/// }
/// ```
#[macro_export]
macro_rules! rows {
    ($vis:vis $all:ident; $($name:tt $(($by:ident))? = $prefix:literal: $ty:ty $(as $label:literal)?),* $(,)?) => {
        $vis const $all: &[$crate::described::Row] = &[$($crate::described::Row {
            prefix: $prefix, by: concat!($(stringify!($by))?), shape: <$ty as $crate::Cbor>::SHAPE, label: concat!($($label)?),
        }),*];
        $($crate::row_key!($vis $name $(($by))? $prefix);)*
    };
}
#[doc(hidden)]
#[macro_export]
macro_rules! row_key {
    ($vis:vis _ $(($by:ident))? $prefix:literal) => {};
    ($vis:vis $name:ident $prefix:literal) => { #[allow(dead_code)] $vis const $name: &[u8] = $prefix.as_bytes(); };
    ($vis:vis $name:ident (id) $prefix:literal) => { #[allow(dead_code)] $vis fn $name(id: &$crate::Id) -> Vec<u8> { [$prefix.as_bytes(), &id[..]].concat() } };
    ($vis:vis $name:ident (rest) $prefix:literal) => { #[allow(dead_code)] $vis fn $name(rest: &[u8]) -> Vec<u8> { [$prefix.as_bytes(), rest].concat() } };
    ($vis:vis $name:ident ($number:ident) $prefix:literal) => { #[allow(dead_code)] $vis fn $name(n: $number) -> Vec<u8> { [$prefix.as_bytes(), &n.to_be_bytes()[..]].concat() } };
}
