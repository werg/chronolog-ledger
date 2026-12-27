//! The ledger behind its messages, as a host runs it: whatever is loaded, forgotten, given wrongly or cut into batches, the outcomes and the states are the same,
//! and they are those of the rules on plain rows.
use ledger_oracle::things::module;
use ledger_oracle::sign;
use ledger_oracle::host::{self, fault, kind, Fact, Host, Place, Random, Shelf, State, Wants};
use ledger::ask::{Answer, Ask, Puts, StateKey};
use ledger::cbor::{decode, encode, head, write_bytes, write_text, Cbor};
use ledger::findings::Transaction;
use ledger::genesis;
use ledger::ids::{content_ref, hex, row_id, sha256, signed_payload, thing_id, Amount, DomainId, Id};
use ledger::messages::{read_verdict, verdict, Fields, Map};
use ledger::program::Payload;
use ledger::rows::{Goes, Laid, Lying, Source, Take, Terms, Until};
use ledger::state::{Balance, Fault, Stop, Topic, Verdict};
use ledger::types::*;
use std::collections::{BTreeMap, BTreeSet};

const PEOPLE: usize = 24;
fn who(n: usize) -> Id {
    sha256(&[200, n as u8])
}
fn config() -> Map {
    Map::new()
        .put("fees", |out| out.push(0xf6))
        .text("format", "chronolog-ledger/config/1")
        .number("maxFuel", 4_000_000)
        .text("programs", "open")
        .put("admission", |out| out.push(0xf6))
        .put("checkable", |out| out.push(0xf6))
}
fn place(private: usize) -> Place {
    let key = |n: usize| (n as u32, sha256(&[n as u8, 1]));
    Place { log: [9; 32], domain: "money".into(), creator: who(0), module: [5; 32], config: config().encode(), keys: (1..=private).map(key).collect() }
}
fn asset(place: &Place) -> Id {
    let domain = DomainId::new(&place.domain).unwrap();
    let definition = Definition {
        kind: ResourceKind::Fungible, salt: [1; 32], minted_by: MintedBy::Nobody, max_supply: None, origin_log_id: place.log, metadata_digest: [0; 32],
        origin_domain_id: domain, display_decimals: 2, issuer: who(0), freezer: None,
    };
    definition.id()
}
fn genesis() -> Vec<u8> {
    let resource = Map::new().text("kind", "fungible").bytes("salt", &[1; 32]).bytes("issuer", &who(0));
    let resource = resource.put("freezer", |out| out.push(0xf6)).text("mintedBy", "nobody").put("maxSupply", |out| out.push(0xf6)).bytes("metadataDigest", &[0; 32]).number("displayDecimals", 2);
    // What stands for the first resource
    let name = |out: &mut Vec<u8>| {
        out.extend([0xda, 0x4c, 0x45, 0x44, 0x47, 0x82]);
        write_text(out, "resource");
        out.push(0);
    };
    let accounts: Vec<usize> = (0..PEOPLE - 4).collect();
    Map::new().list("things", &[0u8; 0], |_, _| {}).list("programs", &[module("obedient")], |p, out| p.write(out)).list("resources", &[resource.encode()], |r, out| out.extend(r))
        .list("accounts", &accounts, |n, out| Map::new().bytes("owner", &who(*n)).put("unit", |out| out.push(0xf6)).value("amount", &Amount::of(1_000_000)).put("resourceId", name).write(out))
        .encode()
}

/// The balance of an account, from a device's tables.
fn balance(tables: &BTreeMap<String, host::Table>, owner: usize, asset: &Id) -> u128 {
    tables["balances"].get(&[who(owner), *asset].concat()).map_or(0, |(value, _)| {
        let mut f = Fields::open(value).unwrap();
        f.raw("key").unwrap();
        u128::from_le_bytes(f.bytes("row").unwrap().try_into().unwrap())
    })
}

/// So much of a balance or a row, to somebody, as it is attached there.
#[derive(Clone)]
struct Pay(Source, usize, u64, Option<Laid>);
/// From somebody's balance to somebody.
fn pay(asset: Id, from: usize, to: usize, amount: u64) -> Option<Pay> {
    Some(Pay(Source::Balance { owner: who(from), resource_id: asset }, to, amount, None))
}
/// For anybody who likes, up to a day.
fn gift(asset: Id, day: u64) -> Laid {
    Laid { form: None, lanes: None, terms: Terms { by: None, of: asset, per: None, from: 0, only: None, bound: false, least: Amount::ZERO, until: Until::Day { day } }, standing: None }
}
struct Plan {
    pay: Option<Pay>,
    ask: Option<Ask>,
    signer: usize,
    /// What it carries out, and until when that can be tried.
    once: Id,
    until: Option<u64>,
}
/// An id that can happen only once at all, or one that can be tried until the end of a minute.
fn forever(id: Id) -> Id {
    [&[0xff; 4][..], &id[4..]].concat().try_into().unwrap()
}
fn until(minute: u32, id: Id) -> Id {
    [&minute.to_be_bytes()[..], &id[4..]].concat().try_into().unwrap()
}
impl Plan {
    fn by(signer: usize, once: Id) -> Self {
        Self { pay: None, ask: None, signer, once, until: None }
    }
}
/// The program that answers what it is told to is asked to put these into the state of a thing. None: a new one.
fn put(thing: Option<Id>, rows: &[(u8, Option<usize>)]) -> Ask {
    let state = rows.iter().zip(0..).map(|((n, len), at)| Puts { at, value: len.map(|len| vec![*n; len].into()) }).collect();
    let answer = Answer::Yes { once: false, over: false, state, takes: vec![], wants: vec![], becomes: None, laws: None };
    let reads = rows.iter().map(|(n, _)| StateKey { at: None, key: vec![*n].into() }).collect();
    Ask { laws: None, instead: None, next_laws: None, lays: 0, pays: vec![], input: encode(&answer).into(), reads, thing, units: 1_000, program: content_ref(&module("obedient")), max_gives: None, for_signers: None }
}
fn transaction(place: &Place, p: Plan) -> Transaction {
    let by = who(p.signer);
    let (rows, takes) = p.pay.map(|Pay(from, to, n, laid)| (from, Take { by, to: Goes::One { id: who(to) }, row: 0, laid, n: Amount::of(n) })).into_iter().unzip();
    let body = IntentBody {
        asks: p.ask.into_iter().collect(), log_id: place.log, domain_id: DomainId::new(&place.domain).unwrap(), once: Once { at: who(p.signer), id: p.once },
        programs: vec![], shows: 0, admissions: vec![], definitions: vec![], freezes: vec![], holders: vec![], rows, takes, wants: vec![], statements: vec![], valid_from_ms: None, valid_until_ms: p.until, rules: None,
        signers: vec![who(p.signer)],
    };
    let signature = sign(&by, &signed_payload(&body.log_id, &body.domain_id, &body.tx_id()));
    let signatures = vec![decode(&encode(&std::rc::Rc::<[u8]>::from(signature))).unwrap()];
    Transaction { intent: TransitionIntent { body, signatures }, statements: vec![] }
}
fn payload(t: &Transaction) -> Vec<u8> {
    encode(&Payload { pays: None, evidence: vec![], transaction: encode(t).into() })
}
/// The time between two of them: eight hours.
const APART: u64 = 480 * 60_000;
/// So many transactions of one ledger, some of which are refused, and what is there after them on plain rows.
fn history(random: &mut Random, place: &Place, count: usize) -> Vec<Fact> {
    let gold = asset(place);
    let mut things: Vec<(Id, u8)> = Vec::new();
    let mut lying: Vec<(Id, u64)> = Vec::new();
    (0..count).map(|at| {
        let (from, to, amount) = (random.below(PEOPLE - 4), random.below(PEOPLE), 1 + random.below(5_000) as u64);
        let choice = random.below(10);
        let now = at as u64 * APART;
        // Marks that stay for good, and others that go: a few hundred entries go through some periods
        let once = match random.below(4) {
            0 => (forever(random.id()), None),
            n => {
                let minutes = at as u32 * (APART / 60_000) as u32 + n as u32 * 10_000;
                (until(minutes, random.id()), Some(u64::from(minutes) * 60_000))
            }
        };
        let mut plan = Plan { until: once.1, ..Plan::by(from, once.0) };
        match choice {
            // A thing, sometimes with a long state
            5 | 6 => {
                plan.pay = pay(gold, from, to, amount);
                plan.ask = Some(put(None, &[(at as u8, Some(if at % 2 == 0 { 40 } else { 4000 }))]));
            }
            // Which changes, or goes, whoever asks
            7 | 8 if !things.is_empty() => {
                let i = random.below(things.len());
                let (thing, n) = things[i];
                if choice == 8 { things.swap_remove(i); }
                plan.ask = Some(put(Some(thing), &[(n, (choice == 7).then_some(200))]));
            }
            // A row for anybody, and part of one or all of it, sometimes too late
            3 => plan.pay = Some(Pay(Source::Balance { owner: who(from), resource_id: gold }, from, amount, Some(gift(gold, now / 86_400_000 + 9)))),
            4 if !lying.is_empty() => {
                let i = random.below(lying.len());
                let (id, n) = lying[i];
                let some = 1 + random.below(n as usize) as u64;
                plan.pay = Some(Pay(Source::Row { id }, to, some, None));
                plan.signer = to;
                if some == n { lying.swap_remove(i); } else { lying[i].1 -= some; }
            }
            // More than there is
            9 => {
                plan.pay = pay(gold, from, to, u64::MAX);
            }
            _ => plan.pay = pay(gold, from, to, amount),
        }
        let mut t = transaction(place, plan);
        let tx = t.intent.body.tx_id();
        if random.below(12) == 0 {
            t.intent.signatures = vec![decode(&encode(&std::rc::Rc::<[u8]>::from(vec![1; 3309]))).unwrap()];
        } else if t.intent.body.takes.iter().any(|t| t.laid.is_some()) {
            lying.push((row_id(&tx, 0), amount));
        } else if t.intent.body.asks.iter().any(|x| x.thing.is_none()) {
            things.push((thing_id(&tx, 0), at as u8));
        }
        // Whoever enters it signs by that, unless they enter it for somebody else
        let author = match random.below(4) {
            0 => None,
            1 => Some(who(PEOPLE).to_vec()),
            _ => {
                // Now and then once too often, which no ledger takes
                if random.below(12) > 0 { t.intent.signatures = vec![None]; }
                Some(t.intent.body.signers[0].to_vec())
            }
        };
        let payload = if random.below(20) == 0 { vec![0xff; 30] } else { payload(&t) };
        Fact { id: random.id(), at_ms: now, author, payload, shown: vec![], right: None }
    }).collect()
}

/// Every row of a state, from the program itself.
fn rows_of(host: &mut Host, shelf: &Shelf, place: &Place, state: &State) -> BTreeMap<String, host::Table> {
    let mut tables = BTreeMap::new();
    host.follow(shelf, place, &State::new(), state, &mut tables);
    tables.retain(|_, t| !t.is_empty());
    tables
}

/// The roots of topics that are only added to are not known in between, if nobody looks at them.
const PLAIN: Wants = Wants { each: false, merges: false, trace: None };

#[test]
fn cuts_and_copies_change_nothing() {
    for (seed, private) in [(1, 0), (2, 1), (3, 0), (4, 2)] {
        let mut random = Random(seed * 7_919);
        let place = place(private);
        let mut shelf = Shelf::default();
        let mut one = Host::default();
        let first = one.start(&mut shelf, &place, &genesis()).state;
        let facts = history(&mut random, &place, 300);
        // One by one, on an instance that stays
        let (mut state, mut states, mut outcomes) = (first.clone(), vec![first.clone()], vec![]);
        for fact in &facts {
            let done = one.run(&mut shelf, &place, &state, std::slice::from_ref(fact), PLAIN);
            state = done.state;
            states.push(state.clone());
            outcomes.extend(done.judged);
        }
        let codes: BTreeSet<&str> = outcomes.iter().map(|o| &o.code[..]).collect();
        assert!(codes.contains("accepted") && codes.contains("row:too_little") && codes.contains("codec:invalid_cbor") && codes.len() >= 4, "{codes:?}");
        // Cut at random, each part on an instance that knows nothing, and that is given wrong nodes now and then
        for round in 0..6 {
            let (mut at, mut state) = (0, first.clone());
            while at < facts.len() {
                let to = (at + 1 + random.below(50)).min(facts.len());
                let mut cold = Host::default();
                cold.mistakes = (round % 2 == 1).then_some(5);
                let wants = Wants { each: round == 2 || round == 3, merges: round >= 4, trace: (round == 3).then_some("edits") };
                let done = cold.run(&mut shelf, &place, &state, &facts[at..to], wants);
                assert_eq!(done.judged, outcomes[at..to]);
                // In a private state each edit gives the places it touched other secrets, so what comes of one edit for all of them is another root
                if private == 0 || wants.each {
                    assert!(done.state == states[to], "seed {seed}, {at} to {to}");
                }
                if wants.trace.is_some() {
                    assert!(done.each == states[at + 1..=to]);
                    assert_eq!(done.trace.len(), to - at);
                }
                (at, state) = (to, done.state);
            }
            // The rows are the same in any case
            assert!(rows_of(&mut Host::default(), &shelf, &place, &state) == rows_of(&mut Host::default(), &shelf, &place, &states[facts.len()]));
        }
        let tables = rows_of(&mut Host::default(), &shelf, &place, &state);
        let gold = asset(&place);
        let money: u128 = (0..PEOPLE).map(|n| balance(&tables, n, &gold)).sum();
        let laid: u128 = tables.get("rows").into_iter().flatten().map(|(_, (value, _))| {
            let mut f = Fields::open(value).unwrap();
            f.raw("key").unwrap();
            f.get::<Lying>("row").unwrap().amount.low()
        }).sum();
        assert!(laid > 0);
        assert_eq!(money + laid, 1_000_000 * (PEOPLE as u128 - 4));
        // Marks go: every account has two halves at most, and those of the first weeks are over by now
        assert!(!tables.contains_key("marks/even") && tables.contains_key("marks"));
    }
}

/// A thing has more than fits into one node. When the largest row goes, the rest does, and part of it was in a node that nobody has looked at.
/// Often something that was looked for would have stood there, so this tries some.
#[test]
fn two_nodes_become_one_that_was_never_loaded() {
    let mut unseen = 0;
    for seed in 0..60u8 {
        let private = usize::from(seed % 2);
        let (mut random, place) = (Random(u64::from(seed) + 5), place(private));
        let (mut shelf, mut warm) = (Shelf::default(), Host::default());
        let mut state = warm.start(&mut shelf, &place, &genesis()).state;
        let mut fact = |plan| {
            let t = transaction(&place, plan);
            (Fact { id: random.id(), at_ms: 0, author: None, payload: payload(&t), shown: vec![], right: None }, t.intent.body.tx_id())
        };
        let long = |n: u8| Some(match n { 1 => 3000, 2 => 1000, _ => 9 });
        let make = Plan { ask: Some(put(None, &[1, 2, 3, 4, 5, 6].map(|n| (n, long(n))))), ..Plan::by(6, forever([seed; 32])) };
        let (first, tx) = fact(make);
        let done = warm.run(&mut shelf, &place, &state, &[first], PLAIN);
        assert_eq!(done.judged[0].code, "accepted");
        state = done.state;
        let (fact, _) = fact(Plan { ask: Some(put(Some(thing_id(&tx, 0)), &[(1, None)])), ..Plan::by(3, forever([seed; 32])) });
        let mut cold = Host::default();
        // Alone, since another's nodes would stand in for those it lost
        let here = cold.run(&mut shelf, &place, &state, std::slice::from_ref(&fact), PLAIN);
        assert_eq!(here.judged[0].code, "accepted");
        // Whoever comes new finds all of it
        let rows = rows_of(&mut Host::default(), &shelf, &place, &here.state);
        // With the one that says which program it has
        assert_eq!(rows["state"].len(), 6);
        let there = warm.run(&mut shelf, &place, &state, &[fact], PLAIN);
        assert!(here.state == there.state && here.nodes == there.nodes);
        unseen += usize::from(cold.late > 0);
    }
    assert!(unseen > 0);
}

/// The rules on rows, with a tree beside them that is brought up to date by itself, say what the program says.
#[test]
fn the_rules_alone_say_the_same() {
    let place = place(0);
    let mut random = Random(41);
    let facts = history(&mut random, &place, 150);
    let start = genesis::start(&genesis::Place { log_id: place.log, domain_id: DomainId::new(&place.domain).unwrap(), creator: who(0) }, &genesis()).unwrap();
    let mut out = Vec::new();
    head(&mut out, 4, 5);
    write_bytes(&mut out, &place.log);
    write_text(&mut out, &place.domain);
    false.write(&mut out);
    head(&mut out, 4, start.len() as u64);
    for ((topic, table, key), row) in &start {
        head(&mut out, 4, 4);
        write_text(&mut out, &topic.name());
        write_text(&mut out, table.name());
        write_bytes(&mut out, key);
        write_bytes(&mut out, row);
    }
    head(&mut out, 4, facts.len() as u64);
    for fact in &facts {
        head(&mut out, 4, 6);
        write_bytes(&mut out, &fact.payload);
        fact.at_ms.write(&mut out);
        fact.id.write(&mut out);
        fact.author.as_ref().map(|key| std::rc::Rc::<[u8]>::from(&key[..])).write(&mut out);
        true.write(&mut out);
        4_000_000u64.write(&mut out);
    }
    // It compares them itself
    let said = ledger_oracle::answer("transcript", hex(&out).as_bytes()).unwrap();
    assert!(said.len() > 100_000);
}

#[test]
fn a_device_follows_the_state() {
    for private in [0, 2] {
        let mut random = Random(77 + private as u64);
        let place = place(private);
        let (mut shelf, mut one) = (Shelf::default(), Host::default());
        let mut states = vec![one.start(&mut shelf, &place, &genesis()).state];
        for part in history(&mut random, &place, 200).chunks(20) {
            let state = states.last().unwrap().clone();
            states.push(one.run(&mut shelf, &place, &state, part, PLAIN).state);
        }
        for _ in 0..12 {
            let (a, b) = (random.below(states.len()), random.below(states.len()));
            let mut tables = rows_of(&mut Host::default(), &shelf, &place, &states[a]);
            let (rows, _) = Host::default().follow(&shelf, &place, &states[a], &states[b], &mut tables);
            assert!(rows > 0 || a == b);
            tables.retain(|_, t| !t.is_empty());
            assert!(tables == rows_of(&mut Host::default(), &shelf, &place, &states[b]));
        }
        // What it is told is filed under whoever it concerns
        let tables = rows_of(&mut one, &shelf, &place, states.last().unwrap());
        let accounts = &tables["balances"];
        assert!(accounts.iter().all(|(key, (_, labels))| labels["owner"][0][..] == key[..32] && labels["asset"] == [asset(&place)]));
        assert!(tables["state"].values().all(|(_, labels)| labels.contains_key("thing")));
        assert!(tables["rows"].values().all(|(_, labels)| ["asset", "price"].iter().all(|l| labels[*l] == [asset(&place)]) && labels.contains_key("owner")));
        // And the same is answered when it is asked
        let ask = |out: &mut Vec<u8>, n: &usize| Map::of("balance").bytes("owner", &who(*n)).bytes("resourceId", &asset(&place)).write(out);
        let people: Vec<usize> = (0..PEOPLE).collect();
        let mut questions = Vec::new();
        ledger::cbor::head(&mut questions, 4, people.len() as u64 + 2);
        people.iter().for_each(|n| ask(&mut questions, n));
        Map::of("limits").write(&mut questions);
        Map::of("row").bytes("rowId", &[1; 32]).write(&mut questions);
        let answers = Host::default().query(&shelf, &place, states.last().unwrap(), &questions);
        let mut said = Vec::new();
        ledger::cbor::whole(&answers, |r| {
            assert_eq!(r.array()?, people.len() as u64 + 2);
            for _ in &people {
                said.push(Amount::read(r)?);
            }
            assert_eq!(r.any()?[0] >> 5, 5);
            assert!(!r.some());
            Ok(())
        }).unwrap();
        for (n, amount) in people.iter().zip(said) {
            assert_eq!(balance(&tables, *n, &asset(&place)), amount.low());
        }
    }
}

#[test]
fn whoever_is_shown_a_step_finds_the_same() {
    for private in [0, 2] {
        let mut random = Random(5 + private as u64);
        let place = place(private);
        let (mut shelf, mut one) = (Shelf::default(), Host::default());
        let mut state = one.start(&mut shelf, &place, &genesis()).state;
        let facts = history(&mut random, &place, 100);
        let plain = Host::default().run(&mut shelf, &place, &state, &facts, Wants { each: true, ..PLAIN });
        let done = Host::default().run(&mut shelf, &place, &state, &facts, Wants { each: true, trace: Some("evidence"), ..PLAIN });
        assert!(done.state == plain.state && done.judged == plain.judged);
        for (((fact, judged), t), after) in facts.iter().zip(&done.judged).zip(&done.trace).zip(&done.each) {
            let (witness, keys) = (t.witness.as_ref().unwrap(), t.keys.as_deref());
            let accepted = judged.code == "accepted";
            assert_eq!(t.edit_keys.is_some(), private > 0 && accepted, "{}", judged.code);
            // A judge is somebody with nothing of the state
            let judge = |evidence: &[u8], keys: Option<&[u8]>, committed: Option<&Id>| Host::default().judge(&Shelf::default(), &place, &state, fact, evidence, keys, committed);
            let uses: Vec<String> = Host::default().bound(&place, &[&fact.payload]).remove(0).uses.into_iter().map(|(name, ..)| name).collect();
            let right: Vec<Option<Id>> = uses.iter().map(|name| after.get(name).copied()).collect();
            let roots = |f: &mut Fields| f.maps("topics", |t| t.some::<Id>("root")).unwrap();
            let says = |answer: &[u8]| Fields::open(answer).map(|mut f| { f.text("kind").unwrap(); f.text("says").unwrap().to_owned() }).unwrap();
            let answer = judge(witness, keys, t.edit_keys.as_ref());
            assert_eq!(says(&answer), "outcome");
            let mut f = Fields::open(&answer).unwrap();
            assert_eq!((f.text("code").unwrap(), f.text("stage").unwrap(), f.get::<u64>("fuel").unwrap()), (&judged.code[..], &judged.stage[..], judged.fuel));
            assert_eq!(roots(&mut f), right);
            // Whoever signed another answer beside the right roots is found out too
            assert_eq!(f.bytes("answer").unwrap(), &judged.answer[..]);
            assert_eq!(judged.answer.is_empty(), !accepted);
            if accepted && private > 0 {
                assert_eq!(says(&judge(witness, None, None)), "none", "no keys");
                assert_eq!(says(&judge(witness, keys, Some(&[1; 32]))), "none", "others were committed to");
            }
            // Something else in its place gives no other outcome
            for _ in 0..6 {
                let mut other = witness.clone();
                let at = random.below(other.len());
                other[at] ^= 1 << random.below(8);
                let answer = judge(&other, keys, t.edit_keys.as_ref());
                match says(&answer).as_str() {
                    "none" | "short" => {}
                    "outcome" => {
                        let mut f = Fields::open(&answer).unwrap();
                        assert_eq!((f.text("code").unwrap(), roots(&mut f)), (&judged.code[..], right.clone()));
                    }
                    other => panic!("{other}"),
                }
            }
            state = after.clone();
        }
    }
}

#[test]
fn a_balance_has_one_form() {
    for n in [1, 255, 256, u128::from(u64::MAX) + 1, u128::MAX] {
        let row = Balance { amount: Amount::from_u128(n) }.row().unwrap();
        assert_eq!(row, n.to_le_bytes());
        assert!(Balance::read(Some(&row)).ok().unwrap().amount.low() == n);
    }
    assert!(Balance { amount: Amount::ZERO }.row().is_none());
    assert!(Balance::read(None).ok().unwrap().amount == Amount::ZERO);
    // Nor is there one of nothing
    for wrong in [&[][..], &[1; 15], &[1; 17], &[1; 32], &[1; 64], &[0; 16]] {
        assert!(matches!(Balance::read(Some(wrong)), Err(Stop::Fault(Fault::State("balances")))), "{} bytes", wrong.len());
    }
}

/// As Chronolog's host has it (docs/BATCH_PROGRAMS.md there).
#[test]
fn a_verdict_is_written_so() {
    let said = Verdict::Outcome { code: "accepted".into(), stage: "rules".into(), fuel: 7, answer: b"hi".to_vec(), roots: vec![Some([0x11; 32]), None] };
    let bytes = verdict(&said);
    let expected = ["a764636f6465686163636570746564646675656c07646b696e6467766572646963746473617973676f7574636f6d656573746167656572756c657366616e7377657242686966746f7069637382a164726f6f745820", &"11".repeat(32), "a0"].concat();
    assert_eq!(hex_of(&bytes), expected);
    assert!(read_verdict(&bytes).unwrap() == said);
}
fn hex_of(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Nobody's money moves because a page asked their device for it: a host refuses an entry whose author never agreed to what it does.
#[test]
fn a_transaction_needs_its_authors_approval() {
    let about = Host::default().send(&Shelf::default(), &Map::of("about").encode());
    let mut f = Fields::open(&about).unwrap();
    assert!(f.get::<bool>("approves").unwrap());
}

#[test]
fn what_no_host_sends_is_a_fault() {
    let (place, mut shelf) = (place(0), Shelf::default());
    let state = Host::default().start(&mut shelf, &place, &genesis()).state;
    let code = |message: Vec<u8>| fault(&Host::default().send(&shelf, &message));
    assert_eq!(code(vec![]), "message");
    assert_eq!(code(Map::of("other").encode()), "message");
    assert_eq!(code(Map::of("next").encode()), "message");
    assert_eq!(code(Map::of("more").encode()), "message");
    assert_eq!(code(Map::of("about").number("more", 1).encode()), "message");
    let wrong = Place { config: Map::new().encode(), ..place.clone() };
    assert_eq!(code(wrong.message("start", true).bytes("genesis", &genesis()).encode()), "config");
    let ask = |name: &str, ask: &[u8]| place.message("query", false).list("topics", &[0u8; 0], |_, _| {}).text("interface", name).bytes("ask", ask).encode();
    assert_eq!(code(ask("ledger/read/2", &[0x80])), "interface");
    assert_eq!(code(ask("ledger/read/1", &[0x81, 0xa0])), "interface");
    assert_eq!(kind(&Host::default().send(&shelf, &ask("ledger/read/1", &[0x80]))), "answer");
    assert_eq!(kind(&Host::default().send(&shelf, &place.message("start", true).bytes("genesis", &[0xa0]).encode())), "refused");
    // Keys for a public state are none of its own, and the other way round
    let keyed = Place { keys: vec![(1, [1; 32])], ..place.clone() };
    let (name, root) = state.iter().next().unwrap();
    let changes = keyed.message("changes", false).put("topic", |out| keyed.topic(name, Some(root), true).write(out)).text("interface", "ledger/rows/1");
    let mut host = Host::default();
    host.open_for(&[name]);
    host.gives_up = true;
    let answer = host.send(&shelf, &changes.encode());
    assert!(["fault", "needs"].contains(&&kind(&answer)[..]), "{:?}", String::from_utf8_lossy(&answer));
}

#[test]
fn what_has_run_out_stays_so() {
    let (place, mut shelf, mut random) = (place(0), Shelf::default(), Random(3));
    let gold = asset(&place);
    let mut one = Host::default();
    let first = one.start(&mut shelf, &place, &genesis()).state;
    let fact = |random: &mut Random, at_ms, plan: Plan| Fact { id: random.id(), at_ms, author: None, payload: payload(&transaction(&place, plan)), shown: vec![], right: None };
    let pays = |plan: Plan, from: usize| Plan { pay: pay(gold, from, 3, 5), ..plan };
    // A payment, up to its end and after it, whatever date anybody wrote
    for (now, code) in [(100, "accepted"), (101, "bounds:over")] {
        let fact = fact(&mut random, now, Plan { until: Some(100), ..pays(Plan::by(1, forever([now as u8; 32])), 1) });
        assert_eq!(one.run(&mut shelf, &place, &first, &[fact], PLAIN).judged[0].code, code);
    }
    // The same for a row that anybody may take from until a day
    let lay = transaction(&place, Plan { pay: Some(Pay(Source::Balance { owner: who(1), resource_id: gold }, 1, 5, Some(gift(gold, 2)))), ..Plan::by(1, forever([50; 32])) });
    let row = Source::Row { id: row_id(&lay.intent.body.tx_id(), 0) };
    let laid = one.run(&mut shelf, &place, &first, &[Fact { id: random.id(), at_ms: 150, author: None, payload: payload(&lay), shown: vec![], right: None }], PLAIN);
    assert_eq!(laid.judged[0].code, "accepted");
    for (now, code) in [(172_799_999, "accepted"), (172_800_000, "row:not_allowed")] {
        let fact = fact(&mut random, now, Plan { pay: Some(Pay(row.clone(), 2, 5, None)), ..Plan::by(2, forever([now as u8; 32])) });
        assert_eq!(one.run(&mut shelf, &place, &laid.state, &[fact], PLAIN).judged[0].code, code);
    }
    // And no entry comes before the one ahead of it
    let mut facts = |times: &[u64]| times.iter().map(|t| fact(&mut random, *t, pays(Plan::by(1, forever([*t as u8; 32])), 1))).collect::<Vec<_>>();
    let named = [Topic::Account(who(1)).name(), Topic::Account(who(3)).name()];
    let topics: Vec<Vec<u8>> = named.iter().map(|name| place.topic(name, first.get(name), true).encode()).collect();
    one.open_for(&[&named[0], &named[1]]);
    for (since, times, good) in [(5, &[5, 5, 9][..], true), (5, &[4], false), (0, &[7, 6], false), (0, &[], true)] {
        let message = place.message("run", true).number("sinceMs", since).list("topics", &topics, |t, out| out.extend(t)).list("facts", &facts(times), Fact::write).value("each", &false);
        let answer = one.send(&shelf, &message.encode());
        assert!(if good { kind(&answer) == "ready" } else { fault(&answer) == "time" });
    }
}

/// Members settle entries topic by topic. So what is said of a topic there has to be true: `spend` that nothing paid in before makes it fail, and turns that a
/// signer's own account comes before all that others use too.
#[test]
fn whoever_only_spends_succeeds_with_more_as_well() {
    let (place, mut shelf, mut random) = (place(0), Shelf::default(), Random(11));
    let gold = asset(&place);
    let mut one = Host::default();
    let mut state = one.start(&mut shelf, &place, &genesis()).state;
    let (mut paid, mut asked, mut rows) = (0, 0, 0);
    for fact in history(&mut random, &place, 300) {
        let uses = one.bound(&place, &[&fact.payload]).remove(0).uses;
        let account = |n: usize| Topic::Account(who(n)).name();
        let named = |n: usize| uses.iter().find(|(name, ..)| *name == account(n));
        for (name, how, turn) in &uses {
            let person = (0..PEOPLE).any(|n| account(n) == *name);
            match &how[..] {
                "spend" if person => assert_eq!(*turn, 0),
                "write" => { asked += 1; assert!(!person && *turn == 1); }
                "spend" => { rows += 1; assert!(*turn > 0); }
                _ => assert_eq!(*turn, 0),
            }
        }
        let alone = one.run(&mut shelf, &place, &state, std::slice::from_ref(&fact), PLAIN);
        // Somebody who has nothing to do with it pays one of them first
        let rich = (0..PEOPLE - 4).find(|n| named(*n).is_none()).unwrap();
        for to in (0..PEOPLE).filter(|n| named(*n).is_some_and(|(_, how, _)| how == "spend")) {
            let gift = transaction(&place, Plan { pay: pay(gold, rich, to, 7), ..Plan::by(rich, forever(random.id())) });
            let before = Fact { id: random.id(), at_ms: fact.at_ms, author: None, payload: payload(&gift), shown: vec![], right: None };
            let both = one.run(&mut shelf, &place, &state, &[before, fact.clone()], PLAIN);
            assert_eq!(both.judged[0].code, "accepted");
            if alone.judged[0].code == "accepted" {
                paid += 1;
                assert_eq!(both.judged[1].code, "accepted");
            }
        }
        state = alone.state;
    }
    assert!(paid > 100 && asked > 20 && rows > 5, "{paid} {asked} {rows}");
}

/// What is refused for good is refused in every later state (`refused_for_good` in Lean), and some of what isn't goes through later.
#[test]
fn refused_for_good_is_refused_ever_after() {
    let (place, mut shelf, mut random) = (place(0), Shelf::default(), Random(23));
    let mut one = Host::default();
    let mut state = one.start(&mut shelf, &place, &genesis()).state;
    let (mut refused, mut codes, mut later) = (Vec::<(Fact, bool)>::new(), BTreeSet::new(), 0);
    let mut history = history(&mut random, &place, 300);
    // Some come before what they need is there
    for i in (0..history.len() - 12).step_by(7) {
        let (now, then) = (history[i].at_ms, history[i + 12].at_ms);
        history.swap(i, i + 12);
        (history[i].at_ms, history[i + 12].at_ms) = (now, then);
    }
    for (i, fact) in history.into_iter().enumerate() {
        let done = one.run(&mut shelf, &place, &state, std::slice::from_ref(&fact), PLAIN);
        state = done.state;
        let j = &done.judged[0];
        if j.code != "accepted" {
            codes.insert((j.code.clone(), j.lasts));
            refused.push((fact.clone(), j.lasts));
        }
        if i % 20 == 19 {
            let again: Vec<Fact> = refused.iter().map(|(f, _)| Fact { at_ms: fact.at_ms, ..f.clone() }).collect();
            for (f, (_, lasts)) in again.iter().zip(&refused) {
                let code = &one.run(&mut shelf, &place, &state, std::slice::from_ref(f), PLAIN).judged[0].code;
                assert!(!(*lasts && code == "accepted"));
                later += usize::from(code == "accepted");
            }
        }
    }
    let of = |lasts| codes.iter().filter(|(_, l)| *l == lasts).count();
    assert!(of(true) >= 3 && of(false) >= 2 && later > 0, "{codes:?} {later}");
}

/// Whoever signs the same again finds it done, as long as its mark is there, and after that its time is over.
#[test]
fn nothing_is_carried_out_twice() {
    let (place, mut shelf, mut random) = (place(0), Shelf::default(), Random(5));
    let gold = asset(&place);
    let mut one = Host::default();
    let mut state = one.start(&mut shelf, &place, &genesis()).state;
    let day = 24 * 60 * 60_000;
    let pays = |to: usize, amount, days: u32| Plan {
        pay: pay(gold, 1, to, amount),
        until: Some(u64::from(days) * day),
        ..Plan::by(1, until(days * 24 * 60, sha256(&[to as u8, days as u8])))
    };
    let mut run = |at_day: u64, plan: Plan| {
        let fact = Fact { id: random.id(), at_ms: at_day * day, author: None, payload: payload(&transaction(&place, plan)), shown: vec![], right: None };
        let done = one.run(&mut shelf, &place, &state, &[fact], PLAIN);
        state = done.state;
        done.judged[0].code.clone()
    };
    assert_eq!(run(1, pays(2, 5, 20)), "accepted");
    assert_eq!(run(2, pays(2, 5, 20)), "once:done");
    // Another body that carries out the same
    assert_eq!(run(2, pays(2, 6, 20)), "once:done");
    // The next two periods, the second of which takes the place of the first
    assert_eq!(run(10, pays(2, 5, 40)), "accepted");
    assert_eq!(run(70, pays(2, 5, 90)), "accepted");
    assert_eq!(run(70, pays(2, 5, 20)), "bounds:over");
    // Its end cannot be said to be later than its id says, nor lie too far away
    assert_eq!(run(70, Plan { until: Some(80 * day), ..pays(2, 5, 20) }), "once:window");
    assert_eq!(run(70, Plan { until: None, ..pays(2, 5, 90) }), "once:window");
    assert_eq!(run(70, pays(2, 5, 103)), "once:too_far");
    assert_eq!(run(70, pays(2, 5, 102)), "accepted");
    // The state still tells what it can
    let ask = |days: u32| {
        let mark = Mark::Once { id: until(days * 24 * 60, sha256(&[2, days as u8])) };
        Map::of("mark").value("mark", &mark).text("topic", &Topic::Account(who(1)).name()).encode()
    };
    let questions = [&[0x84][..], &ask(20), &ask(40), &ask(90), &ask(88)].concat();
    let answers = Host::default().query(&shelf, &place, &state, &questions);
    let mut said = Vec::new();
    ledger::cbor::whole(&answers, |r| {
        r.array()?;
        for _ in 0..4 {
            let mut f = Fields::open(r.any()?)?;
            said.push((f.get::<bool>("known")?, f.get::<Option<Marked>>("mark")?.is_some()));
        }
        Ok(())
    }).unwrap();
    // The payments until day 20 and 40 have made place for those until 90 and 102
    assert_eq!(said, [(false, false), (false, false), (true, true), (true, false)]);
}
