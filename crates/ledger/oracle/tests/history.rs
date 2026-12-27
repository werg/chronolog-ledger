//! Histories of a few hundred transactions on plain rows: what a ledger says of a transaction before it is run, and what it has once refused, stays true.
mod common;
use common::*;
use ledger::ids::Amount;
use std::collections::BTreeSet;

const PEOPLE: u8 = 24;
/// Numbers by chance, the same each time.
struct Random(u64);
impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 16
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn id(&mut self) -> Id {
        sha256(&self.next().to_le_bytes())
    }
}

/// Everybody but four has a million of the one asset, and there is a program that says what it is told to.
fn first() -> Ledger {
    let mut l = Ledger::new(&[module("obedient")]);
    for n in 0..PEOPLE - 4 {
        l.is.rows.insert((Topic::Account(who(n)), Table::Balances, gold().to_vec()), encode(&1_000_000u64));
    }
    // So the roots are right too
    l.clone()
}

/// So much of a balance or a row, to somebody, as it is attached there.
#[derive(Clone)]
struct Pay(Source, u8, u64, Option<Laid>);
/// From somebody's balance to somebody.
fn pay(from: u8, to: u8, amount: u64) -> Option<Pay> {
    Some(Pay(free(who(from), gold()), to, amount, None))
}
/// For anybody who likes, up to a day.
fn gift(day: u64) -> Laid {
    Laid { form: None, lanes: None, terms: Terms { by: None, of: gold(), per: None, from: 0, only: None, bound: false, least: Amount::ZERO, until: Until::Day { day } }, standing: None }
}
struct Plan {
    pay: Option<Pay>,
    ask: Option<Ask>,
    signer: u8,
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
    fn by(signer: u8, once: Id) -> Self {
        Self { pay: None, ask: None, signer, once, until: None }
    }
}
/// The program that answers what it is told to is asked to put these into the state of a thing. None: a new one.
fn put(thing: Option<Id>, rows: &[(u8, Option<usize>)]) -> Ask {
    let state = rows.iter().zip(0..).map(|((n, len), at)| Puts { at, value: len.map(|len| vec![*n; len].into()) }).collect();
    let answer = Answer::Yes { once: false, over: false, state, takes: vec![], wants: vec![], becomes: None, laws: None };
    let reads = rows.iter().map(|(n, _)| StateKey { at: None, key: vec![*n].into() }).collect();
    Ask { laws: None, instead: None, next_laws: None, lays: 0, pays: vec![], input: encode(&answer).into(), reads, thing, fuel: 50, program: content_ref(&module("obedient")), max_gives: None, for_signers: None }
}
/// A transaction that one person signs, by itself or by entering it.
fn transaction(p: Plan) -> Transaction {
    let by = who(p.signer);
    let (rows, takes) = p.pay.map(|Pay(from, to, n, laid)| (from, Take { laid, ..take(by, 0, n, Goes::One { id: who(to) }) })).into_iter().unzip();
    let body = IntentBody { asks: p.ask.into_iter().collect(), once: Once { at: by, id: p.once }, rows, takes, valid_until_ms: p.until, ..plan(p.signer, 0) };
    let signature = sign(&by, &signed_payload(&body.log_id, &body.domain_id, &body.tx_id()));
    Transaction { intent: TransitionIntent { body, signatures: vec![decode(&encode(&bytes(&signature))).unwrap()] }, statements: vec![] }
}
fn payload(t: &Transaction) -> Vec<u8> {
    encode(&Payload { evidence: vec![], transaction: encode(t).into() })
}
/// An entry, which can be made at any time.
#[derive(Clone)]
struct Entry {
    at_ms: u64,
    author: Option<Id>,
    payload: Vec<u8>,
}
impl Entry {
    fn of(at_ms: u64, plan: Plan) -> Self {
        Self { at_ms, author: None, payload: payload(&transaction(plan)) }
    }
    fn on(&self, l: &mut Ledger) -> Ran {
        let fact = Fact { id: sha256(&self.payload), at_ms: self.at_ms, author: self.author, shown: vec![] };
        l.is.run([7; 32], &l.config, &fact, &self.payload, &DOUBLE).unwrap()
    }
}
/// The time between two of them: eight hours.
const APART: u64 = 480 * 60_000;
/// So many transactions of one ledger, some of which are refused.
fn history(random: &mut Random, count: usize) -> Vec<Entry> {
    let mut things: Vec<(Id, u8)> = Vec::new();
    let mut lying: Vec<(Id, u64)> = Vec::new();
    (0..count).map(|at| {
        let (from, to, amount) = (random.below(usize::from(PEOPLE - 4)) as u8, random.below(usize::from(PEOPLE)) as u8, 1 + random.below(5_000) as u64);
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
                plan.pay = pay(from, to, amount);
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
            3 => plan.pay = Some(Pay(free(who(from), gold()), from, amount, Some(gift(now / 86_400_000 + 9)))),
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
                plan.pay = pay(from, to, u64::MAX);
            }
            _ => plan.pay = pay(from, to, amount),
        }
        let mut t = transaction(plan);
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
            1 => Some(who(PEOPLE)),
            _ => {
                // Now and then once too often, which no ledger takes
                if random.below(12) > 0 { t.intent.signatures = vec![None]; }
                Some(t.intent.body.signers[0])
            }
        };
        let payload = if random.below(20) == 0 { vec![0xff; 30] } else { payload(&t) };
        Entry { at_ms: now, author, payload }
    }).collect()
}

#[test]
fn what_has_run_out_stays_so() {
    let first = first();
    // A payment, up to its end and after it, whatever date anybody wrote
    for (now, code) in [(100, "accepted"), (101, "bounds:over")] {
        let entry = Entry::of(now, Plan { until: Some(100), pay: pay(1, 3, 5), ..Plan::by(1, forever([now as u8; 32])) });
        assert_eq!(entry.on(&mut first.clone()).code, code);
    }
    // The same for a row that anybody may take from until a day
    let mut l = first.clone();
    let lay = transaction(Plan { pay: Some(Pay(free(who(1), gold()), 1, 5, Some(gift(2)))), ..Plan::by(1, forever([50; 32])) });
    let row = Source::Row { id: row_id(&lay.intent.body.tx_id(), 0) };
    assert_eq!(Entry { at_ms: 150, author: None, payload: payload(&lay) }.on(&mut l).code, "accepted");
    for (now, code) in [(172_799_999, "accepted"), (172_800_000, "row:not_allowed")] {
        let entry = Entry::of(now, Plan { pay: Some(Pay(row.clone(), 2, 5, None)), ..Plan::by(2, forever([now as u8; 32])) });
        assert_eq!(entry.on(&mut l.clone()).code, code);
    }
}

/// Members settle entries topic by topic. So what is said of a topic there has to be true: `spend` that nothing paid in before makes it fail, and turns that a
/// signer's own account comes before all that others use too.
#[test]
fn whoever_only_spends_succeeds_with_more_as_well() {
    let (mut random, mut l) = (Random(11), first());
    let (mut paid, mut asked, mut rows) = (0, 0, 0);
    let account = |n: u8| Topic::Account(who(n)).name();
    for entry in history(&mut random, 300) {
        let before = l.clone();
        let alone = entry.on(&mut l);
        let how = |n: u8| alone.uses.iter().find(|used| used.name == account(n)).map(|used| used.how);
        for used in &alone.uses {
            let person = (0..PEOPLE).any(|n| account(n) == used.name);
            match used.how {
                "spend" if person => assert_eq!(used.turn, 0),
                "write" => { asked += 1; assert!(!person && used.turn == 1); }
                "spend" => { rows += 1; assert!(used.turn > 0); }
                _ => assert_eq!(used.turn, 0),
            }
        }
        // Somebody who has nothing to do with it pays one of them first
        let rich = (0..PEOPLE - 4).find(|n| how(*n).is_none()).unwrap();
        for to in (0..PEOPLE).filter(|n| how(*n) == Some("spend")) {
            let mut l = before.clone();
            assert_eq!(Entry::of(entry.at_ms, Plan { pay: pay(rich, to, 7), ..Plan::by(rich, forever(random.id())) }).on(&mut l).code, "accepted");
            let after = entry.on(&mut l).code;
            if alone.code == "accepted" {
                paid += 1;
                assert_eq!(after, "accepted");
            }
        }
    }
    assert!(paid > 100 && asked > 20 && rows > 5, "{paid} {asked} {rows}");
}

/// What is refused for good is refused in every later state (`refused_for_good` in Lean), and some of what isn't goes through later.
#[test]
fn refused_for_good_is_refused_ever_after() {
    let (mut random, mut l) = (Random(23), first());
    let (mut refused, mut codes, mut later) = (Vec::<(Entry, bool)>::new(), BTreeSet::new(), 0);
    let mut history = history(&mut random, 300);
    // Some come before what they need is there
    for i in (0..history.len() - 12).step_by(7) {
        let (now, then) = (history[i].at_ms, history[i + 12].at_ms);
        history.swap(i, i + 12);
        (history[i].at_ms, history[i + 12].at_ms) = (now, then);
    }
    for (i, entry) in history.into_iter().enumerate() {
        let ran = entry.on(&mut l);
        if ran.code != "accepted" {
            codes.insert((ran.code, ran.lasts));
            refused.push((entry.clone(), ran.lasts));
        }
        if i % 20 == 19 {
            for (old, lasts) in &refused {
                let code = Entry { at_ms: entry.at_ms, ..old.clone() }.on(&mut l.clone()).code;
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
    let mut l = first();
    let day = 24 * 60 * 60_000;
    let pays = |to: u8, amount, days: u32| Plan { pay: pay(1, to, amount), until: Some(u64::from(days) * day), ..Plan::by(1, until(days * 24 * 60, sha256(&[to, days as u8]))) };
    let mut run = |at_day: u64, plan: Plan| Entry::of(at_day * day, plan).on(&mut l).code;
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
    // The state still tells what it can: the payments until day 20 and 40 have made place for those until 90 and 102
    let mark = |days: u32| Mark::Once { id: until(days * 24 * 60, sha256(&[2, days as u8])) };
    let there = |days: u32| { let (table, _) = mark(days).table(); l.row(Topic::Account(who(1)), table, &mark(days).key()).is_some() };
    assert_eq!([20, 40, 90, 102].map(there), [false, false, true, true]);
}
