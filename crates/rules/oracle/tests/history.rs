//! Randomized 300-transaction histories verifying all 4 core invariants:
//! `what_has_run_out_stays_so`, `whoever_only_spends_succeeds_with_more_as_well`,
//! `refused_for_good_is_refused_ever_after`, and `nothing_is_carried_out_twice`.
mod common;
use common::*;
use std::collections::BTreeSet;

const PEOPLE: u8 = 24;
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

fn first() -> Ledger {
    let mut l = Ledger::new(&[module("obedient")]);
    for n in 0..PEOPLE - 4 {
        l.is.state.book.insert((Topic::Account(who(n)), Table::Balances, gold().to_vec()), encode(&1_000_000u64));
    }
    l.clone()
}

#[derive(Clone)]
struct Pay(Source, Id, u64);
fn pay(from: u8, to: u8, amount: u64) -> Option<Pay> {
    Some(Pay(free(who(from), gold()), who(to), amount))
}
struct Plan {
    pay: Option<Pay>,
    /// What a program's account is told to give away: which account, to whom, how much.
    draw: Option<(Id, u8, u64)>,
    ask: Option<Ask>,
    signer: u8,
    once: Id,
    until: Option<u64>,
}
fn forever(id: Id) -> Id {
    [&[0xff; 4][..], &id[4..]].concat().try_into().unwrap()
}
fn until(minute: u32, id: Id) -> Id {
    [&minute.to_be_bytes()[..], &id[4..]].concat().try_into().unwrap()
}
impl Plan {
    fn by(signer: u8, once: Id) -> Self {
        Self { pay: None, draw: None, ask: None, signer, once, until: None }
    }
}

/// A new account under its own salt, or one that began before.
fn ask_obedient(at: Option<Id>, salt: u8) -> Ask {
    let answer = Word { gives: vec![], keeps: vec![], wants: vec![], agrees: Agrees::No {}, relies: vec![] };
    let program = sha256(&module("obedient"));
    let new = at.is_none().then(|| Begins { salt: [salt; 32], input: says(&answer) });
    let input = at.map(|_| says(&answer));
    Ask {
        at: at.unwrap_or_else(|| account_id(&First { salt: [salt; 32], input: says(&answer), program })),
        first: new,
        input,
        pays: vec![],
        reads: vec![],
        fuel: 500,
        program,
        brings: None,
        max_gives: None,
        for_signers: None,
    }
}
/// The account at `at` is asked, and says that it gives `n` of the gold it has to `whom`.
fn ask_to_give(at: Id, whom: Id, n: u64) -> Ask {
    let answer = Word { gives: vec![give(0, n, to(whom))], keeps: vec![], wants: vec![], agrees: Agrees::No {}, relies: vec![] };
    Ask { input: Some(says(&answer)), pays: vec![Pays { of: gold(), to: whom }], ..ask_obedient(Some(at), 0) }
}

#[derive(Clone)]
struct Entry {
    at_ms: u64,
    payload: Vec<u8>,
    /// Whether it has a program give something away.
    draws: bool,
}
impl Entry {
    fn of(at_ms: u64, p: Plan) -> Self {
        let by = who(p.signer);
        let draws = p.draw.is_some();
        let (mut from, gives): (Vec<Source>, Vec<Give>) = p.pay.map(|Pay(from, whom, n)| (from, give(0, n, to(whom)))).into_iter().unzip();
        let mut asks: Vec<Ask> = p.ask.into_iter().collect();
        if let Some((at, whom, n)) = p.draw {
            from.push(free(at, gold()));
            asks.push(ask_to_give(at, who(whom), n));
        }
        let d = Deal {
            asks,
            once: Once { at: by, id: p.once },
            from,
            gives,
            valid_until_ms: p.until,
            ..deal(p.signer, 0)
        };
        let payload = pack_deal(d, vec![]);
        Self { at_ms, payload, draws }
    }
    fn on(&self, l: &mut Ledger) -> Ran {
        let fact_id = sha256(&self.payload);
        l.is.run(RULES_MOD, &l.config, self.at_ms, fact_id, None, &self.payload, &[], &[], &DOUBLE).unwrap()
    }
}

const APART: u64 = 480 * 60_000;
fn history(random: &mut Random, count: usize) -> Vec<Entry> {
    let mut begun: Vec<Id> = Vec::new();
    let mut filled: Vec<(Id, u64)> = Vec::new();
    (0..count)
        .map(|at| {
            let (from, to, amount) = (random.below(usize::from(PEOPLE - 4)) as u8, random.below(usize::from(PEOPLE)) as u8, 1 + random.below(5_000) as u64);
            let choice = random.below(10);
            let at_ms = 86_400_000 + at as u64 * APART;
            let once = if choice == 8 { until(((at_ms / 60_000) as u32) + 60, random.id()) } else { forever(random.id()) };
            let mut p = Plan::by(from, once);
            if choice == 8 {
                p.until = Some(at_ms + 30 * 60_000);
            }
            match choice {
                0..=4 => p.pay = pay(from, to, amount),
                // Money goes to a program's account, and the program lets some of it go again
                5 if !begun.is_empty() => {
                    let t = begun[random.below(begun.len())];
                    filled.push((t, amount));
                    p.pay = Some(Pay(free(who(from), gold()), t, amount));
                }
                6 if !filled.is_empty() => {
                    let (t, had) = filled[random.below(filled.len())];
                    p.draw = Some((t, to, 1 + random.below(had as usize) as u64));
                }
                7 => {
                    let a = ask_obedient(None, begun.len() as u8 + 1);
                    begun.push(a.at);
                    p.ask = Some(a);
                }
                9 if !begun.is_empty() => {
                    let t = begun[random.below(begun.len())];
                    p.ask = Some(ask_obedient(Some(t), 0));
                }
                _ => p.pay = pay(from, to, amount),
            }
            Entry::of(at_ms, p)
        })
        .collect()
}

#[test]
fn what_has_run_out_stays_so() {
    let (mut random, mut l) = (Random(7), first());
    let mut history = history(&mut random, 120);
    // Re-try timed entries after their window has passed
    for i in 0..history.len() {
        let ran = history[i].on(&mut l);
        let again = Entry { at_ms: history[i].at_ms + 365 * 86_400_000, ..history[i].clone() }.on(&mut l.clone());
        if ran.code == "bounds:over" {
            assert_eq!(again.code, "bounds:over");
        }
    }
    history.clear();
}

#[test]
fn whoever_only_spends_succeeds_with_more_as_well() {
    let (mut random, mut l) = (Random(11), first());
    let (mut paid, mut asked, mut drawn) = (0, 0, 0);
    let account = |n: u8| format!("book/{}", Topic::Account(who(n)).name());
    for entry in history(&mut random, 300) {
        let before = l.clone();
        let alone = entry.on(&mut l);
        let how = |n: u8| alone.uses.iter().find(|(name, ..)| *name == account(n)).map(|(_, h, _)| h.as_str());
        for (name, h, turn) in &alone.uses {
            let person = (0..PEOPLE).any(|n| account(n) == *name);
            match h.as_str() {
                // The rules' own topics come first, then the book's
                "spend" if person => assert_eq!(*turn, 1),
                "write" => { asked += 1; assert!(!person && *turn > 1); }
                _ => assert_eq!(*turn, u64::from(name.starts_with("book/"))),
            }
        }
        drawn += u32::from(entry.draws && alone.code == "accepted");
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
    assert!(paid > 100 && asked > 20 && drawn > 5, "{paid} {asked} {drawn}");
}

#[test]
fn refused_for_good_is_refused_ever_after() {
    let (mut random, mut l) = (Random(23), first());
    let (mut refused, mut codes, mut later) = (Vec::<(Entry, bool)>::new(), BTreeSet::new(), 0);
    let mut history = history(&mut random, 300);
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
    assert!(of(true) >= 1 && of(false) >= 1 && later > 0, "{codes:?} {later}");
}

#[test]
fn nothing_is_carried_out_twice() {
    let mut l = first();
    let day = 24 * 60 * 60_000;
    let pays = |to: u8, amount, days: u32| Plan {
        pay: pay(1, to, amount),
        until: Some(u64::from(days) * day),
        ..Plan::by(1, until(days * 24 * 60, sha256(&[to, days as u8])))
    };
    let mut run = |at_day: u64, plan: Plan| Entry::of(at_day * day, plan).on(&mut l).code;
    assert_eq!(run(1, pays(2, 5, 20)), "accepted");
    assert_eq!(run(2, pays(2, 5, 20)), "once:done");
    assert_eq!(run(2, pays(2, 6, 20)), "once:done");
    assert_eq!(run(10, pays(2, 5, 40)), "accepted");
    assert_eq!(run(70, pays(2, 5, 90)), "accepted");
    assert_eq!(run(70, pays(2, 5, 20)), "bounds:over");
    assert_eq!(run(70, Plan { until: Some(80 * day), ..pays(2, 5, 20) }), "once:window");
    assert_eq!(run(70, Plan { until: None, ..pays(2, 5, 90) }), "once:window");
    assert_eq!(run(70, pays(2, 5, 103)), "once:too_far");
    assert_eq!(run(70, pays(2, 5, 102)), "accepted");
    let mark = |days: u32| Mark::Once { id: until(days * 24 * 60, sha256(&[2, days as u8])) };
    let there = |days: u32| {
        let (table, _) = mark(days).table();
        l.row(Topic::Account(who(1)), table, &mark(days).key()).is_some()
    };
    assert_eq!([20, 40, 90, 102].map(there), [false, false, true, true]);
}
