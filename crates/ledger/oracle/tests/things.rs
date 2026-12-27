//! Contracts that are WebAssembly programs (Spec 04): a pool of two assets, from its beginning to the last one who leaves; what a program can't do whatever
//! it answers; and a second ledger that checks a step in which one was asked.
mod common;
use common::*;

choice! { Wish {
    Open = "open" { limit: Option<Id> = "limit", payee: Id = "payee", share: Id = "share", of: Vec<Id> = "assets", puts: Vec<u64> = "brings" },
    Swap = "swap" { side: u32 = "side", least: u64 = "least", payee: Id = "payee", brings: u64 = "brings" },
    Leave = "leave" { payee: Id = "payee", shares: u64 = "shares", ticket: Option<Id> = "ticket" },
    Begin = "begin" {},
} }
struct Market {
    program: Bytes,
    pool: Id,
    share: Id,
}
/// A pool with 100,000 gold and 50,000 silver, all of which Alice has brought.
fn market() -> (Ledger, Market) {
    let program = module("market");
    let mut l = Ledger::new(std::slice::from_ref(&program));
    let begin = IntentBody { asks: vec![ask(None, &program, &Wish::Begin {}, &[])], ..plan(ALICE, 1) };
    let pool = thing_id(&begin.tx_id(), 0);
    assert_eq!(l.code(ALICE, begin), "accepted");
    let shares = defined(3, pool, MintedBy::Issuer);
    let share = shares.id();
    let open = IntentBody {
        definitions: vec![shares],
        rows: vec![free(who(ALICE), gold()), free(who(ALICE), silver()), Source::Supply { unit: None, resource_id: share }],
        takes: vec![take(who(ALICE), 0, 100_000, Goes::One { id: pool }), take(who(ALICE), 1, 50_000, Goes::One { id: pool })],
        asks: vec![ask(Some(pool), &program, &Wish::Open { payee: who(ALICE), share, of: vec![gold(), silver()], limit: None, puts: vec![100_000, 50_000] }, &[(share, Some(who(ALICE)))])],
        ..plan(ALICE, 2)
    };
    assert_eq!(l.code(ALICE, open), "accepted");
    assert_eq!(l.has(who(ALICE), share), 100_000);
    (l, Market { program, pool, share })
}
impl Market {
    /// Somebody gives gold and gets silver.
    fn swap(&self, by: u8, once: u8, brings: u64, least: u64) -> IntentBody {
        IntentBody {
            rows: vec![free(who(by), gold()), free(self.pool, silver())],
            takes: vec![take(who(by), 0, brings, Goes::One { id: self.pool })],
            wants: vec![Want { of: silver(), to: who(by), form: None, n: Amount::of(least) }],
            asks: vec![ask(Some(self.pool), &self.program, &Wish::Swap { side: 0, least: 0, payee: who(by), brings }, &[(silver(), Some(who(by)))])],
            ..plan(by, once)
        }
    }
}

#[test]
fn a_pool_from_its_beginning_to_the_last_one_who_leaves() {
    let (mut l, m) = market();
    // Both were written before either was entered, and both get through, each at the price of its turn
    let (first, second) = (m.swap(BOB, 3, 1_000, 400), m.swap(ALICE, 4, 1_000, 400));
    assert_eq!((l.code(BOB, first), l.code(ALICE, second)), ("accepted".into(), "accepted".into()));
    let (a, b) = (l.has(who(BOB), silver()) - 1_000_000, l.has(who(ALICE), silver()) - 950_000);
    assert_eq!((a, b), (493, 483));
    let late = m.swap(BOB, 5, 1_000, 480);
    assert_eq!(l.code(BOB, late), "row:underpaid");
    // Everybody out
    let leave = IntentBody {
        rows: vec![free(who(ALICE), m.share), free(m.pool, gold()), free(m.pool, silver())],
        takes: vec![take(who(ALICE), 0, 100_000, Goes::Supply { unit: None, resource_id: m.share })],
        asks: vec![ask(Some(m.pool), &m.program, &Wish::Leave { payee: who(ALICE), shares: 100_000, ticket: None }, &[(gold(), Some(who(ALICE))), (silver(), Some(who(ALICE)))])],
        ..plan(ALICE, 6)
    };
    assert_eq!(l.code(ALICE, leave), "accepted");
    assert_eq!((l.has(m.pool, gold()), l.has(m.pool, silver()), l.has(who(ALICE), m.share)), (0, 0, 0));
    assert_eq!((l.has(who(ALICE), gold()) + l.has(who(BOB), gold()), l.has(who(ALICE), silver()) + l.has(who(BOB), silver())), (2_000_000, 2_000_000));
}

/// Whoever asks says which rows of state a program is shown. A pool that is shown an empty one under another name must not take itself for new.
#[test]
fn nobody_opens_a_pool_twice() {
    let (mut l, m) = market();
    let shares = defined(4, m.pool, MintedBy::Issuer);
    let share = shares.id();
    let mut again = ask(Some(m.pool), &m.program, &Wish::Open { payee: who(BOB), share, of: vec![gold(), silver()], limit: None, puts: vec![1, 1] }, &[(share, Some(who(BOB)))]);
    again.reads[0].key = bytes(b"other");
    let open = IntentBody {
        definitions: vec![shares],
        rows: vec![free(who(BOB), gold()), free(who(BOB), silver()), Source::Supply { unit: None, resource_id: share }],
        takes: vec![take(who(BOB), 0, 1, Goes::One { id: m.pool }), take(who(BOB), 1, 1, Goes::One { id: m.pool })],
        asks: vec![again],
        ..plan(BOB, 7)
    };
    assert_eq!(l.code(BOB, open), "ask:no(1)");
}

#[test]
fn what_a_program_cannot_do() {
    let (mut l, m) = market();
    let swap = |change: &dyn Fn(&mut IntentBody)| {
        let mut b = m.swap(BOB, 9, 1_000, 400);
        change(&mut b);
        b
    };
    let cases: Vec<(IntentBody, &str)> = vec![
        // The program's own no, with its number
        (swap(&|b| b.asks[0].input = encode(&Wish::Swap { side: 0, least: 494, payee: who(BOB), brings: 1_000 }).into()), "ask:no(4)"),
        // It wants more than comes
        (swap(&|b| b.asks[0].input = encode(&Wish::Swap { side: 0, least: 0, payee: who(BOB), brings: 1_001 }).into()), "row:underpaid"),
        (swap(&|b| b.asks[0].units = 1), "ask:no_answer"),
        (swap(&|b| b.asks[0].pays.clear()), "ask:beyond"),
        (swap(&|b| b.asks[0].program = [7; 32]), "ask:other_program"),
        (swap(&|b| b.asks.push(Ask { thing: Some(who(ALICE)), ..b.asks[0].clone() })), "ask:absent"),
        (swap(&|b| b.asks.push(b.asks[0].clone())), "ask:malformed"),
        (swap(&|b| b.asks[0].reads[0].key = bytes(&[])), "ask:malformed"),
        (swap(&|b| b.asks[0].lays = 17), "ask:malformed"),
        // Nobody says it for the pool
        (swap(&|b| b.asks.clear()), "intent:no_say"),
        (swap(&|b| b.asks[0].thing = Some(who(ALICE))), "intent:no_say"),
        (swap(&|b| b.takes.push(take(m.pool, 1, 400, Goes::One { id: who(BOB) }))), "row:not_signed"),
        // A pool takes nobody's mark
        (swap(&|b| b.once.at = m.pool), "once:not_by_its_account"),
        (swap(&|_| ()), "accepted"),
    ];
    let at = l.at;
    for (i, (body, code)) in cases.into_iter().enumerate() {
        l.at = at;
        assert_eq!(l.code(BOB, body), code, "case {i}");
    }
}

/// What a ledger is shown of one step of another, and what it finds.
fn checks(s: &Step, l: &Ledger, change: impl FnOnce(&mut StepInput, &mut Rc<[u8]>)) -> bool {
    let place = place();
    let rules = encode(&LedgerRules { log_id: place.log, config: bytes(&place.config), module: MODULE, domain_id: DomainId::new(&place.domain).unwrap() });
    let shown = s.ran.shown.as_ref().unwrap();
    let (mut input, mut witness) = (StepInput { at_ms: s.at_ms, entry: s.entry.clone(), shown: vec![], transaction: s.transaction.clone() }, shown.witness.clone());
    change(&mut input, &mut witness);
    let input = encode(&input);
    let (from, after) = (l.world.root(s.from), l.world.root(s.ran.state));
    let leaf = StepLeaf { input: step_input_hash(&input), after, clock_ms: s.at_ms, keys: None };
    let claim = Claim { to: after, from, to_ms: s.at_ms, count: 1, rules: rules_hash(&rules), steps: steps_root(&[leaf]), from_ms: 0, through_ms: s.at_ms };
    let evidence = Evidence::Step {
        path: vec![], above: shown.above.clone(), after, input: input.into(), rules: rules.into(), before: None, clock_ms: s.at_ms, witness, edit_keys: None, committed: None,
    };
    let (rows, here) = (Rows::new(), DomainId::new("home").unwrap());
    let state = State { log_id: &[1; 32], domain_id: &here, tables: &rows };
    finding_holds(&encode(&Finding::Step { claim, index: 0 }), &encode(&evidence), &state, &Double).unwrap()
}
/// A program that gives out one more than its code says.
fn generous(module: &[u8], units: u32, message: &[u8]) -> Option<Vec<u8>> {
    let mut answer = decode::<Answer>(&things::run(module, units, message)?).unwrap();
    if let Answer::Yes { takes, .. } = &mut answer {
        for t in takes.iter_mut() {
            t.amount = t.amount.plus(Amount::of(1)).unwrap();
        }
    }
    Some(encode(&answer))
}

#[test]
fn another_ledger_checks_a_step_that_asked_a_program() {
    let (mut l, m) = market();
    let swap = m.swap(BOB, 3, 1_000, 400);
    let before = l.at;
    let step = l.step(BOB, swap.clone());
    assert_eq!(step.ran.code, "accepted");
    let shown = step.ran.shown.as_ref().unwrap();
    println!("a swap shown to another ledger: {} bytes, of which the program has {}", shown.witness.len() + shown.above.witness.len() + step.transaction.len(), m.program.len());
    // It has nothing but what it is shown: no state, no program
    assert!(checks(&step, &l, |_, _| {}));

    // Whoever runs that ledger says the program answered something else. The state after that isn't the one its code leads to
    l.at = before;
    l.world.host.runs = generous;
    let forged = l.step(BOB, swap);
    l.world.host.runs = things::run;
    assert_eq!(forged.ran.code, "accepted");
    assert!(l.world.root(forged.ran.state) != l.world.root(step.ran.state));
    assert!(!checks(&forged, &l, |_, _| {}));

    // Another program in its place, at every tenth of its length
    let code = |w: &[u8]| w.windows(64).position(|part| *part == m.program[..64]).expect("the program is shown");
    for tenth in 0..10 {
        let changed = checks(&step, &l, |_, w| {
            let mut other = w.to_vec();
            other[code(w) + m.program.len() * tenth / 10] ^= 1;
            *w = other.into();
        });
        assert!(!changed, "with another byte after {tenth} tenths");
    }
    // Another question than the one that was signed
    assert!(!checks(&step, &l, |input, _| {
        let mut t: Transaction = decode(&input.transaction).unwrap();
        t.intent.body.asks[0].input = encode(&Wish::Swap { side: 0, least: 1, payee: who(BOB), brings: 1_000 }).into();
        input.transaction = encode(&t).into();
    }));
}

/// Terms by which a row may be taken by anybody from its owner, for nothing.
fn open_to_all(asset: Id) -> Laid {
    Laid { form: None, lanes: None, terms: Terms { by: None, of: asset, per: None, from: 0, only: None, bound: false, least: Amount::ZERO, until: Until::Day { day: 90 } }, standing: None }
}
/// A program that answers what it is told to, whoever asks and whatever that does to it.
#[test]
fn whatever_a_program_answers_it_gives_away_only_its_own() {
    let program = module("obedient");
    let mut l = Ledger::new(std::slice::from_ref(&program));
    let say = |a: Answer| bytes(&encode(&a));
    let yes = |takes: Vec<Gives>, state| Answer::Yes { once: false, over: false, state, takes, wants: vec![], becomes: None, laws: None };
    let asks = |thing: Option<Id>, a: Answer, pays: &[(Id, Option<Id>)]| {
        let mut x = ask(thing, &program, &0u64, pays);
        x.input = say(a);
        vec![x]
    };
    let begin = IntentBody { asks: asks(None, yes(vec![], vec![]), &[]), ..plan(ALICE, 1) };
    let thing = thing_id(&begin.tx_id(), 0);
    assert_eq!(l.code(ALICE, begin), "accepted");
    let fill = IntentBody { rows: vec![free(who(ALICE), gold())], takes: vec![take(who(ALICE), 0, 500, Goes::One { id: thing })], ..plan(ALICE, 2) };
    assert_eq!(l.code(ALICE, fill), "accepted");
    let at = l.at;
    let gives = |row: u32, n: u64, laid| Gives { to: Goes::One { id: who(BOB) }, row, laid, amount: Amount::of(n) };
    let rows = vec![free(thing, gold()), free(who(ALICE), gold()), Source::Supply { unit: None, resource_id: gold() }];
    let mut check = |rows: Vec<Source>, a: Answer, change: &dyn Fn(&mut IntentBody), code: &str| {
        l.at = at;
        let mut body = IntentBody { rows, asks: asks(Some(thing), a, &[(gold(), Some(who(BOB)))]), ..plan(BOB, 3) };
        change(&mut body);
        // Whose balance is named has to sign
        if body.rows.contains(&free(who(ALICE), gold())) {
            body.signers = vec![who(ALICE), who(BOB)];
            body.signers.sort();
        }
        let tx = body.tx_id();
        assert_eq!(l.step_by(&[BOB, ALICE], body), code);
        (l.has(thing, gold()), l.has(who(ALICE), gold()), l.has(who(BOB), gold()), l.world.row(l.at, &(Topic::Row(row_id(&tx, 32)), Table::Rows, vec![])).is_some())
    };
    let nothing = |_: &mut IntentBody| {};
    let same = (500, 999_500, 1_000_000, false);
    assert_eq!(check(rows[..2].to_vec(), yes(vec![gives(0, 500, None)], vec![]), &nothing, "accepted"), (0, 999_500, 1_000_500, false));
    // More than it has, somebody else's, an asset that isn't its own, somebody the entry didn't name, a row the entry didn't name
    assert_eq!(check(rows[..2].to_vec(), yes(vec![gives(0, 300, None), gives(0, 201, None)], vec![]), &nothing, "row:too_little"), same);
    assert_eq!(check(rows[..2].to_vec(), yes(vec![gives(1, 1, None)], vec![]), &nothing, "row:not_allowed"), same);
    assert_eq!(check(rows[..2].to_vec(), yes(vec![gives(2, 1, None)], vec![]), &nothing, "ask:beyond"), same);
    assert_eq!(check(rows[..2].to_vec(), yes(vec![gives(0, 1, None)], vec![]), &|b| b.asks[0].pays[0].to = Some(who(ALICE)), "ask:beyond"), same);
    // What it lays has to be named too
    let laid = || yes(vec![gives(0, 5, Some(open_to_all(gold())))], vec![]);
    assert_eq!(check(rows[..1].to_vec(), laid(), &nothing, "ask:beyond"), same);
    assert_eq!(check(rows[..1].to_vec(), laid(), &|b| b.asks[0].lays = 1, "accepted"), (495, 999_500, 1_000_000, true));
    // Its state: its own rows, within bounds
    let puts = |at: u32, value: Option<Bytes>| yes(vec![], vec![Puts { at, value }]);
    assert_eq!(check(vec![], puts(0, Some(bytes(&[1; 4096]))), &nothing, "accepted"), same);
    assert_eq!(check(vec![], puts(0, Some(bytes(&[1; 4097]))), &nothing, "ask:no_answer"), same);
    assert_eq!(check(vec![], puts(1, None), &nothing, "ask:beyond"), same);
    assert_eq!(check(vec![], puts(0, None), &|b| b.asks[0].reads[0].at = Some(who(ALICE)), "ask:beyond"), same);
    // The mark lies with it only if it says so
    let takes_it = |once| Answer::Yes { once, over: false, state: vec![], takes: vec![], wants: vec![], becomes: None, laws: None };
    assert_eq!(check(vec![], takes_it(false), &|b| b.once.at = thing, "once:not_by_its_account"), same);
    assert_eq!(check(vec![], takes_it(true), &|b| b.once.at = thing, "accepted"), same);
    // It ends, and is no thing any more
    let over = Answer::Yes { once: false, over: true, state: vec![], takes: vec![], wants: vec![], becomes: None, laws: None };
    check(vec![], over, &nothing, "accepted");
    let again = IntentBody { asks: asks(Some(thing), yes(vec![], vec![]), &[]), ..plan(BOB, 4) };
    assert_eq!(l.code(BOB, again), "ask:absent");
}
