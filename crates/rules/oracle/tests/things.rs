//! Market pool lifecycle, contract safety bounds, and the obedient contract proving a program
//! can only ever give away what belongs to it within the entry's declared bounds (Spec 04, Spec 11 §2).
mod common;
use common::*;

record! {
    Limit {
        days: u32 = "days",
        one_in: u32 = "oneIn",
        hold_ms: u64 = "holdMs",
        stop_ms: u64 = "stopMs",
        stopper: Option<Id> = "stopper",
    }
}
choice! { Wish {
    Open = "open" { limit: Option<Limit> = "limit", payee: Id = "payee", share: Id = "share", of: Vec<Id> = "assets", puts: Vec<u64> = "brings" },
    Swap = "swap" { side: u32 = "side", least: u64 = "least", payee: Id = "payee", brings: u64 = "brings" },
    Leave = "leave" { payee: Id = "payee", shares: u64 = "shares", ticket: Option<Id> = "ticket" },
} }

struct Market {
    program: Bytes,
    pool: Id,
    share: Id,
}

fn market() -> (Ledger, Market) {
    let program = module("market");
    let mut l = Ledger::new(std::slice::from_ref(&program));
    let own_hash = NOTHING_TOLD;
    let d0 = deal(ALICE, 1);
    let placeholder_tx = d0.tx_id(&own_hash);
    let _ = placeholder_tx;
    // Two-step open: define share issued by the pool's `thing_id` computed from the open deal itself.
    let make_open = |share: Id, defs: Vec<Definition>| Deal {
        definitions: defs,
        rows: vec![free(who(ALICE), gold()), free(who(ALICE), silver()), Source::Supply { unit: None, resource_id: share }],
        takes: vec![
            take(who(ALICE), 0, 100_000, Goes::Ask { index: 0 }),
            take(who(ALICE), 1, 50_000, Goes::Ask { index: 0 }),
        ],
        asks: vec![ask(
            None,
            &program,
            &Wish::Open { payee: who(ALICE), share, of: vec![gold(), silver()], limit: None, puts: vec![100_000, 50_000] },
            &[(share, Some(who(ALICE)))],
        )],
        ..deal(ALICE, 1)
    };
    // First begin the pool thing with an empty open? No — market opens on creation when share is defined by a second tx,
    // OR open on creation with Alice as issuer? Let's check: market requires `pool` to mint shares, so open in 2 steps:
    // Actually in `market`, `Open` expects the share's issuer to be `pool` (`me`), so begin `pool` via `Begin` first!
    let begin_wish_raw = book::maps::Map::of("begin").encode();
    let mut begin_ask = ask(None, &program, &0u64, &[]);
    begin_ask.input = begin_wish_raw.into();
    let begin = Deal { asks: vec![begin_ask], ..deal(ALICE, 1) };
    let pool = thing_id(&begin.tx_id(&own_hash), 0);
    assert_eq!(l.code(ALICE, begin), "accepted");
    let shares = defined(3, pool, MintedBy::Issuer);
    let share = shares.id();
    let mut open_deal = make_open(share, vec![shares]);
    open_deal.once = deal(ALICE, 2).once;
    open_deal.asks[0].thing = Some(pool);
    open_deal.takes[0].to = Goes::One { id: pool };
    open_deal.takes[1].to = Goes::One { id: pool };
    assert_eq!(l.code(ALICE, open_deal), "accepted");
    (l, Market { program, pool, share })
}

impl Market {
    fn swap(&self, by: u8, once: u8, brings: u64, least: u64) -> Deal {
        Deal {
            rows: vec![free(who(by), gold()), free(self.pool, silver())],
            takes: vec![take(who(by), 0, brings, Goes::One { id: self.pool })],
            wants: vec![Want { of: silver(), to: who(by), form: None, n: Amount::of(least) }],
            asks: vec![ask(
                Some(self.pool),
                &self.program,
                &Wish::Swap { side: 0, least: 0, payee: who(by), brings },
                &[(silver(), Some(who(by)))],
            )],
            ..deal(by, once)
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
    let leave = Deal {
        rows: vec![free(who(ALICE), m.share), free(m.pool, gold()), free(m.pool, silver())],
        takes: vec![take(who(ALICE), 0, 100_000, Goes::Supply { unit: None, resource_id: m.share })],
        asks: vec![ask(
            Some(m.pool),
            &m.program,
            &Wish::Leave { payee: who(ALICE), shares: 100_000, ticket: None },
            &[(gold(), Some(who(ALICE))), (silver(), Some(who(ALICE)))],
        )],
        ..deal(ALICE, 6)
    };
    assert_eq!(l.code(ALICE, leave), "accepted");
    assert_eq!((l.has(m.pool, gold()), l.has(m.pool, silver()), l.has(who(ALICE), m.share)), (0, 0, 0));
    assert_eq!(
        (l.has(who(ALICE), gold()) + l.has(who(BOB), gold()), l.has(who(ALICE), silver()) + l.has(who(BOB), silver())),
        (2_000_000, 2_000_000)
    );
}

/// A contract reads its own topic state directly (Spec 07 §7.2), so nobody can fool a pool into opening twice.
#[test]
fn nobody_opens_a_pool_twice() {
    let (mut l, m) = market();
    let shares = defined(4, m.pool, MintedBy::Issuer);
    let share = shares.id();
    let again = ask(
        Some(m.pool),
        &m.program,
        &Wish::Open { payee: who(BOB), share, of: vec![gold(), silver()], limit: None, puts: vec![1, 1] },
        &[(share, Some(who(BOB)))],
    );
    let open = Deal {
        definitions: vec![shares],
        rows: vec![free(who(BOB), gold()), free(who(BOB), silver()), Source::Supply { unit: None, resource_id: share }],
        takes: vec![take(who(BOB), 0, 1, Goes::One { id: m.pool }), take(who(BOB), 1, 1, Goes::One { id: m.pool })],
        asks: vec![again],
        ..deal(BOB, 7)
    };
    assert_eq!(l.code(BOB, open), "no:2");
}

#[test]
fn what_a_program_cannot_do() {
    let (mut l, m) = market();
    let swap = |change: &dyn Fn(&mut Deal)| {
        let mut b = m.swap(BOB, 9, 1_000, 400);
        change(&mut b);
        b
    };
    let cases: Vec<(Deal, &str)> = vec![
        // The program's own no, with its number (Spec 03 §2.2: `no:<number>`)
        (swap(&|b| b.asks[0].input = encode(&Wish::Swap { side: 0, least: 494, payee: who(BOB), brings: 1_000 }).into()), "no:4"),
        // It wants more than comes
        (swap(&|b| b.asks[0].input = encode(&Wish::Swap { side: 0, least: 0, payee: who(BOB), brings: 1_001 }).into()), "row:underpaid"),
        (swap(&|b| b.asks[0].pays.clear()), "ask:beyond"),
        (swap(&|b| b.asks[0].program = [7; 32]), "program:other"),
        (swap(&|b| b.asks.push(Ask { thing: Some(who(ALICE)), ..b.asks[0].clone() })), "program:other"),
        (swap(&|b| b.asks.push(b.asks[0].clone())), "ask:malformed"),
        (swap(&|b| b.asks[0].reads.push(StateKey { at: m.pool, key: bytes(b"x") })), "ask:malformed"),
        (swap(&|b| b.asks[0].reads.push(StateKey { at: who(ALICE), key: bytes(&[]) })), "ask:malformed"),
        (swap(&|b| b.asks[0].lays = 17), "ask:malformed"),
        // Nobody says it for the pool
        (swap(&|b| b.asks.clear()), "intent:no_say"),
        (swap(&|b| b.asks[0].thing = Some(who(ALICE))), "intent:no_say"),
        (swap(&|b| b.takes.push(take(m.pool, 1, 400, Goes::One { id: who(BOB) }))), "row:not_signed"),
        // A pool takes nobody's mark
        (swap(&|b| b.once.at = m.pool), "once:not_by_its_account"),
        (swap(&|_| ()), "accepted"),
    ];
    let at = l.clone();
    for (i, (body, code)) in cases.into_iter().enumerate() {
        l = at.clone();
        assert_eq!(l.code(BOB, body), code, "case {i}");
    }
}

/// Terms by which a row may be taken by anybody from its owner, for nothing.
fn open_to_all(asset: Id) -> Laid {
    Laid {
        form: None,
        lanes: None,
        terms: Terms { by: None, of: asset, per: None, from: 0, only: None, bound: false, least: Amount::ZERO, until: Until::Day { day: 90 } },
        standing: None,
    }
}

/// A program that answers what it is told to, whoever asks and whatever that does to it.
#[test]
fn whatever_a_program_answers_it_gives_away_only_its_own() {
    let program = module("obedient");
    let mut l = Ledger::new(std::slice::from_ref(&program));
    let own_hash = NOTHING_TOLD;
    let say = |s: Word| says(&s);
    let yes = |gives: Vec<Gives>| Word { gives, keeps: vec![], wants: vec![], agrees: Agrees::No {}, relies: vec![] };
    let asks = |thing: Option<Id>, s: Word, pays: &[(Id, Option<Id>)]| {
        let mut x = ask(thing, &program, &0u64, pays);
        x.input = say(s);
        vec![x]
    };
    let begin = Deal { asks: asks(None, yes(vec![]), &[]), ..deal(ALICE, 1) };
    let thing = thing_id(&begin.tx_id(&own_hash), 0);
    assert_eq!(l.code(ALICE, begin), "accepted");
    let fill = Deal {
        rows: vec![free(who(ALICE), gold())],
        takes: vec![take(who(ALICE), 0, 500, Goes::One { id: thing })],
        ..deal(ALICE, 2)
    };
    assert_eq!(l.code(ALICE, fill), "accepted");
    let at = l.clone();
    let gives = |row: u32, n: u64, laid| Gives { to: Goes::One { id: who(BOB) }, row, laid, owed: false, amount: Amount::of(n) };
    let rows = vec![free(thing, gold()), free(who(ALICE), gold()), Source::Supply { unit: None, resource_id: gold() }];
    let mut check = |rows: Vec<Source>, s: Word, change: &dyn Fn(&mut Deal), code: &str| {
        l = at.clone();
        let mut body = Deal { rows, asks: asks(Some(thing), s, &[(gold(), Some(who(BOB)))]), ..deal(BOB, 3) };
        change(&mut body);
        if body.rows.contains(&free(who(ALICE), gold())) {
            body.signers = vec![who(ALICE), who(BOB)];
            body.signers.sort();
        }
        let tx = body.tx_id(&own_hash);
        assert_eq!(l.step_by(&[BOB, ALICE], body), code);
        (
            l.has(thing, gold()),
            l.has(who(ALICE), gold()),
            l.has(who(BOB), gold()),
            l.row(Topic::Row(row_id(&tx, 32)), Table::Rows, &[]).is_some(),
        )
    };
    let nothing = |_: &mut Deal| {};
    let same = (500, 999_500, 1_000_000, false);
    assert_eq!(check(rows[..2].to_vec(), yes(vec![gives(0, 500, None)]), &nothing, "accepted"), (0, 999_500, 1_000_500, false));
    // More than it has, somebody else's, an asset that isn't its own, somebody the entry didn't name, a row the entry didn't name
    assert_eq!(check(rows[..2].to_vec(), yes(vec![gives(0, 300, None), gives(0, 201, None)]), &nothing, "row:too_little"), same);
    assert_eq!(check(rows[..2].to_vec(), yes(vec![gives(1, 1, None)]), &nothing, "row:not_allowed"), same);
    assert_eq!(check(rows[..2].to_vec(), yes(vec![gives(2, 1, None)]), &nothing, "ask:beyond"), same);
    assert_eq!(check(rows[..2].to_vec(), yes(vec![gives(0, 1, None)]), &|b| b.asks[0].pays[0].to = Some(who(ALICE)), "ask:beyond"), same);
    // What it lays has to be named too
    let laid = || yes(vec![gives(0, 5, Some(open_to_all(gold())))]);
    assert_eq!(check(rows[..1].to_vec(), laid(), &nothing, "ask:beyond"), same);
    assert_eq!(check(rows[..1].to_vec(), laid(), &|b| b.asks[0].lays = 1, "accepted"), (495, 999_500, 1_000_000, true));
    // The mark lies with it only if it says so
    let takes_it = |once| Word { agrees: if once { Agrees::Deal {} } else { Agrees::No {} }, ..yes(vec![]) };
    assert_eq!(check(vec![], takes_it(false), &|b| b.once.at = thing, "once:not_by_its_account"), same);
    assert_eq!(check(vec![], takes_it(true), &|b| b.once.at = thing, "accepted"), same);
}
