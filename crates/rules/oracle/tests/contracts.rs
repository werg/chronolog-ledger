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

/// What a pool begins with: who may open it.
fn begins_pool(program: &Bytes, owner: u8) -> Ask {
    let mut first = Vec::new();
    first.push(0xa1);
    write_text(&mut first, "owner");
    who(owner).write(&mut first);
    Ask { fuel: 500, ..begins(program, 1, first, &[]) }
}

fn market() -> (Ledger, Market) {
    let program = module("market");
    let mut l = Ledger::new(std::slice::from_ref(&program));
    // The pool has its id before it begins, so its shares can be defined with it as their issuer in the entry that opens it
    let mut opening = begins_pool(&program, ALICE);
    let pool = opening.at;
    let shares = defined(3, pool, MintedBy::Issuer);
    let share = shares.id();
    let open = Wish::Open { payee: who(ALICE), share, of: vec![gold(), silver()], limit: None, puts: vec![100_000, 50_000] };
    opening.input = Some(encode(&open).into());
    opening.pays = vec![Pays { of: share, to: Some(who(ALICE)) }];
    let open_deal = Deal {
        definitions: vec![shares],
        rows: vec![free(who(ALICE), gold()), free(who(ALICE), silver()), Source::Supply { unit: None, resource_id: share }],
        takes: vec![take(who(ALICE), 0, 100_000, Goes::One { id: pool }), take(who(ALICE), 1, 50_000, Goes::One { id: pool })],
        asks: vec![opening],
        ..deal(ALICE, 2)
    };
    assert_eq!(l.code(ALICE, open_deal), "accepted");
    (l, Market { program, pool, share })
}

/// What the plan calls done before an account begins: it is paid, it issues an asset and it is named. And nobody but whom its id stands for opens it.
#[test]
fn money_lies_at_a_pool_before_it_begins_and_only_its_owner_opens_it() {
    let program = module("market");
    let mut l = Ledger::new(std::slice::from_ref(&program));
    let pool = begins_pool(&program, ALICE).at;
    let coin = defined(9, pool, MintedBy::Issuer);
    let paid = Deal { rows: vec![free(who(ALICE), gold())], takes: vec![take(who(ALICE), 0, 10, Goes::One { id: pool })], ..deal(ALICE, 1) };
    assert_eq!(l.code(ALICE, paid), "accepted");
    assert_eq!(l.has(pool, gold()), 10);
    // Named as the issuer of an asset, which it says nothing about until it is asked
    let named = Deal { definitions: vec![coin], rows: vec![free(who(ALICE), gold())], takes: vec![take(who(ALICE), 0, 1, Goes::One { id: pool })], ..deal(ALICE, 2) };
    assert_eq!(l.code(ALICE, named), "resource:issuer_unsigned");
    // Somebody else may begin it, and can't open it
    let mut opening = begins_pool(&program, ALICE);
    let shares = defined(3, pool, MintedBy::Issuer);
    let share = shares.id();
    opening.input = Some(encode(&Wish::Open { payee: who(BOB), share, of: vec![gold(), silver()], limit: None, puts: vec![1, 1] }).into());
    opening.pays = vec![Pays { of: share, to: Some(who(BOB)) }];
    let theirs = Deal {
        definitions: vec![shares],
        rows: vec![free(who(BOB), gold()), free(who(BOB), silver()), Source::Supply { unit: None, resource_id: share }],
        takes: vec![take(who(BOB), 0, 1, Goes::One { id: pool }), take(who(BOB), 1, 1, Goes::One { id: pool })],
        asks: vec![opening],
        ..deal(BOB, 3)
    };
    assert_eq!(l.code(BOB, theirs), "no:6");
    // Whoever's id it is not, can't be asked to begin
    let mut wrong = begins_pool(&program, BOB);
    wrong.at = pool;
    assert_eq!(l.code(ALICE, Deal { asks: vec![wrong], ..deal(ALICE, 4) }), "ask:malformed");
}

impl Market {
    fn swap(&self, by: u8, once: u8, brings: u64, least: u64) -> Deal {
        Deal {
            rows: vec![free(who(by), gold()), free(self.pool, silver())],
            takes: vec![take(who(by), 0, brings, Goes::One { id: self.pool })],
            wants: vec![Want { of: silver(), to: who(by), form: None, n: Amount::of(least) }],
            asks: vec![ask(
                self.pool,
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
            m.pool,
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
        m.pool,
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
        (swap(&|b| b.asks[0].input = Some(encode(&Wish::Swap { side: 0, least: 494, payee: who(BOB), brings: 1_000 }).into())), "no:4"),
        // It wants more than comes
        (swap(&|b| b.asks[0].input = Some(encode(&Wish::Swap { side: 0, least: 0, payee: who(BOB), brings: 1_001 }).into())), "row:underpaid"),
        (swap(&|b| b.asks[0].pays.clear()), "ask:beyond"),
        (swap(&|b| b.asks[0].program = [7; 32]), "program:other"),
        (swap(&|b| b.asks.push(Ask { at: who(ALICE), ..b.asks[0].clone() })), "program:other"),
        (swap(&|b| b.asks.push(b.asks[0].clone())), "ask:malformed"),
        (swap(&|b| b.asks[0].reads.push(StateKey { at: m.pool, key: bytes(b"x") })), "ask:malformed"),
        (swap(&|b| b.asks[0].reads.push(StateKey { at: who(ALICE), key: bytes(&[]) })), "ask:malformed"),
        (swap(&|b| b.asks[0].lays = 17), "ask:malformed"),
        // Something is wanted of it, or it begins
        (swap(&|b| b.asks[0].input = None), "ask:malformed"),
        // Nobody says it for the pool
        (swap(&|b| b.asks.clear()), "intent:no_say"),
        (swap(&|b| b.asks[0].at = who(ALICE)), "intent:no_say"),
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
    let say = |s: Word| says(&s);
    let yes = |gives: Vec<Gives>| Word { gives, keeps: vec![], wants: vec![], agrees: Agrees::No {}, relies: vec![] };
    let thing = begins(&program, 1, say(yes(vec![])), &[]).at;
    let asks = |at: Id, s: Word, pays: &[(Id, Option<Id>)]| {
        let mut x = ask(at, &program, &0u64, pays);
        x.input = Some(say(s));
        vec![x]
    };
    let begin = Deal { asks: vec![begins(&program, 1, say(yes(vec![])), &[])], ..deal(ALICE, 1) };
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
        let mut body = Deal { rows, asks: asks(thing, s, &[(gold(), Some(who(BOB)))]), ..deal(BOB, 3) };
        change(&mut body);
        if body.rows.contains(&free(who(ALICE), gold())) {
            body.signers = vec![who(ALICE), who(BOB)];
            body.signers.sort();
        }
        let tx = body.tx_id(&NOTHING_TOLD);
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
