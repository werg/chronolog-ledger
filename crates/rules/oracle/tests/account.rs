//! `crates/contracts/account` (several signers with a threshold, nested accounts, rights,
//! delegation/revocation, escrow, lost device & helpers, offline approval statements, on-account
//! words, asset-keyed offices, and rights to make more of an asset).
mod common;
use common::*;

use contract::account::{Group, Member, NewRight, Note, OpenBody, Opening, Period, Rules, Terms, Wish};

const CAROL: u8 = 3;
const DAN: u8 = 4;
const DAY: u64 = 86_400_000;
fn group(threshold: u64, who: &[Id]) -> Group {
    Group { members: who.iter().map(|w| Member { who: *w, weight: 1 }).collect(), threshold }
}
fn rules(threshold: u64, members: &[u8]) -> Rules {
    Rules { own: group(threshold, &members.iter().map(|n| who(*n)).collect::<Vec<_>>()), wait_ms: 0, helpers: None }
}
fn right(n: u8, holder: u8) -> NewRight {
    let terms = Terms { of: gold(), to: None, once: None, depth: 0, holds: None, mints: false, total: None, buys: true, from_ms: 0, holder: Some(who(holder)), period: None, until_ms: None };
    NewRight { id: [n; 32], terms }
}

struct Accounts {
    l: Ledger,
    program: Bytes,
    once: u8,
}
impl Accounts {
    fn new() -> Self {
        let program = module("account");
        Self { l: Ledger::new(std::slice::from_ref(&program)), program, once: 0 }
    }
    fn plan(&mut self, by: &[u8]) -> Deal {
        self.once += 1;
        let mut signers: Vec<Id> = by.iter().map(|n| who(*n)).collect();
        signers.sort();
        Deal { signers, ..deal(by[0], self.once) }
    }
    fn ask(&self, at: Id, wish: &Wish, pays: &[Id]) -> Ask {
        let pays: Vec<(Id, Id)> = pays.iter().map(|to| (gold(), *to)).collect();
        Ask { fuel: 5_000, ..ask(at, &self.program, wish, &pays) }
    }
    /// An account with 1,000 gold from Alice.
    fn begin(&mut self, rules: Rules, rights: Vec<NewRight>) -> Id {
        let opening = encode(&Opening { notes: vec![], rules, rights });
        let ask = Ask { fuel: 5_000, ..begins(&self.program, self.once + 1, opening, &[]) };
        let id = ask.at;
        let body = Deal { from: vec![free(who(ALICE), gold())], gives: vec![give(0, 1_000, to(id))], asks: vec![ask], ..self.plan(&[ALICE]) };
        assert_eq!(self.l.step_by(&[ALICE], body), "accepted");
        id
    }
    fn wish(&mut self, by: &[u8], at: Id, wish: &Wish) -> String {
        let body = Deal { asks: vec![self.ask(at, wish, &[])], ..self.plan(by) };
        self.l.step_by(by, body)
    }
    fn paying(&mut self, by: &[u8], at: Id, wish: &Wish, to: Id) -> String {
        let body = Deal { from: vec![free(at, gold())], asks: vec![self.ask(at, wish, &[to])], ..self.plan(by) };
        self.l.step_by(by, body)
    }
    fn pay(&mut self, by: &[u8], at: Id, n: u64, to: Id) -> String {
        self.paying(by, at, &act(vec![gives(n, to)]), to)
    }
    fn take(&mut self, by: u8, at: Id, right_id: u8, n: u64, to: Id) -> String {
        self.paying(&[by], at, &Wish::Take { uses: Amount::ZERO, of: gold(), gives: vec![gives(n, to)], right: [right_id; 32] }, to)
    }
}
/// What an account gives of the first of the places that the deal gives from.
fn gives(n: u64, whom: Id) -> Give {
    give(0, n, to(whom))
}
/// The whole plan, as its members leave their word for it.
fn open(plan: &Deal) -> Rc<[u8]> {
    encode(&OpenBody { own: encode(&Own::default()).into(), plan: encode(&plan.plan()).into() }).into()
}
fn act(gives: Vec<Give>) -> Wish {
    Wish::Act { word: None, gives, notes: vec![], wants: vec![], rights: vec![], ends: vec![] }
}
const NOT_DECIDED: &str = "no:3";
const NOT_YET: &str = "no:4";
const TOO_MUCH: &str = "no:5";
const NO_RIGHT: &str = "no:6";
const THERE_ALREADY: &str = "no:7";

#[test]
fn as_many_as_it_takes_decide() {
    let mut a = Accounts::new();
    let board = a.begin(rules(2, &[ALICE, BOB, CAROL]), vec![]);
    assert_eq!(a.pay(&[ALICE], board, 10, who(DAN)), NOT_DECIDED);
    assert_eq!(a.pay(&[ALICE, DAN], board, 10, who(DAN)), NOT_DECIDED);
    assert_eq!(a.pay(&[CAROL, BOB], board, 10, who(DAN)), "accepted");
    assert_eq!((a.l.has(board, gold()), a.l.has(who(DAN), gold())), (990, 10));
    // Can't be begun again: the board began with the first entry, under the salt 1
    let again = Opening { notes: vec![], rules: rules(2, &[ALICE, BOB, CAROL]), rights: vec![] };
    let again = Ask { fuel: 500, ..begins(&a.program, 1, encode(&again), &[]) };
    assert_eq!(again.at, board);
    let again = Deal { asks: vec![again], ..a.plan(&[ALICE]) };
    assert_eq!(a.l.step_by(&[ALICE], again), "program:begun");
    // Nobody makes one that can never decide, or counts somebody twice
    for bad in [rules(3, &[ALICE, BOB]), rules(0, &[ALICE]), rules(1, &[]), rules(2, &[ALICE, ALICE])] {
        assert_eq!(a.wish(&[ALICE, BOB], board, &Wish::Change { word: None, rules: bad, ends: vec![] }), "no:2");
    }
}

#[test]
fn an_account_is_a_member_of_another() {
    let mut a = Accounts::new();
    let person = a.begin(rules(1, &[BOB]), vec![]);
    let firm = a.begin(Rules { own: group(1, &[person]), wait_ms: 0, helpers: None }, vec![]);
    let both = |a: &mut Accounts, by: u8, first: Id, second: Id| {
        let asks = vec![a.ask(first, &act(vec![]), &[]), a.ask(second, &act(vec![gives(5, who(by))]), &[who(by)])];
        let body = Deal { from: vec![free(second, gold())], asks, ..a.plan(&[by]) };
        a.l.step_by(&[by], body)
    };
    assert_eq!(a.pay(&[BOB], firm, 5, who(BOB)), NOT_DECIDED);
    assert_eq!(both(&mut a, BOB, person, firm), "accepted");
    assert_eq!(both(&mut a, DAN, person, firm), NOT_DECIDED);
    let each = Rules { own: group(1, &[who(BOB), firm]), wait_ms: 0, helpers: None };
    assert_eq!(a.wish(&[BOB], person, &Wish::Change { word: None, rules: each, ends: vec![] }), "accepted");
    assert_eq!(both(&mut a, DAN, person, firm), NOT_DECIDED);
    assert_eq!(both(&mut a, DAN, firm, person), NOT_DECIDED);
}

#[test]
fn a_right_lets_its_holder_take_so_much_and_no_more() {
    let mut a = Accounts::new();
    let mut r = right(7, BOB);
    r.terms = Terms { to: Some(who(CAROL)), once: Some(Amount::of(60)), total: Some(Amount::of(200)), period: Some(Period { ms: DAY, amount: Amount::of(100) }), until_ms: Some(20 * DAY), ..r.terms };
    let home = a.begin(rules(1, &[ALICE]), vec![r]);
    a.l.now = 10 * DAY;
    assert_eq!(a.take(CAROL, home, 7, 10, who(CAROL)), NOT_DECIDED);
    assert_eq!(a.take(BOB, home, 7, 10, who(BOB)), NO_RIGHT);
    assert_eq!(a.take(BOB, home, 7, 61, who(CAROL)), TOO_MUCH);
    assert_eq!(a.take(BOB, home, 7, 60, who(CAROL)), "accepted");
    assert_eq!(a.take(BOB, home, 7, 41, who(CAROL)), TOO_MUCH);
    assert_eq!(a.take(BOB, home, 7, 40, who(CAROL)), "accepted");
    a.l.now = 11 * DAY;
    assert_eq!(a.take(BOB, home, 7, 60, who(CAROL)), "accepted");
    a.l.now = 12 * DAY;
    assert_eq!(a.take(BOB, home, 7, 41, who(CAROL)), TOO_MUCH);
    a.l.now = 20 * DAY;
    assert_eq!(a.take(BOB, home, 7, 1, who(CAROL)), NOT_YET);
    assert_eq!(a.l.has(home, gold()), 840);
}

#[test]
fn what_is_passed_on_counts_for_both_and_ends_with_it() {
    let mut a = Accounts::new();
    let mut r = right(7, BOB);
    r.terms = Terms { total: Some(Amount::of(100)), depth: 1, ..r.terms };
    let home = a.begin(rules(1, &[ALICE]), vec![r]);
    let pass = |a: &mut Accounts, by: u8, right: NewRight, of: u8| {
        let body = Deal { asks: vec![a.ask(home, &Wish::Pass { right, of: [of; 32] }, &[])], ..a.plan(&[by]) };
        a.l.step_by(&[by], body)
    };
    assert_eq!(pass(&mut a, DAN, right(8, CAROL), 7), NOT_DECIDED);
    assert_eq!(pass(&mut a, BOB, right(8, CAROL), 7), "accepted");
    assert_eq!(pass(&mut a, CAROL, right(9, DAN), 8), NO_RIGHT);
    assert_eq!(a.take(CAROL, home, 8, 70, who(CAROL)), "accepted");
    assert_eq!(a.take(BOB, home, 7, 31, who(BOB)), TOO_MUCH);
    assert_eq!(a.wish(&[ALICE], home, &Wish::Act { word: None, gives: vec![], notes: vec![], wants: vec![], rights: vec![], ends: vec![[7; 32]] }), "accepted");
    assert_eq!(a.take(CAROL, home, 8, 1, who(CAROL)), NO_RIGHT);
    assert_eq!(a.wish(&[ALICE], home, &Wish::Act { word: None, gives: vec![], notes: vec![], wants: vec![], rights: vec![right(7, BOB)], ends: vec![] }), "accepted");
    assert_eq!(a.take(CAROL, home, 8, 1, who(CAROL)), NO_RIGHT);
    assert_eq!(a.take(BOB, home, 7, 1, who(BOB)), "accepted");
}

#[test]
fn an_escrow_is_an_account_with_rights() {
    let only = |n: u8, holder: Option<u8>, to: u8, from_ms: u64, until_ms: Option<u64>| {
        let mut r = right(n, ALICE);
        r.terms = Terms { holder: holder.map(who), to: Some(who(to)), from_ms, until_ms, ..r.terms };
        r
    };
    let end = 9 * DAY;
    let rights = vec![only(1, Some(BOB), CAROL, 0, Some(end)), only(2, Some(DAN), CAROL, 0, Some(end)), only(3, Some(CAROL), BOB, 0, None), only(4, None, BOB, end, None)];
    let mut a = Accounts::new();
    let deal_acc = a.begin(rules(2, &[BOB, CAROL]), rights);
    assert_eq!(a.pay(&[BOB], deal_acc, 1_000, who(BOB)), NOT_DECIDED);
    assert_eq!(a.take(CAROL, deal_acc, 1, 1_000, who(CAROL)), NOT_DECIDED);
    assert_eq!(a.take(ALICE, deal_acc, 4, 1_000, who(BOB)), NOT_YET);
    assert_eq!(a.take(DAN, deal_acc, 2, 400, who(CAROL)), "accepted");
    assert_eq!(a.take(CAROL, deal_acc, 3, 100, who(BOB)), "accepted");
    a.l.now = end;
    assert_eq!(a.take(BOB, deal_acc, 1, 500, who(CAROL)), NOT_YET);
    assert_eq!(a.take(ALICE, deal_acc, 4, 500, who(BOB)), "accepted");
    assert_eq!(a.l.has(deal_acc, gold()), 0);
}

#[test]
fn a_person_loses_a_device() {
    let mut a = Accounts::new();
    let two = |own: &[u8]| Rules { helpers: Some(group(1, &[who(CAROL)])), wait_ms: 3 * DAY, ..rules(1, own) };
    let me = a.begin(two(&[ALICE, BOB]), vec![]);
    let propose = |own: &[u8]| Wish::Propose { rules: two(own) };
    assert_eq!(a.wish(&[BOB], me, &Wish::Change { word: None, rules: two(&[BOB]), ends: vec![] }), NOT_DECIDED);
    assert_eq!(a.wish(&[BOB], me, &propose(&[BOB])), "accepted");
    assert_eq!(a.wish(&[BOB], me, &Wish::Finish {}), NOT_YET);
    assert_eq!(a.wish(&[DAN], me, &Wish::Stop {}), NOT_DECIDED);
    assert_eq!(a.wish(&[ALICE], me, &Wish::Stop {}), "accepted");
    a.l.now += 4 * DAY;
    assert_eq!(a.wish(&[BOB], me, &Wish::Finish {}), NOT_YET);
    assert_eq!(a.wish(&[ALICE, CAROL], me, &Wish::Change { word: None, rules: two(&[ALICE]), ends: vec![] }), "accepted");
    assert_eq!(a.pay(&[BOB], me, 1, who(BOB)), NOT_DECIDED);
    assert_eq!(a.wish(&[ALICE], me, &Wish::Join { members: vec![Member { who: who(BOB), weight: 1 }] }), "accepted");
    assert_eq!(a.pay(&[BOB], me, 1, who(BOB)), "accepted");
    assert_eq!(a.wish(&[CAROL], me, &propose(&[DAN])), "accepted");
    a.l.now += 3 * DAY;
    assert_eq!(a.wish(&[DAN], me, &Wish::Finish {}), "accepted");
    assert_eq!((a.pay(&[ALICE], me, 1, who(ALICE)), a.pay(&[DAN], me, 1, who(DAN))), (NOT_DECIDED.into(), "accepted".into()));
}

record! { Approval { plan: Id = "plan", } }
#[test]
fn who_is_away_approves_of_one_plan() {
    let mut a = Accounts::new();
    let own_hash = NOTHING_TOLD;
    let board = a.begin(rules(2, &[ALICE, BOB]), vec![]);
    let paying = |a: &mut Accounts, n: u64| Deal {
        from: vec![free(board, gold())],
        asks: vec![a.ask(board, &act(vec![gives(n, who(DAN))]), &[who(DAN)])],
        ..a.plan(&[ALICE])
    };
    let approval = |body: &Deal, by: u8, name: &str| {
        let payload = Canonical::new(encode(&Approval { plan: body.plan_id(&own_hash) }).into()).unwrap();
        StatementCore { log_id: body.log_id, type_id: statement_type(name), payload, signers: vec![who(by)], domain_id: body.domain_id.clone() }
    };
    const APPROVAL: &str = "chronolog-ledger/account/approval/v1";
    let (small, large) = (paying(&mut a, 5), paying(&mut a, 500));
    assert_eq!(a.l.step_with(ALICE, large, approval(&small, BOB, APPROVAL), &[BOB]), NOT_DECIDED);
    let other = paying(&mut a, 5);
    assert_eq!(a.l.step_with(ALICE, other.clone(), approval(&other, DAN, APPROVAL), &[DAN]), NOT_DECIDED);
    let other = paying(&mut a, 5);
    assert_eq!(a.l.step_with(ALICE, other.clone(), approval(&other, BOB, "something else"), &[BOB]), NOT_DECIDED);
    assert_eq!(a.l.step_with(ALICE, small.clone(), approval(&small, BOB, APPROVAL), &[BOB]), "accepted");
    assert_eq!(a.l.has(who(DAN), gold()), 5);
}

#[test]
fn a_word_left_in_the_account_counts_for_one_plan() {
    let mut a = Accounts::new();
    let board = a.begin(rules(2, &[ALICE, BOB, CAROL]), vec![]);
    let paying = |a: &mut Accounts, once: u8, n: u64| Deal {
        from: vec![free(board, gold())],
        asks: vec![a.ask(board, &Wish::Act { word: Some([once; 32]), gives: vec![gives(n, who(DAN))], notes: vec![], wants: vec![], rights: vec![], ends: vec![] }, &[who(DAN)])],
        once: Once { at: board, id: deal(ALICE, once).once.id },
        ..a.plan(&[ALICE])
    };
    let say = |a: &mut Accounts, by: &[u8], word: u8, plan: &Deal, days: u64| {
        let until_ms = a.l.now + days * DAY;
        a.wish(by, board, &Wish::Say { plan: open(plan), word: [word; 32], until_ms })
    };
    let unsay = |a: &mut Accounts, by: u8, word: u8| a.wish(&[by], board, &Wish::Unsay { word: [word; 32] });
    let enter = |a: &mut Accounts, by: u8, plan: &Deal| {
        let mut d = plan.clone();
        d.signers = vec![who(by)];
        a.l.code(by, d)
    };

    let plan = paying(&mut a, 1, 10);
    assert_eq!(say(&mut a, &[ALICE], 1, &plan, 5), "accepted");
    assert_eq!(enter(&mut a, BOB, &plan), "accepted");
    assert_eq!(a.l.has(who(DAN), gold()), 10);

    // Retracted before use
    let plan2 = paying(&mut a, 2, 20);
    assert_eq!(say(&mut a, &[ALICE], 2, &plan2, 5), "accepted");
    assert_eq!(unsay(&mut a, ALICE, 2), "accepted");
    assert_eq!(enter(&mut a, BOB, &plan2), NOT_DECIDED);

    // Expired word
    let plan3 = paying(&mut a, 3, 30);
    assert_eq!(say(&mut a, &[ALICE], 3, &plan3, 1), "accepted");
    a.l.now += DAY;
    assert_eq!(say(&mut a, &[BOB], 3, &plan3, 0), "no:2");
    assert_eq!(enter(&mut a, BOB, &plan3), NOT_DECIDED);
    assert_eq!(unsay(&mut a, DAN, 3), NOT_DECIDED);
    assert_eq!(unsay(&mut a, BOB, 3), "accepted");
    assert_eq!(a.l.has(who(DAN), gold()), 10);

    // Any accepted Change drops every open word — even one agreed by a member who stays
    let plan4 = paying(&mut a, 4, 40);
    let plan5 = paying(&mut a, 5, 50);
    assert_eq!(say(&mut a, &[CAROL], 4, &plan4, 5), "accepted");
    assert_eq!(say(&mut a, &[ALICE], 5, &plan5, 5), "accepted");
    assert_eq!(a.wish(&[ALICE, BOB], board, &Wish::Change { word: None, rules: rules(2, &[ALICE, BOB]), ends: vec![] }), "accepted");
    assert_eq!(enter(&mut a, ALICE, &plan4), NOT_DECIDED);
    assert_eq!(enter(&mut a, BOB, &plan5), NOT_DECIDED);
    assert_eq!(a.l.row(Topic::State(board), Table::State, &[b"word/", &[4u8; 32][..]].concat()), None);
    assert_eq!(a.l.row(Topic::State(board), Table::State, &[b"word/", &[5u8; 32][..]].concat()), None);
}

#[test]
fn a_change_can_wait_for_words_and_drops_every_open_word_when_it_goes_in() {
    let mut a = Accounts::new();
    let board = a.begin(rules(3, &[ALICE, BOB, CAROL]), vec![right(7, DAN)]);
    let word_key = |w: u8| [b"word/", &[w; 32][..]].concat();
    let changing = |a: &mut Accounts, once: u8, word: Option<u8>, next: Rules, ends: Vec<Id>| Deal {
        asks: vec![a.ask(board, &Wish::Change { word: word.map(|w| [w; 32]), rules: next, ends }, &[])],
        once: Once { at: board, id: deal(ALICE, once).once.id },
        ..a.plan(&[ALICE])
    };
    let paying = |a: &mut Accounts, once: u8, n: u64| Deal {
        from: vec![free(board, gold())],
        asks: vec![a.ask(board, &Wish::Act { word: Some([once; 32]), gives: vec![gives(n, who(DAN))], notes: vec![], wants: vec![], rights: vec![], ends: vec![] }, &[who(DAN)])],
        once: Once { at: board, id: deal(ALICE, once).once.id },
        ..a.plan(&[ALICE])
    };
    let say = |a: &mut Accounts, by: &[u8], word: u8, plan: &Deal, until_ms: u64| {
        a.wish(by, board, &Wish::Say { plan: open(plan), word: [word; 32], until_ms })
    };
    let unsay = |a: &mut Accounts, by: u8, word: u8| a.wish(&[by], board, &Wish::Unsay { word: [word; 32] });
    let enter = |a: &mut Accounts, by: &[u8], plan: &Deal| {
        let mut d = plan.clone();
        let mut signers: Vec<Id> = by.iter().map(|n| who(*n)).collect();
        signers.sort();
        d.signers = signers;
        a.l.step_by(by, d)
    };

    // Open payment waiting under the old rules (agreed by ALICE and BOB, both staying)
    let until = a.l.now + 5 * DAY;
    let open_pay = paying(&mut a, 1, 25);
    assert_eq!(say(&mut a, &[ALICE, BOB], 1, &open_pay, until), "accepted");

    // Rotate 3-of-3 (ALICE, BOB, CAROL) -> 2-of-3 (ALICE, BOB, DAN) and revoke right 7
    let next = rules(2, &[ALICE, BOB, DAN]);
    let rotate = changing(&mut a, 2, Some(2), next.clone(), vec![[7; 32]]);
    let altered = changing(&mut a, 2, Some(2), rules(2, &[ALICE, BOB]), vec![]);
    let no_word = changing(&mut a, 2, None, next.clone(), vec![[7; 32]]);

    // Refusals first: stranger cannot say; partial voices cannot enter; mismatched until_ms or plan on same word is THERE_ALREADY; wrong plan or word: None refused; unsay withdraws
    assert_eq!(say(&mut a, &[DAN], 2, &rotate, until), NOT_DECIDED);
    assert_eq!(say(&mut a, &[ALICE], 2, &rotate, until), "accepted");
    assert_eq!(enter(&mut a, &[BOB], &rotate), NOT_DECIDED);
    assert_eq!(say(&mut a, &[BOB], 2, &rotate, until + 1), THERE_ALREADY);
    assert_eq!(say(&mut a, &[BOB], 2, &altered, until), THERE_ALREADY);
    assert_eq!(say(&mut a, &[BOB], 2, &rotate, until), "accepted");
    assert_eq!(enter(&mut a, &[DAN], &rotate), NOT_DECIDED);
    assert_eq!(enter(&mut a, &[CAROL], &altered), NOT_DECIDED);
    assert_eq!(enter(&mut a, &[CAROL], &no_word), NOT_DECIDED);
    assert_eq!(unsay(&mut a, BOB, 2), "accepted");
    assert_eq!(enter(&mut a, &[CAROL], &rotate), NOT_DECIDED);
    assert_eq!(say(&mut a, &[BOB], 2, &rotate, until), "accepted");

    // A refused Change (missing right in ends, or malformed rules) must NOT drop any open words
    let bad_revoke = changing(&mut a, 3, Some(3), next.clone(), vec![[99; 32]]);
    assert_eq!(say(&mut a, &[ALICE, BOB], 3, &bad_revoke, until), "accepted");
    assert_eq!(enter(&mut a, &[CAROL], &bad_revoke), NO_RIGHT);
    let bad_rules = changing(&mut a, 4, Some(4), rules(5, &[ALICE]), vec![]);
    assert_eq!(say(&mut a, &[ALICE, BOB], 4, &bad_rules, until), "accepted");
    assert_eq!(enter(&mut a, &[CAROL], &bad_rules), "no:2");
    for w in [1u8, 2, 3, 4] {
        assert!(a.l.row(Topic::State(board), Table::State, &word_key(w)).is_some());
    }

    // Expired word on Change is refused
    let exp = changing(&mut a, 5, Some(5), next.clone(), vec![]);
    let exp_until = a.l.now + DAY;
    assert_eq!(say(&mut a, &[ALICE, BOB], 5, &exp, exp_until), "accepted");
    a.l.now += DAY;
    assert_eq!(enter(&mut a, &[CAROL], &exp), NOT_DECIDED);

    // Accepted Change via say + goesIn installs new rules, revokes right 7, and drops EVERY open word
    assert_eq!(enter(&mut a, &[CAROL], &rotate), "accepted");
    assert_eq!(enter(&mut a, &[CAROL], &rotate), "once:done");
    for w in [1u8, 2, 3, 4, 5] {
        assert_eq!(a.l.row(Topic::State(board), Table::State, &word_key(w)), None);
    }
    // Old open payment agreed by staying members ALICE & BOB cannot go in under the new rules
    assert_eq!(enter(&mut a, &[DAN], &open_pay), NOT_DECIDED);
    assert_eq!(enter(&mut a, &[BOB], &open_pay), NOT_DECIDED);
    assert_eq!(unsay(&mut a, ALICE, 1), "no:2");
    // Revoked right 7 is gone, CAROL is out, DAN is in
    assert_eq!(a.take(DAN, board, 7, 1, who(DAN)), NO_RIGHT);
    assert_eq!(a.pay(&[ALICE, CAROL], board, 5, who(DAN)), NOT_DECIDED);
    assert_eq!(a.pay(&[ALICE, DAN], board, 5, who(DAN)), "accepted");

    // Timelocked account (`wait_ms > 0`): Change via word still enforces helpers, and Finish also drops open words
    let guarded_rules = |own: &[u8]| Rules { helpers: Some(group(1, &[who(CAROL)])), wait_ms: 3 * DAY, ..rules(2, own) };
    let guarded = a.begin(guarded_rules(&[ALICE, BOB]), vec![]);
    let g_until = a.l.now + 10 * DAY;
    let g_pay = Deal {
        from: vec![free(guarded, gold())],
        asks: vec![a.ask(guarded, &Wish::Act { word: Some([10; 32]), gives: vec![gives(10, who(DAN))], notes: vec![], wants: vec![], rights: vec![], ends: vec![] }, &[who(DAN)])],
        once: Once { at: guarded, id: deal(ALICE, 10).once.id },
        ..a.plan(&[ALICE])
    };
    assert_eq!(a.wish(&[ALICE], guarded, &Wish::Say { plan: open(&g_pay), word: [10; 32], until_ms: g_until }), "accepted");

    let g_change = Deal {
        asks: vec![a.ask(guarded, &Wish::Change { word: Some([11; 32]), rules: guarded_rules(&[ALICE, DAN]), ends: vec![] }, &[])],
        once: Once { at: guarded, id: deal(ALICE, 11).once.id },
        ..a.plan(&[ALICE])
    };
    // Own alone cannot bypass wait_ms via open word; helper alone cannot either
    assert_eq!(a.wish(&[ALICE], guarded, &Wish::Say { plan: open(&g_change), word: [11; 32], until_ms: g_until }), "accepted");
    assert_eq!(enter(&mut a, &[BOB], &g_change), NOT_DECIDED);
    assert_eq!(enter(&mut a, &[CAROL], &g_change), NOT_DECIDED);
    // Open words stayed intact after refusals
    assert!(a.l.row(Topic::State(guarded), Table::State, &word_key(10)).is_some());
    assert!(a.l.row(Topic::State(guarded), Table::State, &word_key(11)).is_some());
    // With helper saying + BOB entering, Change succeeds and drops both open words
    assert_eq!(a.wish(&[CAROL], guarded, &Wish::Say { plan: open(&g_change), word: [11; 32], until_ms: g_until }), "accepted");
    assert_eq!(enter(&mut a, &[BOB], &g_change), "accepted");
    assert_eq!(a.l.row(Topic::State(guarded), Table::State, &word_key(10)), None);
    assert_eq!(a.l.row(Topic::State(guarded), Table::State, &word_key(11)), None);

    // Delayed Propose + Finish also drops every open word when new rules take effect (even for a staying member)
    let g_pay2 = Deal {
        from: vec![free(guarded, gold())],
        asks: vec![a.ask(guarded, &Wish::Act { word: Some([12; 32]), gives: vec![gives(10, who(DAN))], notes: vec![], wants: vec![], rights: vec![], ends: vec![] }, &[who(DAN)])],
        once: Once { at: guarded, id: deal(ALICE, 12).once.id },
        ..a.plan(&[ALICE])
    };
    assert_eq!(a.wish(&[ALICE], guarded, &Wish::Say { plan: open(&g_pay2), word: [12; 32], until_ms: a.l.now + 10 * DAY }), "accepted");
    assert_eq!(a.wish(&[CAROL], guarded, &Wish::Propose { rules: guarded_rules(&[ALICE, BOB]) }), "accepted");
    a.l.now += 3 * DAY;
    assert_eq!(a.wish(&[DAN], guarded, &Wish::Finish {}), "accepted");
    assert_eq!(a.l.row(Topic::State(guarded), Table::State, &word_key(12)), None);
    assert_eq!(enter(&mut a, &[BOB], &g_pay2), NOT_DECIDED);
}

#[test]
fn large_open_plans_fit_and_bound_holds_with_all_voters() {
    let mut a = Accounts::new();
    // 32 own members + 32 distinct helpers = 64 voters (maximum `everybody(&rules)`)
    let own_ids: Vec<Id> = (1u8..=32).map(who).collect();
    let helper_ids: Vec<Id> = (33u8..=64).map(who).collect();
    let max_rules = Rules {
        own: group(2, &own_ids),
        wait_ms: 0,
        helpers: Some(group(1, &helper_ids)),
    };
    let board = a.begin(max_rules, vec![]);
    let enter = |a: &mut Accounts, by: u8, plan: &Deal| {
        let mut d = plan.clone();
        d.signers = vec![who(by)];
        a.l.code(by, d)
    };
    let note_deal = |a: &mut Accounts, once: u8, word: u8, key: &[u8], val: Vec<u8>| Deal {
        asks: vec![a.ask(board, &Wish::Act { word: Some([word; 32]), gives: vec![], notes: vec![Note { key: key.into(), value: Some(val.into()) }], wants: vec![], rights: vec![], ends: vec![] }, &[])],
        once: Once { at: board, id: deal(ALICE, once).once.id },
        ..a.plan(&[ALICE])
    };

    // Refusal first: OpenBody of MAX_PLAN + 1 (16,001 bytes) is refused by Wish::Say with MALFORMED (no:2)
    let probe = open(&note_deal(&mut a, 1, 1, b"note/big", vec![b'x'; 10_000]));
    let exact_val_len = 10_000 + (16_000 - probe.len());
    let at_max = note_deal(&mut a, 2, 2, b"note/big", vec![b'x'; exact_val_len]);
    let over_max = note_deal(&mut a, 3, 3, b"note/big", vec![b'x'; exact_val_len + 1]);
    let at_max_body = open(&at_max);
    let over_max_body = open(&over_max);
    assert_eq!(at_max_body.len(), 16_000);
    assert_eq!(over_max_body.len(), 16_001);
    let until = a.l.now + 5 * DAY;
    assert_eq!(a.wish(&[ALICE], board, &Wish::Say { plan: over_max_body, word: [3; 32], until_ms: until }), "no:2");

    // Exact MAX_PLAN (16,000 B) fits in OpenWord (<= MAX_VALUE_BYTES = 18,432 B) even when all 64 voters say
    for chunk in (1u8..=64).collect::<Vec<_>>().chunks(16) {
        assert_eq!(a.wish(chunk, board, &Wish::Say { plan: at_max_body.clone(), word: [2; 32], until_ms: until }), "accepted");
    }
    assert_eq!(enter(&mut a, BOB, &at_max), "accepted");
    assert_eq!(a.l.row(Topic::State(board), Table::State, b"note/big").map(<[u8]>::len), Some(exact_val_len));

    // 1. Plan with 16 gives (payAll to 16 distinct winners)
    let winners: Vec<Id> = (100u8..116).map(who).collect();
    let pay_gives: Vec<Give> = winners.iter().enumerate().map(|(i, w)| gives((i as u64) + 1, *w)).collect();
    let pay16 = Deal {
        from: vec![free(board, gold())],
        asks: vec![a.ask(board, &Wish::Act { word: Some([10; 32]), gives: pay_gives, notes: vec![], wants: vec![], rights: vec![], ends: vec![] }, &winners)],
        once: Once { at: board, id: deal(ALICE, 10).once.id },
        ..a.plan(&[ALICE])
    };
    let pay16_body = open(&pay16);
    assert!(pay16_body.len() > 1_536 && pay16_body.len() <= 16_000, "pay16 OpenBody len = {}", pay16_body.len());
    assert_eq!(a.wish(&[ALICE], board, &Wish::Say { plan: pay16_body, word: [10; 32], until_ms: until }), "accepted");
    assert_eq!(enter(&mut a, BOB, &pay16), "accepted");
    for (i, w) in winners.iter().enumerate() {
        assert_eq!(a.l.has(*w, gold()), (i as u128) + 1);
    }

    // 2. Operators note of 32 members with two keys each (including 64-byte credential IDs + P-256 COSE keys)
    let cred = "A".repeat(86);
    let cose = "B".repeat(103);
    let ops: Vec<String> = (0..32)
        .map(|i| format!(r#"["00000000-0000-4000-8000-{i:012}","operator-{i:02}-example-handle-name-padded",[["{cred}","{cose}"],["{cred}","{cose}"]]]"#))
        .collect();
    let ops_json = format!(r#"["operators","https://namlu.org",1000000,[{}]]"#, ops.join(","));
    let ops_deal = note_deal(&mut a, 11, 11, b"note/operators", ops_json.as_bytes().to_vec());
    let ops_body = open(&ops_deal);
    assert!(ops_body.len() > 12_000 && ops_body.len() <= 16_000, "ops OpenBody len = {}", ops_body.len());
    assert_eq!(a.wish(&[ALICE], board, &Wish::Say { plan: ops_body, word: [11; 32], until_ms: until }), "accepted");
    assert_eq!(enter(&mut a, BOB, &ops_deal), "accepted");
    assert_eq!(a.l.row(Topic::State(board), Table::State, b"note/operators"), Some(ops_json.as_bytes()));

    // 3. 2,000-character note (worst-case 4-byte UTF-8 = 8,000 bytes)
    let accept_json = format!(r#"["accept",0,"{}"]"#, "🌍".repeat(2_000));
    let accept_deal = note_deal(&mut a, 12, 12, b"note/accept", accept_json.as_bytes().to_vec());
    let accept_body = open(&accept_deal);
    assert!(accept_body.len() > 8_000 && accept_body.len() <= 16_000, "accept OpenBody len = {}", accept_body.len());
    assert_eq!(a.wish(&[ALICE], board, &Wish::Say { plan: accept_body, word: [12; 32], until_ms: until }), "accepted");
    assert_eq!(enter(&mut a, BOB, &accept_deal), "accepted");
    assert_eq!(a.l.row(Topic::State(board), Table::State, b"note/accept"), Some(accept_json.as_bytes()));
}

#[test]
fn a_word_in_an_account_is_not_the_accounts_word() {
    let mut a = Accounts::new();
    let couple = a.begin(rules(2, &[ALICE, BOB]), vec![]);
    let firm = a.begin(Rules { own: group(1, &[couple]), wait_ms: 0, helpers: None }, vec![]);
    let plan = a.plan(&[ALICE]);
    let say = Wish::Say { plan: open(&plan), word: [1; 32], until_ms: a.l.now + DAY };
    let asks = vec![a.ask(couple, &say, &[]), a.ask(firm, &act(vec![gives(5, who(ALICE))]), &[who(ALICE)])];
    let body = Deal { from: vec![free(firm, gold())], asks, ..a.plan(&[ALICE]) };
    // The firm would rest on the couple, which only kept a word and agrees to nothing
    assert_eq!(a.l.step_by(&[ALICE], body), "word:not_agreed");
}

#[test]
fn whoever_has_the_key_decides() {
    let mut a = Accounts::new();
    let office = a.begin(Rules { own: group(1, &[silver()]), wait_ms: 0, helpers: None }, vec![]);
    let mut with = |by: u8, n: Option<u64>, of: Id| {
        let mut body = Deal { from: vec![free(office, gold())], asks: vec![a.ask(office, &act(vec![gives(5, who(by))]), &[who(by)])], ..a.plan(&[by]) };
        if let Some(n) = n {
            body.from.push(free(who(by), of));
            body.gives = vec![give(1, n, to(who(by)))];
        }
        a.l.code(by, body)
    };
    assert_eq!(with(BOB, None, silver()), NOT_DECIDED);
    assert_eq!(with(BOB, Some(1), gold()), NOT_DECIDED);
    assert_ne!(with(BOB, Some(0), silver()), "accepted");
    assert_ne!(with(DAN, Some(1), silver()), "accepted");
    assert_eq!(with(BOB, Some(1), silver()), "accepted");
}

#[test]
fn a_right_to_make_some_of_an_asset() {
    let mut a = Accounts::new();
    let bank = a.begin(rules(1, &[ALICE]), vec![]);
    let coin = defined(7, bank, MintedBy::Issuer);
    let of = coin.id();
    let made = Source::Supply { unit: None, resource_id: of };
    let enter = |a: &mut Accounts, by: u8, wish: Wish, from: Source, whom: Id, definitions: Vec<Definition>| {
        let ask = Ask { pays: vec![Pays { of, to: whom }], ..a.ask(bank, &wish, &[]) };
        let body = Deal { from: vec![from], asks: vec![ask], definitions, ..a.plan(&[by]) };
        a.l.code(by, body)
    };
    let terms = |mints: bool| Terms { of, mints, total: Some(Amount::of(100)), ..right(1, BOB).terms };
    let rights = vec![NewRight { id: [1; 32], terms: terms(true) }, NewRight { id: [2; 32], terms: terms(false) }];
    let begin = Wish::Act { word: None, gives: vec![gives(50, bank)], notes: vec![], wants: vec![], rights, ends: vec![] };
    assert_eq!(enter(&mut a, ALICE, begin, made.clone(), bank, vec![coin]), "accepted");
    let mut takes = |by: u8, n: u64, right_id: u8, from: Source| enter(&mut a, by, Wish::Take { uses: Amount::ZERO, of, gives: vec![gives(n, who(BOB))], right: [right_id; 32] }, from, who(BOB), vec![]);
    assert_eq!(takes(ALICE, 1, 1, made.clone()), NOT_DECIDED);
    assert_eq!(takes(BOB, 1, 2, made.clone()), NO_RIGHT);
    assert_eq!(takes(BOB, 1, 1, free(bank, of)), NO_RIGHT);
    assert_eq!(takes(BOB, 101, 1, made.clone()), TOO_MUCH);
    assert_eq!(takes(BOB, 100, 1, made.clone()), "accepted");
    assert_eq!(takes(BOB, 1, 1, made), TOO_MUCH);
    assert_eq!(takes(BOB, 30, 2, free(bank, of)), "accepted");
    assert_eq!((a.l.has(bank, of), a.l.has(who(BOB), of)), (20, 130));
}
