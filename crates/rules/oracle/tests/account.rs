//! `crates/contracts/account` (several signers with a threshold, nested accounts, rights,
//! delegation/revocation, escrow, lost device & helpers, offline approval statements, on-account
//! words, asset-keyed offices, and rights to make more of an asset).
mod common;
use common::*;

use contract::account::{Group, Member, NewRight, OpenBody, Opening, Period, Rules, Terms, Wish};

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
    let terms = Terms { of: gold(), to: None, once: None, depth: 0, mints: false, total: None, buys: true, from_ms: 0, holder: Some(who(holder)), period: None, until_ms: None };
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
        let pays: Vec<(Id, Option<Id>)> = pays.iter().map(|to| (gold(), Some(*to))).collect();
        Ask { fuel: 500, ..ask(at, &self.program, wish, &pays) }
    }
    /// An account with 1,000 gold from Alice.
    fn begin(&mut self, rules: Rules, rights: Vec<NewRight>) -> Id {
        let opening = encode(&Opening { notes: vec![], rules, rights });
        let ask = Ask { fuel: 500, ..begins(&self.program, self.once + 1, opening, &[]) };
        let id = ask.at;
        let body = Deal { rows: vec![free(who(ALICE), gold())], takes: vec![take(who(ALICE), 0, 1_000, Goes::One { id })], asks: vec![ask], ..self.plan(&[ALICE]) };
        assert_eq!(self.l.step_by(&[ALICE], body), "accepted");
        id
    }
    fn wish(&mut self, by: &[u8], at: Id, wish: &Wish) -> String {
        let body = Deal { asks: vec![self.ask(at, wish, &[])], ..self.plan(by) };
        self.l.step_by(by, body)
    }
    fn paying(&mut self, by: &[u8], at: Id, wish: &Wish, to: Id) -> String {
        let body = Deal { rows: vec![free(at, gold())], asks: vec![self.ask(at, wish, &[to])], ..self.plan(by) };
        self.l.step_by(by, body)
    }
    fn pay(&mut self, by: &[u8], at: Id, n: u64, to: Id) -> String {
        self.paying(by, at, &act(vec![gives(n, to)]), to)
    }
    fn take(&mut self, by: u8, at: Id, right_id: u8, n: u64, to: Id) -> String {
        self.paying(&[by], at, &Wish::Take { uses: Amount::ZERO, of: gold(), gives: vec![gives(n, to)], right: [right_id; 32] }, to)
    }
}
fn gives(n: u64, to: Id) -> Gives {
    Gives { to: Goes::One { id: to }, row: 0, laid: None, owed: false, amount: Amount::of(n) }
}
/// The whole plan, as its members leave their word for it.
fn open(plan: &Deal) -> Rc<[u8]> {
    encode(&OpenBody { own: encode(&Own::default()).into(), plan: encode(&plan.plan()).into() }).into()
}
fn act(gives: Vec<Gives>) -> Wish {
    Wish::Act { word: None, gives, notes: vec![], wants: vec![], rights: vec![], ends: vec![] }
}
const NOT_DECIDED: &str = "no:3";
const NOT_YET: &str = "no:4";
const TOO_MUCH: &str = "no:5";
const NO_RIGHT: &str = "no:6";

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
        assert_eq!(a.wish(&[ALICE, BOB], board, &Wish::Change { rules: bad, ends: vec![] }), "no:2");
    }
}

#[test]
fn an_account_is_a_member_of_another() {
    let mut a = Accounts::new();
    let person = a.begin(rules(1, &[BOB]), vec![]);
    let firm = a.begin(Rules { own: group(1, &[person]), wait_ms: 0, helpers: None }, vec![]);
    let both = |a: &mut Accounts, by: u8, first: Id, second: Id| {
        let asks = vec![a.ask(first, &act(vec![]), &[]), a.ask(second, &act(vec![gives(5, who(by))]), &[who(by)])];
        let body = Deal { rows: vec![free(second, gold())], asks, ..a.plan(&[by]) };
        a.l.step_by(&[by], body)
    };
    assert_eq!(a.pay(&[BOB], firm, 5, who(BOB)), NOT_DECIDED);
    assert_eq!(both(&mut a, BOB, person, firm), "accepted");
    assert_eq!(both(&mut a, DAN, person, firm), NOT_DECIDED);
    let each = Rules { own: group(1, &[who(BOB), firm]), wait_ms: 0, helpers: None };
    assert_eq!(a.wish(&[BOB], person, &Wish::Change { rules: each, ends: vec![] }), "accepted");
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
    assert_eq!(a.wish(&[BOB], me, &Wish::Change { rules: two(&[BOB]), ends: vec![] }), NOT_DECIDED);
    assert_eq!(a.wish(&[BOB], me, &propose(&[BOB])), "accepted");
    assert_eq!(a.wish(&[BOB], me, &Wish::Finish {}), NOT_YET);
    assert_eq!(a.wish(&[DAN], me, &Wish::Stop {}), NOT_DECIDED);
    assert_eq!(a.wish(&[ALICE], me, &Wish::Stop {}), "accepted");
    a.l.now += 4 * DAY;
    assert_eq!(a.wish(&[BOB], me, &Wish::Finish {}), NOT_YET);
    assert_eq!(a.wish(&[ALICE, CAROL], me, &Wish::Change { rules: two(&[ALICE]), ends: vec![] }), "accepted");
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
        rows: vec![free(board, gold())],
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
        rows: vec![free(board, gold())],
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

    // Removed member's word no longer counts
    let plan4 = paying(&mut a, 4, 40);
    assert_eq!(say(&mut a, &[CAROL], 4, &plan4, 5), "accepted");
    assert_eq!(a.wish(&[ALICE, BOB], board, &Wish::Change { rules: rules(2, &[ALICE, BOB]), ends: vec![] }), "accepted");
    assert_eq!(enter(&mut a, ALICE, &plan4), NOT_DECIDED);
}

#[test]
fn a_word_in_an_account_is_not_the_accounts_word() {
    let mut a = Accounts::new();
    let couple = a.begin(rules(2, &[ALICE, BOB]), vec![]);
    let firm = a.begin(Rules { own: group(1, &[couple]), wait_ms: 0, helpers: None }, vec![]);
    let plan = a.plan(&[ALICE]);
    let say = Wish::Say { plan: open(&plan), word: [1; 32], until_ms: a.l.now + DAY };
    let asks = vec![a.ask(couple, &say, &[]), a.ask(firm, &act(vec![gives(5, who(ALICE))]), &[who(ALICE)])];
    let body = Deal { rows: vec![free(firm, gold())], asks, ..a.plan(&[ALICE]) };
    // The firm would rest on the couple, which only kept a word and agrees to nothing
    assert_eq!(a.l.step_by(&[ALICE], body), "word:not_agreed");
}

#[test]
fn whoever_has_the_key_decides() {
    let mut a = Accounts::new();
    let office = a.begin(Rules { own: group(1, &[silver()]), wait_ms: 0, helpers: None }, vec![]);
    let mut with = |by: u8, n: Option<u64>, of: Id| {
        let mut body = Deal { rows: vec![free(office, gold())], asks: vec![a.ask(office, &act(vec![gives(5, who(by))]), &[who(by)])], ..a.plan(&[by]) };
        if let Some(n) = n {
            body.rows.push(free(who(by), of));
            body.takes = vec![take(who(by), 1, n, Goes::One { id: who(by) })];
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
    let give = |a: &mut Accounts, by: u8, wish: Wish, row: Source, to: Id, definitions: Vec<Definition>| {
        let ask = Ask { pays: vec![Pays { of, to: Some(to) }], ..a.ask(bank, &wish, &[]) };
        let body = Deal { rows: vec![row], asks: vec![ask], definitions, ..a.plan(&[by]) };
        a.l.code(by, body)
    };
    let terms = |mints: bool| Terms { of, mints, total: Some(Amount::of(100)), ..right(1, BOB).terms };
    let rights = vec![NewRight { id: [1; 32], terms: terms(true) }, NewRight { id: [2; 32], terms: terms(false) }];
    let begin = Wish::Act { word: None, gives: vec![gives(50, bank)], notes: vec![], wants: vec![], rights, ends: vec![] };
    assert_eq!(give(&mut a, ALICE, begin, made.clone(), bank, vec![coin]), "accepted");
    let mut takes = |by: u8, n: u64, right_id: u8, row: Source| give(&mut a, by, Wish::Take { uses: Amount::ZERO, of, gives: vec![gives(n, who(BOB))], right: [right_id; 32] }, row, who(BOB), vec![]);
    assert_eq!(takes(ALICE, 1, 1, made.clone()), NOT_DECIDED);
    assert_eq!(takes(BOB, 1, 2, made.clone()), NO_RIGHT);
    assert_eq!(takes(BOB, 1, 1, free(bank, of)), NO_RIGHT);
    assert_eq!(takes(BOB, 101, 1, made.clone()), TOO_MUCH);
    assert_eq!(takes(BOB, 100, 1, made.clone()), "accepted");
    assert_eq!(takes(BOB, 1, 1, made), TOO_MUCH);
    assert_eq!(takes(BOB, 30, 2, free(bank, of)), "accepted");
    assert_eq!((a.l.has(bank, of), a.l.has(who(BOB), of)), (20, 130));
}
