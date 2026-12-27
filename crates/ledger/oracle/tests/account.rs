//! The account about which several decide (`crates/contracts/account`): who has a say, what a right lets its holder take, and how its rules change.
mod common;
use common::*;
use ledger::record;

record! { Member { who: Id = "who", weight: u64 = "weight", } }
record! { Group { members: Vec<Member> = "members", threshold: u64 = "threshold", } }
record! { Rules { own: Group = "own", wait_ms: u64 = "waitMs", helpers: Option<Group> = "helpers", } }
record! { Period { ms: u64 = "ms", amount: Amount = "amount", } }
record! { Terms {
    of: Id = "of", to: Option<Id> = "to", once: Option<Amount> = "once", depth: u32 = "depth", mints: bool = "mints", total: Option<Amount> = "total",
    from_ms: u64 = "fromMs", holder: Option<Id> = "holder", period: Option<Period> = "period", until_ms: Option<u64> = "untilMs",
} }
record! { NewRight { id: Id = "id", terms: Terms = "terms", } }
record! { Note { key: Bytes = "key", value: Option<Bytes> = "value", } }
choice! { Wish {
    Begin = "begin" { notes: Vec<Note> = "notes", rules: Rules = "rules", rights: Vec<NewRight> = "rights" },
    Act = "act" { gives: Vec<Gives> = "gives", notes: Vec<Note> = "notes", wants: Vec<ledger::ask::Gets> = "wants", rights: Vec<NewRight> = "rights", ends: Vec<Id> = "revokes" },
    Take = "take" { uses: Amount = "uses", of: Id = "asset", gives: Vec<Gives> = "gives", right: Id = "right" },
    Pass = "pass" { right: NewRight = "right", of: Id = "source" },
    End = "end" { by: Id = "above", id: Id = "right" },
    Join = "join" { members: Vec<Member> = "members" },
    Propose = "propose" { rules: Rules = "rules" },
    Stop = "stop" {},
    Finish = "finish" {},
    Say = "say" { plan: Bytes = "plan", word: Id = "word", until_ms: u64 = "untilMs" },
    Unsay = "unsay" { word: Id = "word" },
    Change = "change" { rules: Rules = "rules", becomes: Option<Id> = "becomes", ends: Vec<Id> = "revokes" },
} }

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
    let terms = Terms { of: gold(), to: None, once: None, depth: 0, mints: false, total: None, from_ms: 0, holder: Some(who(holder)), period: None, until_ms: None };
    NewRight { id: [n; 32], terms }
}
fn key_of(right: u8) -> Vec<u8> {
    [b"right/", &[right; 32][..]].concat()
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
    fn plan(&mut self, by: &[u8]) -> IntentBody {
        self.once += 1;
        let mut signers: Vec<Id> = by.iter().map(|n| who(*n)).collect();
        signers.sort();
        IntentBody { signers, ..plan(by[0], self.once) }
    }
    fn ask(&self, thing: Option<Id>, wish: &Wish, reads: &[&[u8]], pays: &[Id]) -> Ask {
        let pays: Vec<(Id, Option<Id>)> = pays.iter().map(|to| (gold(), Some(*to))).collect();
        let reads = reads.iter().map(|key| StateKey { at: None, key: bytes(key) }).collect();
        Ask { reads, units: 4_000, ..ask(thing, &self.program, wish, &pays) }
    }
    /// An account with 1,000 gold from Alice.
    fn begin(&mut self, rules: Rules, rights: Vec<NewRight>) -> Id {
        let keys: Vec<Vec<u8>> = std::iter::once(b"rules".to_vec()).chain(rights.iter().map(|r| key_of(r.id[0]))).collect();
        let keys: Vec<&[u8]> = keys.iter().map(|k| &k[..]).collect();
        let body = IntentBody {
            rows: vec![free(who(ALICE), gold())],
            takes: vec![take(who(ALICE), 0, 1_000, Goes::Ask { index: 0 })],
            asks: vec![self.ask(None, &Wish::Begin { notes: vec![], rules, rights }, &keys, &[])],
            ..self.plan(&[ALICE])
        };
        let id = thing_id(&body.tx_id(), 0);
        assert_eq!(self.l.step_by(&[ALICE], body), "accepted");
        id
    }
    /// `by` have the account do something for which it needs its rules alone.
    fn wish(&mut self, by: &[u8], thing: Id, wish: &Wish, reads: &[&[u8]]) -> String {
        let reads = [&[&b"rules"[..]], reads].concat();
        let body = IntentBody { asks: vec![self.ask(Some(thing), wish, &reads, &[])], ..self.plan(by) };
        self.l.step_by(by, body)
    }
    fn paying(&mut self, by: &[u8], thing: Id, wish: &Wish, reads: &[&[u8]], to: Id) -> String {
        let body = IntentBody { rows: vec![free(thing, gold())], asks: vec![self.ask(Some(thing), wish, reads, &[to])], ..self.plan(by) };
        self.l.step_by(by, body)
    }
    fn pay(&mut self, by: &[u8], thing: Id, n: u64, to: Id) -> String {
        self.paying(by, thing, &act(vec![gives(n, to)]), &[b"rules"], to)
    }
    fn take(&mut self, by: u8, thing: Id, line: &[u8], n: u64, to: Id) -> String {
        let keys: Vec<Vec<u8>> = line.iter().map(|n| key_of(*n)).collect();
        let keys: Vec<&[u8]> = keys.iter().map(|k| &k[..]).collect();
        self.paying(&[by], thing, &Wish::Take { uses: Amount::ZERO, of: gold(), gives: vec![gives(n, to)], right: [line[0]; 32] }, &keys, to)
    }
}
fn gives(n: u64, to: Id) -> Gives {
    Gives { to: Goes::One { id: to }, row: 0, laid: None, amount: Amount::of(n) }
}
fn act(gives: Vec<Gives>) -> Wish {
    Wish::Act { gives, notes: vec![], wants: vec![], rights: vec![], ends: vec![] }
}
const NOT_DECIDED: &str = "ask:no(3)";
const NOT_YET: &str = "ask:no(4)";
const TOO_MUCH: &str = "ask:no(5)";
const NO_RIGHT: &str = "ask:no(6)";

#[test]
fn as_many_as_it_takes_decide() {
    let mut a = Accounts::new();
    let board = a.begin(rules(2, &[ALICE, BOB, CAROL]), vec![]);
    assert_eq!(a.pay(&[ALICE], board, 10, who(DAN)), NOT_DECIDED);
    assert_eq!(a.pay(&[ALICE, DAN], board, 10, who(DAN)), NOT_DECIDED);
    assert_eq!(a.pay(&[CAROL, BOB], board, 10, who(DAN)), "accepted");
    assert_eq!((a.l.has(board, gold()), a.l.has(who(DAN), gold())), (990, 10));
    // Its rules have to be shown, and can't be begun again
    assert_eq!(a.paying(&[ALICE], board, &act(vec![gives(10, who(DAN))]), &[b"other"], who(DAN)), "ask:no(1)");
    assert_eq!(a.wish(&[ALICE], board, &Wish::Begin { notes: vec![], rules: rules(1, &[ALICE]), rights: vec![] }, &[]), "ask:no(7)");
    // Nobody makes one that can never decide, or counts somebody twice
    for bad in [rules(3, &[ALICE, BOB]), rules(0, &[ALICE]), rules(1, &[]), rules(2, &[ALICE, ALICE])] {
        assert_eq!(a.wish(&[ALICE, BOB], board, &Wish::Change { rules: bad, becomes: None, ends: vec![] }, &[b"change"]), "ask:no(2)");
    }
}

/// An account that is a member of another has a say when its own members agree. Two that are members of each other give nobody a say.
#[test]
fn an_account_is_a_member_of_another() {
    let mut a = Accounts::new();
    let person = a.begin(rules(1, &[BOB]), vec![]);
    let firm = a.begin(Rules { own: group(1, &[person]), wait_ms: 0, helpers: None }, vec![]);
    let both = |a: &mut Accounts, by: u8, first: Id, second: Id| {
        let asks = vec![a.ask(Some(first), &act(vec![]), &[b"rules"], &[]), a.ask(Some(second), &act(vec![gives(5, who(by))]), &[b"rules"], &[who(by)])];
        let body = IntentBody { rows: vec![free(second, gold())], asks, ..a.plan(&[by]) };
        a.l.step_by(&[by], body)
    };
    assert_eq!(a.pay(&[BOB], firm, 5, who(BOB)), NOT_DECIDED);
    assert_eq!(both(&mut a, BOB, person, firm), "accepted");
    assert_eq!(both(&mut a, DAN, person, firm), NOT_DECIDED);
    // Now the person's account goes by the firm too
    let each = Rules { own: group(1, &[who(BOB), firm]), wait_ms: 0, helpers: None };
    assert_eq!(a.wish(&[BOB], person, &Wish::Change { rules: each, becomes: None, ends: vec![] }, &[b"change"]), "accepted");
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
    assert_eq!(a.take(CAROL, home, &[7], 10, who(CAROL)), NOT_DECIDED);
    assert_eq!(a.take(BOB, home, &[7], 10, who(BOB)), NO_RIGHT);
    assert_eq!(a.take(BOB, home, &[7], 61, who(CAROL)), TOO_MUCH);
    assert_eq!(a.take(BOB, home, &[7], 60, who(CAROL)), "accepted");
    assert_eq!(a.take(BOB, home, &[7], 41, who(CAROL)), TOO_MUCH);
    assert_eq!(a.take(BOB, home, &[7], 40, who(CAROL)), "accepted");
    a.l.now = 11 * DAY;
    assert_eq!(a.take(BOB, home, &[7], 60, who(CAROL)), "accepted");
    a.l.now = 12 * DAY;
    // 200 in all
    assert_eq!(a.take(BOB, home, &[7], 41, who(CAROL)), TOO_MUCH);
    a.l.now = 20 * DAY;
    assert_eq!(a.take(BOB, home, &[7], 1, who(CAROL)), NOT_YET);
    assert_eq!(a.l.has(home, gold()), 840);
}

#[test]
fn what_is_passed_on_counts_for_both_and_ends_with_it() {
    let mut a = Accounts::new();
    let mut r = right(7, BOB);
    r.terms = Terms { total: Some(Amount::of(100)), depth: 1, ..r.terms };
    let home = a.begin(rules(1, &[ALICE]), vec![r]);
    let keys = [key_of(7), key_of(8), key_of(9)];
    let pass = |a: &mut Accounts, by: u8, right: NewRight, of: u8, reads: &[&[u8]]| {
        let body = IntentBody { asks: vec![a.ask(Some(home), &Wish::Pass { right, of: [of; 32] }, reads, &[])], ..a.plan(&[by]) };
        a.l.step_by(&[by], body)
    };
    // It says no limit of its own, and has that of the one it came from
    assert_eq!(pass(&mut a, DAN, right(8, CAROL), 7, &[&keys[0], &keys[1]]), NOT_DECIDED);
    assert_eq!(pass(&mut a, BOB, right(8, CAROL), 7, &[&keys[0], &keys[1]]), "accepted");
    assert_eq!(pass(&mut a, CAROL, right(9, DAN), 8, &[&keys[0], &keys[1], &keys[2]]), NO_RIGHT);
    assert_eq!(a.take(CAROL, home, &[8, 7], 70, who(CAROL)), "accepted");
    assert_eq!(a.take(CAROL, home, &[8], 1, who(CAROL)), "ask:no(1)");
    assert_eq!(a.take(BOB, home, &[7], 31, who(BOB)), TOO_MUCH);
    // The first ends, and one that is given under the same name later doesn't bring back what came from it
    assert_eq!(a.wish(&[ALICE], home, &Wish::Act { gives: vec![], notes: vec![], wants: vec![], rights: vec![], ends: vec![[7; 32]] }, &[&keys[0]]), "accepted");
    assert_eq!(a.take(CAROL, home, &[8, 7], 1, who(CAROL)), NO_RIGHT);
    assert_eq!(a.wish(&[ALICE], home, &Wish::Act { gives: vec![], notes: vec![], wants: vec![], rights: vec![right(7, BOB)], ends: vec![] }, &[&keys[0]]), "accepted");
    assert_eq!(a.take(CAROL, home, &[8, 7], 1, who(CAROL)), NO_RIGHT);
    assert_eq!(a.take(BOB, home, &[7], 1, who(BOB)), "accepted");
}

/// Bob buys from Carol: he or Dan lets the money go to her, she lets it go back, and from the day it ends anybody sends it back.
#[test]
fn an_escrow_is_an_account_with_rights() {
    let only = |n: u8, holder: Option<u8>, to: u8, from_ms: u64, until_ms: Option<u64>| {
        let mut r = right(n, ALICE);
        r.terms = Terms { holder: holder.map(who), to: Some(who(to)), from_ms, until_ms, ..r.terms };
        r
    };
    let end = 9 * DAY;
    let rights = || vec![only(1, Some(BOB), CAROL, 0, Some(end)), only(2, Some(DAN), CAROL, 0, Some(end)), only(3, Some(CAROL), BOB, 0, None), only(4, None, BOB, end, None)];
    let mut a = Accounts::new();
    let deal = a.begin(rules(2, &[BOB, CAROL]), rights());
    assert_eq!(a.pay(&[BOB], deal, 1_000, who(BOB)), NOT_DECIDED);
    assert_eq!(a.take(CAROL, deal, &[1], 1_000, who(CAROL)), NOT_DECIDED);
    assert_eq!(a.take(ALICE, deal, &[4], 1_000, who(BOB)), NOT_YET);
    assert_eq!(a.take(DAN, deal, &[2], 400, who(CAROL)), "accepted");
    assert_eq!(a.take(CAROL, deal, &[3], 100, who(BOB)), "accepted");
    a.l.now = end;
    assert_eq!(a.take(BOB, deal, &[1], 500, who(CAROL)), NOT_YET);
    assert_eq!(a.take(ALICE, deal, &[4], 500, who(BOB)), "accepted");
    assert_eq!(a.l.has(deal, gold()), 0);
}

/// One person with two devices and a friend. Whoever has one device spends, but can't shut the others out.
#[test]
fn a_person_loses_a_device() {
    let mut a = Accounts::new();
    let two = |own: &[u8]| Rules { helpers: Some(group(1, &[who(CAROL)])), wait_ms: 3 * DAY, ..rules(1, own) };
    let me = a.begin(two(&[ALICE, BOB]), vec![]);
    let propose = |own: &[u8]| Wish::Propose { rules: two(own) };
    // Bob's is stolen: alone it changes nothing at once, and what it proposes is stopped
    assert_eq!(a.wish(&[BOB], me, &Wish::Change { rules: two(&[BOB]), becomes: None, ends: vec![] }, &[b"change"]), NOT_DECIDED);
    assert_eq!(a.wish(&[BOB], me, &propose(&[BOB]), &[b"change"]), "accepted");
    assert_eq!(a.wish(&[BOB], me, &Wish::Finish {}, &[b"change"]), NOT_YET);
    assert_eq!(a.wish(&[DAN], me, &Wish::Stop {}, &[b"change"]), NOT_DECIDED);
    assert_eq!(a.wish(&[ALICE], me, &Wish::Stop {}, &[b"change"]), "accepted");
    a.l.now += 4 * DAY;
    assert_eq!(a.wish(&[BOB], me, &Wish::Finish {}, &[b"change"]), NOT_YET);
    // With the friend it's out at once
    assert_eq!(a.wish(&[ALICE, CAROL], me, &Wish::Change { rules: two(&[ALICE]), becomes: None, ends: vec![] }, &[b"change"]), "accepted");
    assert_eq!(a.pay(&[BOB], me, 1, who(BOB)), NOT_DECIDED);
    // A new one joins, and when both are lost the friend brings in another, after the wait
    assert_eq!(a.wish(&[ALICE], me, &Wish::Join { members: vec![Member { who: who(BOB), weight: 1 }] }, &[]), "accepted");
    assert_eq!(a.pay(&[BOB], me, 1, who(BOB)), "accepted");
    assert_eq!(a.wish(&[CAROL], me, &propose(&[DAN]), &[b"change"]), "accepted");
    a.l.now += 3 * DAY;
    assert_eq!(a.wish(&[DAN], me, &Wish::Finish {}, &[b"change"]), "accepted");
    assert_eq!((a.pay(&[ALICE], me, 1, who(ALICE)), a.pay(&[DAN], me, 1, who(DAN))), (NOT_DECIDED.into(), "accepted".into()));
}

record! { Approval { plan: Id = "plan", } }
/// Who can't sign the entry approves of just this one beforehand, by a statement.
#[test]
fn who_is_away_approves_of_one_plan() {
    let mut a = Accounts::new();
    let board = a.begin(rules(2, &[ALICE, BOB]), vec![]);
    let paying = |a: &mut Accounts, n: u64| IntentBody { rows: vec![free(board, gold())], asks: vec![a.ask(Some(board), &act(vec![gives(n, who(DAN))]), &[b"rules"], &[who(DAN)])], ..a.plan(&[ALICE]) };
    let approval = |body: &IntentBody, by: u8, name: &str| {
        let payload = ledger::cbor::Canonical::new(encode(&Approval { plan: body.plan_id() }).into()).unwrap();
        StatementCore { log_id: body.log_id, type_id: ledger::ids::statement_type(name), payload, signers: vec![who(by)], domain_id: body.domain_id.clone() }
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
    // Once, and not again
    assert_ne!(a.l.step_with(ALICE, small.clone(), approval(&small, BOB, APPROVAL), &[BOB]), "accepted");
}

/// They agree on different days: what each of them says is left in the account, and counts for just the plan they looked at.
#[test]
fn a_word_left_in_the_account_counts_for_one_plan() {
    let mut a = Accounts::new();
    let board = a.begin(rules(2, &[ALICE, BOB, CAROL]), vec![]);
    let key = |n: u8| [b"word/", &[n; 32][..]].concat();
    // Nobody signs it yet. `n`: under which word
    let paying = |a: &mut Accounts, n: u8, much: u64| {
        let ask = a.ask(Some(board), &act(vec![gives(much, who(DAN))]), &[b"rules", &key(n)], &[who(DAN)]);
        let mut plan = IntentBody { rows: vec![free(board, gold())], asks: vec![ask], signers: vec![], ..a.plan(&[ALICE]) };
        // That it happens once is marked with the account, since nobody knows yet who enters it
        plan.once.at = board;
        plan
    };
    let say = |a: &mut Accounts, by: &[u8], n: u8, plan: &IntentBody, days: u64| {
        let wish = Wish::Say { plan: encode(plan).into(), word: [n; 32], until_ms: a.l.now / DAY * DAY + days * DAY };
        a.wish(by, board, &wish, &[&key(n)])
    };
    let unsay = |a: &mut Accounts, by: u8, n: u8| a.wish(&[by], board, &Wish::Unsay { word: [n; 32] }, &[&key(n)]);
    let enter = |a: &mut Accounts, by: u8, plan: &IntentBody| a.l.step_by(&[by], IntentBody { signers: vec![who(by)], ..plan.clone() });

    let plan = paying(&mut a, 1, 10);
    // Who is no member has no word, and nobody says the same twice
    assert_eq!(say(&mut a, &[DAN], 1, &plan, 5), NOT_DECIDED);
    assert_eq!(say(&mut a, &[ALICE], 1, &plan, 5), "accepted");
    assert_eq!(say(&mut a, &[ALICE], 1, &plan, 5), NOT_DECIDED);
    // Under the same name nobody puts another plan, or another time
    let more = paying(&mut a, 1, 900);
    assert_eq!(say(&mut a, &[BOB], 1, &more, 5), "ask:no(7)");
    assert_eq!(say(&mut a, &[BOB], 1, &plan, 6), "ask:no(7)");
    // Hers counts for no other plan, not twice for her, and not with a stranger's
    assert_eq!(enter(&mut a, BOB, &more), NOT_DECIDED);
    assert_eq!(enter(&mut a, ALICE, &plan), NOT_DECIDED);
    assert_eq!(enter(&mut a, DAN, &plan), NOT_DECIDED);
    // Nobody takes back somebody else's
    assert_eq!(unsay(&mut a, BOB, 1), NOT_DECIDED);
    assert_eq!(enter(&mut a, BOB, &plan), "accepted");
    assert_eq!(a.l.has(who(DAN), gold()), 10);
    // It is gone with the plan, which doesn't go in again
    assert_eq!(unsay(&mut a, ALICE, 1), "ask:no(2)");
    assert_ne!(enter(&mut a, CAROL, &plan), "accepted");

    // Taken back it counts no more
    let plan = paying(&mut a, 2, 20);
    assert_eq!(say(&mut a, &[ALICE], 2, &plan, 5), "accepted");
    assert_eq!(unsay(&mut a, ALICE, 2), "accepted");
    assert_eq!(enter(&mut a, BOB, &plan), NOT_DECIDED);

    // Nor after its time, though the plan itself could still go in. Then any of them clears it away, and nobody else
    let plan = paying(&mut a, 3, 30);
    assert_eq!(say(&mut a, &[ALICE], 3, &plan, 1), "accepted");
    a.l.now += DAY;
    assert_eq!(say(&mut a, &[BOB], 3, &plan, 0), "ask:no(2)");
    assert_eq!(enter(&mut a, BOB, &plan), NOT_DECIDED);
    assert_eq!(unsay(&mut a, DAN, 3), NOT_DECIDED);
    assert_eq!(unsay(&mut a, BOB, 3), "accepted");
    assert_eq!(a.l.has(who(DAN), gold()), 10);

    // Who is no member any more has no say left
    let plan = paying(&mut a, 4, 40);
    assert_eq!(say(&mut a, &[CAROL], 4, &plan, 5), "accepted");
    assert_eq!(a.wish(&[ALICE, BOB], board, &Wish::Change { rules: rules(2, &[ALICE, BOB]), becomes: None, ends: vec![] }, &[b"change"]), "accepted");
    assert_eq!(enter(&mut a, ALICE, &plan), NOT_DECIDED);
}

/// That one member of an account left a word in it is no word of that account in another one.
#[test]
fn a_word_in_an_account_is_not_the_accounts_word() {
    let mut a = Accounts::new();
    let couple = a.begin(rules(2, &[ALICE, BOB]), vec![]);
    let firm = a.begin(Rules { own: group(1, &[couple]), wait_ms: 0, helpers: None }, vec![]);
    let key = [b"word/", &[1; 32][..]].concat();
    let say = Wish::Say { plan: encode(&a.plan(&[ALICE])).into(), word: [1; 32], until_ms: a.l.now + DAY };
    let asks = vec![a.ask(Some(couple), &say, &[b"rules", &key], &[]), a.ask(Some(firm), &act(vec![gives(5, who(ALICE))]), &[b"rules"], &[who(ALICE)])];
    let body = IntentBody { rows: vec![free(firm, gold())], asks, ..a.plan(&[ALICE]) };
    assert_eq!(a.l.step_by(&[ALICE], body), NOT_DECIDED);
}

/// An office that goes with an asset: whoever has some of it decides, and shows that by moving it.
#[test]
fn whoever_has_the_key_decides() {
    let mut a = Accounts::new();
    let office = a.begin(Rules { own: group(1, &[silver()]), wait_ms: 0, helpers: None }, vec![]);
    let mut with = |by: u8, n: Option<u64>, of: Id| {
        let mut body = IntentBody { rows: vec![free(office, gold())], asks: vec![a.ask(Some(office), &act(vec![gives(5, who(by))]), &[b"rules"], &[who(by)])], ..a.plan(&[by]) };
        if let Some(n) = n {
            body.rows.push(free(who(by), of));
            body.takes = vec![take(who(by), 1, n, Goes::One { id: who(by) })];
        }
        a.l.step(by, body).ran.code
    };
    assert_eq!(with(BOB, None, silver()), NOT_DECIDED);
    assert_eq!(with(BOB, Some(1), gold()), NOT_DECIDED);
    assert_ne!(with(BOB, Some(0), silver()), "accepted");
    assert_ne!(with(DAN, Some(1), silver()), "accepted");
    assert_eq!(with(BOB, Some(1), silver()), "accepted");
}

/// The account issues an asset, and lets Bob make so much of it. That is no right to what of it lies in the account, nor the other way round.
#[test]
fn a_right_to_make_some_of_an_asset() {
    let mut a = Accounts::new();
    let bank = a.begin(rules(1, &[ALICE]), vec![]);
    let coin = defined(7, bank, MintedBy::Issuer);
    let of = coin.id();
    let made = Source::Supply { unit: None, resource_id: of };
    let give = |a: &mut Accounts, by: u8, wish: Wish, reads: &[&[u8]], row: Source, to: Id, definitions: Vec<Definition>| {
        let ask = Ask { pays: vec![ledger::ask::Pays { of, to: Some(to) }], ..a.ask(Some(bank), &wish, reads, &[]) };
        let body = IntentBody { rows: vec![row], asks: vec![ask], definitions, ..a.plan(&[by]) };
        a.l.step(by, body).ran.code
    };
    let terms = |mints: bool| Terms { of, mints, total: Some(Amount::of(100)), ..right(1, BOB).terms };
    let rights = vec![NewRight { id: [1; 32], terms: terms(true) }, NewRight { id: [2; 32], terms: terms(false) }];
    let begin = Wish::Act { gives: vec![gives(50, bank)], notes: vec![], wants: vec![], rights, ends: vec![] };
    let (one, two) = (key_of(1), key_of(2));
    assert_eq!(give(&mut a, ALICE, begin, &[b"rules", &one, &two], made.clone(), bank, vec![coin]), "accepted");
    let mut takes = |by: u8, n: u64, right: u8, row: Source| give(&mut a, by, Wish::Take { uses: Amount::ZERO, of, gives: vec![gives(n, who(BOB))], right: [right; 32] }, &[&key_of(right)], row, who(BOB), vec![]);
    assert_eq!(takes(ALICE, 1, 1, made.clone()), NOT_DECIDED);
    assert_eq!(takes(BOB, 1, 2, made.clone()), NO_RIGHT);
    assert_eq!(takes(BOB, 1, 1, free(bank, of)), NO_RIGHT);
    assert_eq!(takes(BOB, 101, 1, made.clone()), TOO_MUCH);
    assert_eq!(takes(BOB, 100, 1, made.clone()), "accepted");
    assert_eq!(takes(BOB, 1, 1, made), TOO_MUCH);
    assert_eq!(takes(BOB, 30, 2, free(bank, of)), "accepted");
    assert_eq!((a.l.has(bank, of), a.l.has(who(BOB), of)), (20, 130));
}
