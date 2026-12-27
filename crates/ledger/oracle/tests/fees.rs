//! Who pays for the work of an entry (`ledger::fees`, Spec 20 §2.5), judged by the program over a host as on a replica.
mod common;
use chronolog_tree::seat::{slots_bytes, Person, NO_END};
use common::*;
use ledger::fees::{Agreed, Fees, Opens, Pays as Paying, Seat, Share, NUMBERS_APART};
use ledger::ids::member_id;
use ledger::imports::{PathStep, Right, ShownEntryRow};
use ledger::program::{Config, ConfigFormat};
use ledger::kernel::Programs;

const DAY: u64 = 86_400_000;
const TILL: u8 = 9;
const SEAT: u32 = 7;
/// What a payment counts here, at the least.
const PAYMENT: u64 = 7_000;

struct Shop {
    world: World,
    state: usize,
    place: Place,
    now: u64,
    once: u8,
}
fn fees(price: u64, units: u64) -> Fees {
    let share = Share { units, lasts_ms: 7 * DAY, audience: "writer".into(), window_ms: DAY };
    Fees { to: who(TILL), asset: gold(), price: Amount::of(price), share: Some(share) }
}
/// Alice's seat in the log, with the devices of these people in it.
fn seated(devices: &[u8], until: u32) -> (Person, [u8; 64]) {
    let mut devices: Vec<Id> = devices.iter().map(|n| who(*n)).collect();
    devices.sort_unstable();
    let person = Person { fact: [3; 32], seat: SEAT, devices, cohorts: vec![(4, until)] };
    let record = person.record(&[0; 64]).unwrap();
    (person, record)
}
fn right(record: &[u8; 64], through_ms: u64, ends: u32) -> Right {
    let text = |s: &str| PathStep::Text { value: s.into() };
    Right { through_ms, rows: vec![
        ShownEntryRow { path: vec![text("seats"), PathStep::Index { value: SEAT.into() }], taken: None, value: Some(record[..].into()) },
        ShownEntryRow { path: vec![text("audience"), text("writer"), text("cohorts"), text("4")], taken: None, value: Some(encode(&ends).into()) },
    ] }
}
impl Shop {
    fn new(fees: Option<Fees>) -> Self {
        let config = encode(&Config { fees, format: ConfigFormat::V1, max_fuel: 4_000_000, programs: Programs::Open, admission: None, checkable: None });
        let place = Place { config, ..place() };
        let mut world = World::new(double);
        let state = world.set(0, start(&[]).into_iter().map(|(key, row)| (key, Some(row))).collect());
        Self { world, state, place, now: 100 * DAY, once: 0 }
    }
    /// `by` enters a payment of `n` gold from alice to bob, or what `change` makes of it.
    fn enter(&mut self, by: u8, n: u64, pays: Option<Paying>, right: Option<Right>, change: impl FnOnce(&mut IntentBody)) -> Ran {
        self.once += 1;
        let mut body = plan(ALICE, self.once);
        body.rows = vec![free(who(ALICE), gold())];
        body.takes = vec![take(who(ALICE), 0, n, Goes::One { id: who(BOB) })];
        change(&mut body);
        let message = signed_payload(&body.log_id, &body.domain_id, &body.tx_id());
        let signatures = body.signers.iter().map(|id| (*id != who(by)).then(|| decode(&encode(&bytes(&sign(id, &message)))).unwrap())).collect();
        let transaction = encode(&Transaction { intent: TransitionIntent { body, signatures }, statements: vec![] });
        let payload = encode(&Payload { pays, evidence: vec![], transaction: transaction.into() });
        let fact = Fact { id: sha256(&payload), at_ms: self.now, author: Some(who(by).to_vec()), payload, shown: vec![], right };
        let ran = self.world.run(self.state, &self.place, &fact, false);
        self.state = ran.state;
        ran
    }
    fn row(&mut self, topic: Topic, table: Table, key: &[u8]) -> Option<Vec<u8>> {
        self.world.row(self.state, &(topic, table, key.to_vec()))
    }
    fn has(&mut self, n: u8) -> u128 {
        Balance::read(self.row(Topic::Account(who(n)), Table::Balances, &gold()).as_deref()).unwrap().amount.low()
    }
    fn used(&mut self) -> u64 {
        self.row(Topic::Member(member_id(SEAT)), Table::Work, &[]).map_or(0, |row| u64::from_le_bytes(row[8..].try_into().unwrap()))
    }
}
fn pays(by: u8, most: u64) -> Option<Paying> {
    Some(Paying { by: who(by), most: Amount::of(most), seat: None, agreed: None })
}
fn member(by: u8, most: u64, person: Option<(&Person, u8)>) -> Option<Paying> {
    let opens = person.map(|(p, device)| {
        let slots = p.show(&who(device), 4).unwrap();
        Opens { slots: slots_bytes(&slots).into(), until: p.cohorts[0].1, cohort: 4 }
    });
    Some(Paying { by: who(by), most: Amount::of(most), seat: Some(Seat { opens, number: SEAT }), agreed: None })
}

#[test]
fn whoever_enters_it_pays_and_nobody_else() {
    let mut l = Shop::new(Some(fees(2, 1_000_000)));
    // Alice signs, bob enters it: a shop pays for its customer
    let x = l.enter(BOB, 100, pays(BOB, 100_000), None, |_| {});
    assert_eq!((x.code.as_str(), l.has(ALICE)), ("accepted", 1_000_000 - 100));
    let due = u128::from(2 * x.fuel);
    assert!(x.fuel >= PAYMENT);
    assert_eq!((l.has(BOB), l.has(TILL)), (1_000_000 + 100 - due, due));
}
#[test]
fn a_refusal_undoes_all_but_what_was_paid() {
    let mut l = Shop::new(Some(fees(1, 1)));
    // More than she has
    let x = l.enter(ALICE, 5_000_000, pays(ALICE, 100_000), None, |_| {});
    assert_eq!((x.code.as_str(), x.lasts), ("row:too_little", false));
    assert_eq!((l.has(ALICE), l.has(BOB), l.has(TILL)), (1_000_000 - u128::from(x.fuel), 1_000_000, u128::from(x.fuel)));
    // What is left after paying is what the transaction has to do with
    let (left, fuel) = (l.has(ALICE) as u64, x.fuel);
    assert_eq!(l.enter(ALICE, left, pays(ALICE, 100_000), None, |_| {}).code, "row:too_little");
    let left = left - 2 * fuel;
    assert_eq!(l.enter(ALICE, left, pays(ALICE, 100_000), None, |_| {}).code, "accepted");
    assert_eq!((l.has(ALICE), l.has(BOB)), (0, 1_000_000 + u128::from(left)));
}
#[test]
fn what_costs_little_to_refuse_costs_nothing() {
    let mut l = Shop::new(Some(fees(1, 1)));
    let before = l.state;
    let mut same = |by, most: Option<Paying>, change: fn(&mut IntentBody)| {
        let x = l.enter(by, 1, most, None, change);
        assert_eq!(l.state, before);
        (x.code, x.lasts)
    };
    let (yes, no) = (true, false);
    assert_eq!(same(ALICE, None, |_| {}), ("fee:not_offered".into(), yes));
    assert_eq!(same(ALICE, pays(BOB, 100_000), |_| {}), ("fee:not_by_author".into(), yes));
    assert_eq!(same(ALICE, pays(ALICE, 10), |_| {}), ("fee:above_most".into(), no));
    assert_eq!(same(3, pays(3, 100_000), |_| {}), ("fee:not_covered".into(), no));
    assert_eq!(same(ALICE, pays(ALICE, 100_000), |b| b.valid_until_ms = Some(5)), ("bounds:over".into(), yes));
    // Twice the same: the second one costs nobody anything
    assert_eq!(l.enter(ALICE, 1, pays(ALICE, 100_000), None, |b| b.once.id = [0xff; 32]).code, "accepted");
    let (before, had) = (l.state, l.has(BOB));
    assert_eq!(l.enter(BOB, 1, pays(BOB, 100_000), None, |b| b.once.id = [0xff; 32]).code, "once:done");
    assert_eq!((l.state, l.has(BOB)), (before, had));
}
#[test]
fn a_member_has_a_share_whichever_device_writes() {
    let mut l = Shop::new(Some(fees(1, 40_000)));
    let (person, record) = seated(&[ALICE, BOB], NO_END);
    let shown = right(&record, l.now, NO_END);
    // Not before the ledger was shown that she is one
    let before = l.state;
    let x = l.enter(ALICE, 1, member(ALICE, 0, None), None, |_| {});
    assert_eq!((x.code.as_str(), x.lasts), ("fee:not_a_member", false));
    // Nor does whoever names a seat of somebody else pay instead
    assert_eq!(l.enter(BOB, 1, member(BOB, 100_000, None), None, |_| {}).code, "fee:not_a_member");
    assert_eq!(l.state, before);
    let x = l.enter(ALICE, 1, member(ALICE, 0, Some((&person, ALICE))), Some(shown.clone()), |_| {});
    assert_eq!((x.code.as_str(), l.used(), l.has(TILL)), ("accepted", x.fuel, 0));
    // From then on without showing it, for less
    let y = l.enter(ALICE, 1, member(ALICE, 0, None), None, |_| {});
    assert_eq!((y.code.as_str(), y.fuel + ledger::work::RIGHT, l.used()), ("accepted", x.fuel, x.fuel + y.fuel));
    // Her other device has to be shown once too, and uses the same share up; the rest costs money, and no more than was said
    let left = 40_000 - x.fuel - y.fuel;
    assert_eq!(l.enter(BOB, 1, member(BOB, 100_000, None), None, |_| {}).code, "fee:not_a_member");
    let mut tried = Shop { world: World::new(double), place: l.place.clone(), ..l };
    std::mem::swap(&mut tried.world, &mut l.world);
    let due = tried.enter(BOB, 1, member(BOB, 100_000, Some((&person, BOB))), Some(shown.clone()), |_| {}).fuel - left;
    std::mem::swap(&mut tried.world, &mut l.world);
    assert_eq!(l.enter(BOB, 1, member(BOB, due - 1, Some((&person, BOB))), Some(shown.clone()), |_| {}).code, "fee:above_most");
    let z = l.enter(BOB, 1, member(BOB, due, Some((&person, BOB))), Some(shown), |_| {});
    assert_eq!((z.code.as_str(), l.used(), l.has(TILL)), ("accepted", 40_000, u128::from(due)));
    assert_eq!(l.enter(ALICE, 1, member(ALICE, 0, None), None, |_| {}).code, "fee:above_most");
    // The next day it is whole again, also for what is refused
    l.now += DAY;
    let w = l.enter(ALICE, 5_000_000, member(ALICE, 0, None), None, |_| {});
    assert_eq!((w.code.as_str(), w.lasts, l.used()), ("row:too_little", false, w.fuel));
}
#[test]
fn whoever_left_the_log_has_no_share_and_all_their_money() {
    let mut l = Shop::new(Some(fees(1, 1_000_000)));
    let (person, record) = seated(&[ALICE], NO_END);
    let shown = right(&record, l.now, NO_END);
    assert_eq!(l.enter(ALICE, 1, member(ALICE, 0, Some((&person, ALICE))), Some(shown.clone()), |_| {}).code, "accepted");
    l.now += 7 * DAY;
    assert_eq!(l.enter(ALICE, 1, member(ALICE, 0, None), None, |_| {}).code, "accepted");
    l.now += 1;
    assert_eq!(l.enter(ALICE, 1, member(ALICE, 100_000, None), None, |_| {}).code, "fee:not_a_member");
    // The old word of the log does not help again
    assert_eq!(l.enter(ALICE, 1, member(ALICE, 0, Some((&person, ALICE))), Some(shown), |_| {}).code, "fee:not_a_member");
    assert_eq!(l.enter(ALICE, 1, pays(ALICE, 100_000), None, |_| {}).code, "accepted");
}
#[test]
fn only_what_the_log_says_makes_a_member() {
    let mut l = Shop::new(Some(fees(1, 1_000_000)));
    let ((hers, record), minute) = (seated(&[ALICE], NO_END), (l.now / 60_000) as u32);
    let (his, other) = seated(&[BOB], NO_END);
    let now = l.now;
    let mut says = |paying: Option<Paying>, right: Option<Right>| l.enter(ALICE, 1, paying, right, |_| {}).code;
    let good = right(&record, now, NO_END);
    // His seat is not hers, and neither are her slots under his record
    assert_eq!(says(member(ALICE, 0, Some((&his, BOB))), Some(right(&other, now, NO_END))), "fee:right_not_shown");
    assert_eq!(says(member(ALICE, 0, Some((&hers, ALICE))), Some(right(&other, now, NO_END))), "fee:right_not_shown");
    // Another audience, another number, one row alone, slots without rows and rows without slots
    let mut wrong = good.clone();
    wrong.rows[1].path[1] = PathStep::Text { value: "reader".into() };
    assert_eq!(says(member(ALICE, 0, Some((&hers, ALICE))), Some(wrong)), "fee:right_not_shown");
    let mut wrong = good.clone();
    wrong.rows[0].path[1] = PathStep::Index { value: 8 };
    assert_eq!(says(member(ALICE, 0, Some((&hers, ALICE))), Some(wrong)), "fee:right_not_shown");
    let mut wrong = good.clone();
    wrong.rows.pop();
    assert_eq!(says(member(ALICE, 0, Some((&hers, ALICE))), Some(wrong)), "fee:right_not_shown");
    assert_eq!(says(member(ALICE, 0, Some((&hers, ALICE))), None), "fee:right_not_shown");
    assert_eq!(says(member(ALICE, 0, None), Some(good.clone())), "fee:right_not_shown");
    // Somebody whose time in that cohort is over, by the cohort or by their own
    assert_eq!(says(member(ALICE, 0, Some((&hers, ALICE))), Some(right(&record, now, minute - 1))), "fee:not_a_member");
    let (over, record) = seated(&[ALICE], minute - 1);
    assert_eq!(says(member(ALICE, 0, Some((&over, ALICE))), Some(right(&record, now, NO_END))), "fee:not_a_member");
    assert_eq!(says(member(ALICE, 0, Some((&hers, ALICE))), Some(good)), "accepted");
}
/// What `payer` signs for the entry that `by` writes of the next transaction of the shop.
fn agreed(l: &Shop, by: u8, payer: u8, most: u64, number: u64, n: u64) -> Option<Paying> {
    let mut body = plan(ALICE, l.once + 1);
    body.rows = vec![free(who(ALICE), gold())];
    body.takes = vec![take(who(ALICE), 0, n, Goes::One { id: who(BOB) })];
    let mut paying = pays(by, most)?;
    let none = Agreed { by: who(payer), number, signature: decode(&encode(&bytes(&sign(&who(payer), &[0; 32])))).unwrap() };
    let message = none.message(&body.log_id, &body.domain_id, &body.tx_id(), &paying);
    paying.agreed = Some(Agreed { signature: decode(&encode(&bytes(&sign(&who(payer), &message)))).unwrap(), ..none });
    Some(paying)
}
#[test]
fn somebody_else_pays_by_a_signature_that_counts_once() {
    let mut l = Shop::new(Some(fees(2, 1)));
    // 3 has nothing, and writes what alice signed; bob pays for it
    let paying = agreed(&l, 3, BOB, 100_000, 0, 100);
    let x = l.enter(3, 100, paying.clone(), None, |_| {});
    let due = u128::from(2 * x.fuel);
    assert_eq!((x.code.as_str(), l.has(ALICE), l.has(BOB), l.has(TILL)), ("accepted", 1_000_000 - 100, 1_000_000 + 100 - due, due));
    let before = l.state;
    // For that transaction only, and for as much as he said
    let y = l.enter(3, 100, paying.clone(), None, |_| {});
    assert_eq!((y.code.as_str(), y.lasts), ("fee:not_agreed", true));
    let mut more = agreed(&l, 3, BOB, 100_000, 1, 100);
    more.as_mut().unwrap().most = Amount::of(200_000);
    assert_eq!(l.enter(3, 100, more, None, |_| {}).code, "fee:not_agreed");
    // Neither a number that was, nor one far off
    for number in [0, 1 + NUMBERS_APART, u64::MAX] {
        let paying = agreed(&l, 3, BOB, 100_000, number, 100);
        let y = l.enter(3, 100, paying, None, |_| {});
        assert_eq!((y.code.as_str(), y.lasts), ("fee:other_number", false));
    }
    assert_eq!(l.state, before);
    // What is refused is paid too, and its number is gone with it: nobody can bring it again and again
    let paying = agreed(&l, 3, BOB, 100_000, 5, 5_000_000);
    let had = l.has(BOB);
    let z = l.enter(3, 5_000_000, paying.clone(), None, |_| {});
    assert_eq!((z.code.as_str(), l.has(BOB)), ("row:too_little", had - u128::from(2 * z.fuel)));
    l.once -= 1;
    assert_eq!(l.enter(3, 5_000_000, paying, None, |_| {}).code, "fee:other_number");
    let paying = agreed(&l, 3, BOB, 100_000, 6, 1);
    assert_eq!(l.enter(3, 1, paying, None, |_| {}).code, "accepted");
}
#[test]
fn a_share_goes_before_the_money_of_somebody_else() {
    let mut l = Shop::new(Some(fees(1, 20_000)));
    let (person, record) = seated(&[ALICE], NO_END);
    let shown = right(&record, l.now, NO_END);
    let seat = |mut paying: Option<Paying>, person| { paying.as_mut().unwrap().seat = member(ALICE, 0, person).unwrap().seat; paying };
    let paying = agreed(&l, ALICE, BOB, 100_000, 0, 1);
    let x = l.enter(ALICE, 1, seat(paying, Some((&person, ALICE))), Some(shown), |_| {});
    let due = x.fuel - 20_000;
    assert_eq!((x.code.as_str(), l.used(), l.has(TILL), l.has(BOB)), ("accepted", 20_000, u128::from(due), 1_000_001 - u128::from(due)));
    // Where the share is enough, no number is used up
    l.now += DAY;
    let numbers = l.row(Topic::Account(who(BOB)), Table::Agreed, &[]);
    assert!(numbers.is_some());
    let paying = agreed(&l, ALICE, BOB, 0, 1, 1);
    assert_eq!(l.enter(ALICE, 1, seat(paying, None), None, |_| {}).code, "accepted");
    assert_eq!(l.row(Topic::Account(who(BOB)), Table::Agreed, &[]), numbers);
}
#[test]
fn a_ledger_that_takes_no_fees_takes_none() {
    let mut l = Shop::new(None);
    assert_eq!(l.enter(ALICE, 1, None, None, |_| {}).code, "accepted");
    assert_eq!(l.enter(ALICE, 1, pays(ALICE, 5), None, |_| {}).code, "fee:not_taken");
}
#[test]
fn whoever_gets_the_fees_pays_too() {
    let mut l = Shop::new(Some(Fees { to: who(ALICE), ..fees(1, 1) }));
    // It comes back to her, and still she must have it
    let x = l.enter(ALICE, 100, pays(ALICE, 100_000), None, |_| {});
    assert_eq!((x.code.as_str(), l.has(ALICE)), ("accepted", 1_000_000 - 100));
    // Paid by bob in the same entry in which she gets money from him and gives some
    let y = l.enter(BOB, 100, pays(BOB, 100_000), None, |_| {});
    assert_eq!((y.code.as_str(), l.has(ALICE), l.has(BOB)), ("accepted", 1_000_000 - 200 + u128::from(y.fuel), 1_000_000 + 200 - u128::from(y.fuel)));
}
#[test]
fn a_config_says_only_what_can_be_kept() {
    let of = |f: Fees, max_fuel| Config::of(&encode(&Config { fees: Some(f), format: ConfigFormat::V1, max_fuel, programs: Programs::Open, admission: None, checkable: None })).is_ok();
    assert!(of(fees(1, 1), 10));
    assert!(!of(fees(0, 1), 10));
    assert!(!of(fees(1, 0), 10));
    assert!(!of(Fees { price: Amount::from_u128(u128::MAX), ..fees(1, 1) }, 10));
    assert!(of(Fees { price: Amount::from_u128(u128::MAX), ..fees(1, 1) }, 1));
    let share = |change: fn(&mut Share)| { let mut f = fees(1, 1); change(f.share.as_mut().unwrap()); f };
    // The signers of a log renew what they say of its members once a day, and may be late with it
    assert!(of(share(|s| s.lasts_ms = 3 * DAY), 10) && !of(share(|s| s.lasts_ms = 3 * DAY - 1), 10));
    assert!(!of(share(|s| s.window_ms = 0), 10) && !of(share(|s| s.lasts_ms = 0), 10) && !of(share(|s| s.window_ms = 31_622_400_001), 10));
}
