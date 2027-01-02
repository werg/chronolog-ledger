//! The contract with tasks of its own, over Chronolog's host words on a map. What `tasks_base` decides is tested and proved there.
use super::*;
use contract::decode;
use chronolog_tree::Id as Tree;
use contract::{DomainId, ShownRead};
use std::collections::BTreeMap;

/// Chronolog's words for a topic's state, as far as this contract uses them.
mod host {
    use std::{cell::RefCell, collections::BTreeMap, slice::from_raw_parts};
    std::thread_local! {
        pub static ROWS: RefCell<BTreeMap<Vec<u8>, Vec<u8>>> = RefCell::default();
        static ANSWER: RefCell<Vec<u8>> = RefCell::default();
    }
    unsafe fn bytes(at: *const u8, size: usize) -> Vec<u8> {
        from_raw_parts(at, size).to_vec()
    }
    #[no_mangle]
    extern "C" fn topic(_: *const u8, _: usize) -> u32 {
        0
    }
    #[no_mangle]
    unsafe extern "C" fn get(_: u32, path: *const u8, size: usize) -> i32 {
        let Some(found) = ROWS.with_borrow(|rows| rows.get(&bytes(path, size)).cloned()) else { return -1 };
        let n = found.len() as i32;
        ANSWER.set(found);
        n
    }
    #[no_mangle]
    unsafe extern "C" fn answer(to: *mut u8) {
        ANSWER.with_borrow(|a| std::ptr::copy_nonoverlapping(a.as_ptr(), to, a.len()));
    }
    #[no_mangle]
    unsafe extern "C" fn has(_: u32, path: *const u8, size: usize) -> u32 {
        u32::from(ROWS.with_borrow(|rows| rows.contains_key(&bytes(path, size))))
    }
    #[no_mangle]
    unsafe extern "C" fn set(_: u32, path: *const u8, size: usize, value: *const u8, value_size: usize) {
        ROWS.with_borrow_mut(|rows| rows.insert(bytes(path, size), bytes(value, value_size)));
    }
    #[no_mangle]
    unsafe extern "C" fn drop(_: u32, path: *const u8, size: usize) {
        ROWS.with_borrow_mut(|rows| rows.remove(&bytes(path, size)));
    }
    #[no_mangle]
    extern "C" fn list(_: u32, _: *const u8, _: usize, _: u32, _: *const u8, _: usize) -> i32 {
        unreachable!("no list is asked for")
    }
    #[no_mangle]
    extern "C" fn differ(_: *const u8, _: usize, _: u32, _: *const u8, _: usize) -> i32 {
        unreachable!("no changes are asked for")
    }
    #[no_mangle]
    extern "C" fn offer(_: u32, _: *const u8, _: usize, _: *const u8, _: usize) {
        unreachable!("nothing is offered")
    }
    #[no_mangle]
    extern "C" fn verdict(_: *const u8, _: *const u8, _: usize) -> i32 {
        -1
    }
    #[no_mangle]
    extern "C" fn law_shown(_: *const u8, _: *const u8) -> u32 {
        0
    }
    #[no_mangle]
    extern "C" fn zk_verify(_: *const u8, _: *const u8, _: *const u8, _: u32) -> i32 {
        -1
    }
    /// The test's entries declare one content.
    #[no_mangle]
    unsafe extern "C" fn declared(hash: *const u8) -> u32 {
        u32::from(from_raw_parts(hash, 32) == super::FILE)
    }
}

const ME: Id = [0xaa; 32];
const ASSET: Id = [0xbb; 32];
const CHECKERS: Id = [0xcc; 32];
const FILE: Id = [0xdd; 32];
const TASK: Id = [0xee; 32];
const OWNER: Id = [1; 32];
const ALICE: Id = [2; 32];
const BOB: Id = [3; 32];
const SHOP: Id = [4; 32];
const OTHER: Id = [5; 32];
const UNIT: u64 = 1_000_000_000;
const BEAT: u64 = 100;

fn terms() -> Terms {
    Terms {
        keep: 40, asset: ASSET, beat_ms: BEAT, bill_ms: 2_000, bond_bps: 20_000, answer_ms: 300, checkers: CHECKERS, judge_fee: Amount::of(20), window_ms: 400, finder_bps: 2_500, verdict_ms: 500,
        max_slashes: 2, question_fee: Amount::of(5), challenge_bond_bps: 10_000,
    }
}
fn may_pay(wait_ms: u64) -> MayPay {
    MayPay { to: vec![SHOP], each: Amount::of(60), total: Amount::of(100), late_ms: 150, wait_ms, period_ms: 1_000 }
}
/// What the run of a slot comes to. `act` is zeros where it asks for nothing.
fn opening(n: u64, result: u8, act: Id) -> Opening {
    Opening { act, salt: [n as u8; 32], fresh: [7; 32], units: UNIT, output: [8; 32], result: [result; 32] }
}
/// What is right, in this test, for every slot.
const RIGHT: u8 = 9;
const NO_ACT: Id = [0; 32];

struct World {
    at: u64,
    held: u128,
    notes: BTreeMap<Id, Vec<u8>>,
    /// The leaves of each beat, as its file has them.
    files: BTreeMap<(Id, u64), Vec<Id>>,
}
type Paid = BTreeMap<Id, u128>;
impl World {
    fn of(cfg: &Terms) -> Self {
        host::ROWS.take();
        let w = Self { at: 10_000, held: 0, notes: BTreeMap::new(), files: BTreeMap::new() };
        begin(cfg.clone(), &w.question(), &w.mine(&[], &[]), &mut State::own()).expect("it begins");
        w
    }
    /// Alice and Bob serve a task of the owner's that has a slot in each period from 10 100 on, until 11 000.
    fn with(wait_ms: u64) -> (Self, Id) {
        let mut w = Self::of(&terms());
        for who in [ALICE, BOB] {
            w.offer(who, 2_000).unwrap();
        }
        let deal = w.begin(wait_ms).unwrap();
        for who in [ALICE, BOB] {
            w.act(who, Wish::Take { deal_id: deal, executor: who }).unwrap();
        }
        (w, deal)
    }
    fn question(&self) -> Question {
        Question { deal: told(self.at, vec![contract::Source::Account { owner: ME, resource_id: ASSET }]), shown: Vec::new() }
    }
    fn mine(&self, signers: &[Id], notes_of: &[Id]) -> Mine {
        let reads = notes_of.iter().map(|leaf| ShownRead { at: CHECKERS, key: note_key(leaf).into(), value: self.notes.get(leaf).map(|n| n.as_slice().into()) });
        Mine { me: ME, reads: reads.collect(), brings: None, signers: signers.to_vec() }
    }
    fn ask_of(&mut self, signers: &[Id], wish: &Wish, notes_of: &[Id]) -> Result<Paid, u32> {
        let before = host::ROWS.with_borrow(Clone::clone);
        let word = match run(wish.clone(), &self.question(), &self.mine(signers, notes_of), &mut State::own()) {
            Ok(word) => word,
            Err(No(code)) => {
                host::ROWS.set(before);
                return Err(code);
            }
        };
        for w in &word.wants {
            assert_eq!((w.of, w.to), (ASSET, ME));
            self.held += w.amount.low();
        }
        let mut paid = Paid::new();
        for g in &word.gives {
            let To::Account { owner } = &g.to else { panic!("nothing is destroyed") };
            assert!(g.owed && g.from == 0);
            *paid.entry(*owner).or_default() += g.amount.low();
            self.held -= g.amount.low();
        }
        self.sound();
        Ok(paid)
    }
    fn act(&mut self, who: Id, wish: Wish) -> Result<Paid, u32> {
        self.ask_of(&[who], &wish, &[])
    }
    fn offer(&mut self, executor: Id, bond: u64) -> Result<Paid, u32> {
        self.act(executor, Wish::Offer { kem_key: vec![9; KEY_BYTES].into(), deposit: Amount::of(bond), executor, least_each: Amount::of(1), least_price: Amount::of(1) })
    }
    /// A slot costs 10: 7 for its units and 3 beside.
    fn begin(&mut self, wait_ms: u64) -> Result<Id, u32> {
        self.act(OWNER, Wish::Begin {
            task: TASK, aside: Amount::of(200), owner: OWNER, price: Amount::of(7), seats: vec![ALICE, BOB], escrow: Amount::of(500), may_pay: Some(may_pay(wait_ms)), every_ms: 100, first_ms: 10_100,
            grace_ms: 200, per_slot: Amount::of(3), until_ms: 11_000, max_units: UNIT,
        })?;
        Ok(deal_id(&ME, &OWNER, &TASK))
    }
    /// The executor's beat of a period, with these runs. Slot `n` is due in period 101 + n.
    fn beat(&mut self, who: Id, period: u64, runs: &[(u64, Opening)]) -> Result<Paid, u32> {
        let mut leaves: Vec<Id> = runs.iter().map(|(n, o)| leaf_of(&TASK, *n, o)).collect();
        leaves.sort();
        let (store, tree) = list(&leaves);
        let root = store.digest(tree);
        self.files.insert((who, period), leaves);
        self.at = self.at.max((period + 1) * BEAT);
        self.act(who, Wish::Beat { root, count: runs.len() as u64, period, executor: who, file_hash: FILE })
    }
    /// Honest beats of the slots `from..to`, by seat 0.
    fn beats(&mut self, from: u64, to: u64) {
        for n in from..to {
            self.beat(ALICE, 101 + n, &[(n, opening(n, RIGHT, NO_ACT))]).unwrap();
        }
    }
    fn bill(&mut self, who: Id, deal: Id, first: u64, after: u64) -> Result<Id, u32> {
        self.act(who, Wish::Bill { lines: vec![Line { after, first, units: UNIT, deal_id: deal }], executor: who })?;
        Ok(line_id(&deal, u64::from(who == BOB), first))
    }
    fn ask(&mut self, who: Id, item: Id, slot: u64) -> Result<Paid, u32> {
        self.act(who, Wish::Question { slot, asker: who, item_id: item })
    }
    fn answer(&mut self, asker: Id, item: Id, who: Id, period: u64, n: u64, o: Opening) -> Result<Paid, u32> {
        let (leaves, leaf) = (&self.files[&(who, period)], leaf_of(&TASK, n, &o));
        let index = leaves.iter().position(|l| *l == leaf).unwrap_or(0);
        let (mut store, tree) = list(leaves);
        let proof = store.prove(tree, &[layout::number(index as i64)], false).unwrap();
        self.ask_of(&[], &Wish::Answer { asker, index: index as u64, proof: proof.into(), item_id: item, opening: o }, &[])
    }
    fn pay(&mut self, who: Id, deal: Id, slot: u64, amount: u64) -> Result<(Id, Opening), (u32, Paid)> {
        let o = opening(slot, RIGHT, act_hash(&TASK, slot, &SHOP, u128::from(amount)));
        let paid = self.act(who, Wish::Pay { slot, payee: SHOP, amount: Amount::of(amount), deal_id: deal, opening: o.clone(), executor: who }).map_err(|no| (no, Paid::new()))?;
        assert!(paid.is_empty() || paid == Paid::from([(SHOP, u128::from(amount))]));
        Ok((act_id(&deal, slot), o))
    }
    fn settle(&mut self, item: Id, notes_of: &[Id]) -> Result<Paid, u32> {
        self.ask_of(&[], &Wish::Settle { item_id: item }, notes_of)
    }
    fn exec(&self, id: &Id) -> Exec {
        exec(&State::own(), id).unwrap()
    }
    /// What holds after every entry: the account has just what its rows say, and each bond just the locks of the bills and acts that are open.
    fn sound(&self) {
        let (mut owed, mut locks, mut open) = (0, Paid::new(), BTreeMap::<Id, u64>::new());
        for (_, row) in rows(b"item/") {
            let i: Item = decode(&row).unwrap();
            owed += i.pay.low();
            for a in &i.asks {
                owed += 5 + a.bond.low();
            }
            *locks.entry(i.executor).or_default() += i.locked.low();
            *open.entry(i.deal).or_default() += 1;
        }
        for (id, row) in rows(b"deal/") {
            let d: Deal = decode(&row).unwrap();
            owed += d.escrow.low() + d.aside.low();
            assert_eq!(d.open, open.remove(&Id::try_from(id.as_slice()).unwrap()).unwrap_or(0));
        }
        for (id, row) in rows(b"exec/") {
            let x: Exec = decode(&row).unwrap();
            assert!(x.locked <= x.bond);
            assert_eq!(x.locked.low(), locks.remove(&Id::try_from(id.as_slice()).unwrap()).unwrap_or(0));
            owed += x.bond.low();
        }
        assert!(locks.is_empty() && open.is_empty());
        assert_eq!(self.held, owed);
    }
}
fn list(leaves: &[Id]) -> (Store, Tree) {
    let mut store = Store::with_most(1 << 12);
    let tree = store.build(&encode(&leaves.to_vec()), None).unwrap();
    (store, tree)
}
/// What the money book tells.
type Told = <Question as std::ops::Deref>::Target;
fn told(at_ms: u64, from: Vec<contract::Source>) -> Told {
    Told {
        tx: [0; 32], log: [0; 32], asks: Vec::new(), at_ms, from, plan: [0; 32], gives: Vec::new(), wants: Vec::new(), domain: DomainId::new("/").unwrap(), defined: Vec::new(), statements: Vec::new(),
    }
}
/// The rows under a prefix, by what comes after it.
fn rows(prefix: &[u8]) -> Vec<(Vec<u8>, Rc<[u8]>)> {
    // A path of one step: how many, how long it is, and a byte for what kind of key it is
    let key = |path: &[u8]| path[9..].strip_prefix(prefix).map(<[u8]>::to_vec);
    host::ROWS.with_borrow(|rows| rows.iter().filter_map(|(path, value)| Some((key(path)?, decode(value).unwrap()))).collect())
}
fn paid(of: &[(Id, u128)]) -> Result<Paid, u32> {
    Ok(of.iter().copied().collect())
}

#[test]
fn it_begins_only_with_terms_that_hold() {
    let w = World::of(&terms());
    for broken in [
        Terms { beat_ms: 0, ..terms() },
        Terms { verdict_ms: 0, ..terms() },
        Terms { finder_bps: 10_001, ..terms() },
        Terms { challenge_bond_bps: 9_999, ..terms() },
        Terms { max_slashes: 0, ..terms() },
        // Questions can be asked for longer than the beats are there
        Terms { keep: 10, ..terms() },
        Terms { judge_fee: Amount::from_u128(MOST + 1), ..terms() },
    ] {
        assert_eq!(begin(broken.clone(), &w.question(), &w.mine(&[], &[]), &mut State::own()), Err(MALFORMED));
    }
}

#[test]
fn a_bill_stands_and_what_is_left_goes_back() {
    let (mut w, deal) = World::with(0);
    w.beats(0, 5);
    // The beat of slot 4 (period 105) was written in 106, which has to be over first
    assert_eq!(w.bill(ALICE, deal, 0, 5), Err(8));
    w.at = 10_700;
    assert_eq!(w.bill(ALICE, deal, 0, 6), Err(8));
    assert_eq!(w.bill(OTHER, deal, 0, 5), Err(3));
    let item = w.bill(ALICE, deal, 0, 5).unwrap();
    assert_eq!(w.bill(ALICE, deal, 4, 5), Err(7));
    assert_eq!(w.exec(&ALICE).locked, Amount::of(100));
    w.at += 399;
    assert_eq!(w.settle(item, &[]), Err(8));
    w.at += 1;
    assert_eq!(w.settle(item, &[]), paid(&[(ALICE, 50)]));
    assert_eq!(w.settle(item, &[]), Err(4));
    let x = w.exec(&ALICE);
    assert_eq!((x.completed, x.slashes, x.locked), (5, 0, Amount::ZERO));
    w.at = 12_999;
    assert_eq!(w.act(OTHER, Wish::Finish { deal_id: deal }), Err(8));
    w.at = 13_000;
    assert_eq!(w.act(OTHER, Wish::Finish { deal_id: deal }), paid(&[(OWNER, 650)]));
    // A deal comes once
    assert_eq!(w.begin(0), Err(2));
    w.at = 10_000;
    assert_eq!(w.begin(0), Err(7));
}

#[test]
fn a_standby_is_paid_where_nothing_came_before_it() {
    let (mut w, deal) = World::with(0);
    // Slot 0 is Alice's. Nothing of hers comes for slot 1, so Bob, whose turn begins two periods later, has it
    w.beats(0, 1);
    assert_eq!(w.beat(BOB, 104, &[(0, opening(0, RIGHT, NO_ACT)), (1, opening(1, RIGHT, NO_ACT))]), paid(&[]));
    w.at = 10_600;
    assert_eq!(w.bill(BOB, deal, 0, 1), Err(12));
    assert_eq!(w.bill(ALICE, deal, 1, 2), Err(12));
    let item = w.bill(BOB, deal, 1, 2).unwrap();
    assert!(w.bill(ALICE, deal, 0, 1).is_ok());
    w.at += 400;
    assert_eq!(w.settle(item, &[]), paid(&[(BOB, 10)]));
}

#[test]
fn a_seat_counts_from_when_it_took_the_task_until_it_left() {
    let mut w = World::of(&terms());
    w.offer(ALICE, 1_000).unwrap();
    assert_eq!(w.begin(0), Err(4));
    w.offer(BOB, 1_000).unwrap();
    let deal = w.begin(0).unwrap();
    // Alice has beats, for whoever else, but never took this. So she isn't in Bob's way
    w.act(BOB, Wish::Take { deal_id: deal, executor: BOB }).unwrap();
    assert_eq!(w.act(BOB, Wish::Take { deal_id: deal, executor: BOB }), Err(7));
    w.beats(0, 2);
    w.at = 10_350;
    w.act(BOB, Wish::Leave { deal_id: deal, executor: BOB }).unwrap();
    w.beat(BOB, 103, &[(0, opening(0, RIGHT, NO_ACT))]).unwrap();
    w.beat(BOB, 106, &[(3, opening(3, RIGHT, NO_ACT))]).unwrap();
    w.at = 10_900;
    assert_eq!(w.bill(ALICE, deal, 0, 1), Err(12));
    assert!(w.bill(BOB, deal, 0, 1).is_ok());
    // Slot 3 was due at 10 400, after Bob had left
    assert_eq!(w.bill(BOB, deal, 3, 4), Err(12));
    assert_eq!(w.act(BOB, Wish::Take { deal_id: deal, executor: BOB }), Err(7));
}

#[test]
fn a_question_that_nobody_answers_takes_the_whole_line() {
    let (mut w, deal) = World::with(0);
    w.beats(0, 5);
    w.at = 10_700;
    let item = w.bill(ALICE, deal, 0, 5).unwrap();
    assert_eq!(w.ask(OTHER, item, 2), Err(3));
    assert_eq!(w.ask(ALICE, item, 2), Err(3));
    assert_eq!(w.ask(BOB, item, 5), Err(2));
    w.ask(BOB, item, 2).unwrap();
    assert_eq!(w.ask(BOB, item, 3), Err(7));
    w.at += 299;
    assert_eq!(w.settle(item, &[]), Err(8));
    w.at += 1;
    assert_eq!(w.answer(BOB, item, ALICE, 103, 2, opening(2, RIGHT, NO_ACT)), Err(9));
    // A quarter of the bond is Bob's, who has the fee back. The rest and the pay are the owner's
    assert_eq!(w.settle(item, &[]), paid(&[(BOB, 30), (OWNER, 125)]));
    let x = w.exec(&ALICE);
    assert_eq!((x.bond, x.slashes, x.completed), (Amount::of(1_900), 1, 0));
}

#[test]
fn what_was_run_can_be_shown() {
    let (mut w, deal) = World::with(0);
    w.beats(0, 5);
    w.at = 10_700;
    let item = w.bill(ALICE, deal, 0, 5).unwrap();
    w.ask(OWNER, item, 2).unwrap();
    w.ask(CHECKERS, item, 0).unwrap();
    // Another result, another slot's run, or fewer units than the bill counts
    assert_eq!(w.answer(OWNER, item, ALICE, 103, 2, opening(2, 1, NO_ACT)), Err(2));
    assert_eq!(w.answer(OWNER, item, ALICE, 102, 1, opening(1, RIGHT, NO_ACT)), Err(2));
    assert_eq!(w.answer(OWNER, item, ALICE, 103, 2, Opening { units: UNIT - 1, ..opening(2, RIGHT, NO_ACT) }), Err(2));
    w.answer(OWNER, item, ALICE, 103, 2, opening(2, RIGHT, NO_ACT)).unwrap();
    w.answer(CHECKERS, item, ALICE, 101, 0, opening(0, RIGHT, NO_ACT)).unwrap();
    assert_eq!(w.answer(OWNER, item, ALICE, 103, 2, opening(2, RIGHT, NO_ACT)), Err(4));
    w.at += 400;
    assert_eq!(w.settle(item, &[]), paid(&[(ALICE, 60)]));
}

#[test]
fn a_leaf_among_many_is_found() {
    let (mut w, deal) = World::with(0);
    // Two slots and the runs of others stand in one beat
    let others: Vec<(u64, Opening)> = (50..90).map(|n| (n, opening(n, RIGHT, NO_ACT))).collect();
    let runs: Vec<(u64, Opening)> = [(0, opening(0, RIGHT, NO_ACT))].into_iter().chain(others).collect();
    w.beat(ALICE, 101, &runs).unwrap();
    w.at = 10_300;
    let item = w.bill(ALICE, deal, 0, 1).unwrap();
    w.ask(OWNER, item, 0).unwrap();
    assert!(w.answer(OWNER, item, ALICE, 101, 0, opening(0, RIGHT, NO_ACT)).is_ok());
}

/// Billed, asked for slot 2, shown with this result, and challenged.
fn challenged(result: u8) -> (World, Id, Id) {
    let (mut w, deal) = World::with(0);
    let o = opening(2, result, NO_ACT);
    w.beats(0, 2);
    w.beat(ALICE, 103, &[(2, o.clone())]).unwrap();
    w.at = 10_500;
    let item = w.bill(ALICE, deal, 0, 3).unwrap();
    w.ask(OWNER, item, 2).unwrap();
    assert_eq!(w.act(OWNER, Wish::Challenge { asker: OWNER, item_id: item }), Err(7));
    w.answer(OWNER, item, ALICE, 103, 2, o.clone()).unwrap();
    w.act(OWNER, Wish::Challenge { asker: OWNER, item_id: item }).unwrap();
    (w, item, leaf_of(&TASK, 2, &o))
}
fn note(result: u8) -> Vec<u8> {
    claim_of(&opening(2, result, NO_ACT)).to_vec()
}
#[test]
fn the_checkers_decide() {
    // Wrong: the judges have their fee of the bond of 60, the owner the rest with all that they put up
    let (mut w, item, leaf) = challenged(1);
    assert_eq!(w.settle(item, &[]), Err(1));
    assert_eq!(w.settle(item, &[leaf]), Err(8));
    w.notes.insert(leaf, note(RIGHT));
    assert_eq!(w.settle(item, &[leaf]), paid(&[(CHECKERS, 20), (OWNER, 30 + 40 + 30), (ALICE, 5)]));
    assert_eq!(w.exec(&ALICE).slashes, 1);
    // Right: whoever challenged pays
    let (mut w, item, leaf) = challenged(RIGHT);
    w.notes.insert(leaf, note(RIGHT));
    w.at += 400;
    assert_eq!(w.settle(item, &[leaf]), paid(&[(CHECKERS, 20), (ALICE, 30 + 5 + 10)]));
    // They say nothing: the pay goes home, and the challenger's bond is the executor's
    let (mut w, item, leaf) = challenged(RIGHT);
    w.at += 500;
    assert_eq!(w.settle(item, &[leaf]), paid(&[(OWNER, 30), (ALICE, 35)]));
    let x = w.exec(&ALICE);
    assert_eq!((x.bond, x.locked, x.slashes), (Amount::of(2_000), Amount::ZERO, 0));
}

#[test]
fn each_bill_has_a_bond_of_its_own() {
    let mut w = World::of(&terms());
    w.offer(ALICE, 90).unwrap();
    w.offer(BOB, 90).unwrap();
    let deal = w.begin(0).unwrap();
    w.act(ALICE, Wish::Take { deal_id: deal, executor: ALICE }).unwrap();
    w.beats(0, 5);
    w.at = 10_700;
    let item = w.bill(ALICE, deal, 0, 4).unwrap();
    assert_eq!(w.bill(ALICE, deal, 4, 5), Err(6));
    assert_eq!(w.act(ALICE, Wish::Withdraw { amount: Amount::of(11), executor: ALICE }), Err(6));
    w.at += 400;
    w.settle(item, &[]).unwrap();
    assert!(w.bill(ALICE, deal, 4, 5).is_ok());
}

#[test]
fn a_beat_comes_once_in_its_time_and_with_its_file() {
    let (mut w, _) = World::with(0);
    w.at = 10_250;
    let of = |period, count, file_hash| Wish::Beat { root: [1; 32], count, period, executor: ALICE, file_hash };
    assert_eq!(w.act(ALICE, of(102, 1, FILE)), Err(8));
    assert_eq!(w.act(ALICE, of(100, 1, FILE)), Err(9));
    assert_eq!(w.act(ALICE, of(101, 0, FILE)), Err(2));
    assert_eq!(w.act(ALICE, of(101, 1, [1; 32])), Err(2));
    assert!(w.act(ALICE, of(101, 1, FILE)).is_ok());
    assert_eq!(w.act(ALICE, of(101, 1, FILE)), Err(7));
}

#[test]
fn an_act_pays_once_and_within_its_limits() {
    let (mut w, deal) = World::with(0);
    w.at = 10_110;
    assert_eq!(w.pay(BOB, deal, 0, 40).unwrap_err().0, 8);
    let (_, _) = w.pay(ALICE, deal, 0, 40).unwrap();
    assert_eq!(w.pay(ALICE, deal, 0, 10).unwrap_err().0, 7);
    assert_eq!(w.pay(ALICE, deal, 1, 10).unwrap_err().0, 8);
    w.at = 10_210;
    // 60 in a period, 100 in all
    assert_eq!(w.pay(ALICE, deal, 1, 21).unwrap_err().0, 10);
    w.pay(ALICE, deal, 1, 20).unwrap();
    w.at = 10_460;
    assert_eq!(w.pay(ALICE, deal, 2, 1).unwrap_err().0, 9);
    w.at = 11_000;
    assert_eq!(w.pay(ALICE, deal, 9, 41).unwrap_err().0, 10);
    w.pay(ALICE, deal, 9, 40).unwrap();
    // Nobody is paid whom the task doesn't name, and not without the run that says so
    let o = opening(9, RIGHT, act_hash(&TASK, 9, &OTHER, 1));
    assert_eq!(w.act(ALICE, Wish::Pay { slot: 9, payee: OTHER, amount: Amount::of(1), deal_id: deal, opening: o, executor: ALICE }), Err(11));
}

#[test]
fn an_act_without_its_run_costs_the_bond() {
    let (mut w, deal) = World::with(0);
    w.at = 10_110;
    let (item, o) = w.pay(ALICE, deal, 0, 40).unwrap();
    assert_eq!(w.exec(&ALICE).locked, Amount::of(80));
    w.ask(OWNER, item, 0).unwrap();
    // Her beat of that period has another run
    w.beat(ALICE, 101, &[(0, opening(0, RIGHT, NO_ACT))]).unwrap();
    assert_eq!(w.answer(OWNER, item, ALICE, 101, 0, opening(0, RIGHT, NO_ACT)), Err(2));
    assert_eq!(w.answer(OWNER, item, ALICE, 101, 0, o), Err(2));
    // Until the beat had to be there nobody waits for an answer: 10 300 and 300 after it
    w.at = 10_599;
    assert_eq!(w.settle(item, &[]), Err(8));
    w.at = 10_600;
    assert_eq!(w.settle(item, &[]), paid(&[(OWNER, 85)]));
}

#[test]
fn an_act_that_waits_can_be_stopped() {
    let (mut w, deal) = World::with(50);
    w.at = 10_110;
    let (first, _) = w.pay(ALICE, deal, 0, 40).unwrap();
    assert_eq!(w.act(OTHER, Wish::CarryOut { item_id: first }), Err(8));
    assert_eq!(w.act(BOB, Wish::Stop { party: BOB, item_id: first }), Err(3));
    assert_eq!(w.act(OWNER, Wish::Stop { party: OWNER, item_id: first }), paid(&[(OWNER, 40)]));
    assert_eq!(w.pay(ALICE, deal, 0, 10).unwrap_err().0, 7);
    w.at = 10_210;
    let (second, o) = w.pay(ALICE, deal, 1, 20).unwrap();
    w.ask(OWNER, second, 1).unwrap();
    w.at = 10_260;
    assert_eq!(w.act(OWNER, Wish::Stop { party: OWNER, item_id: second }), Err(9));
    assert_eq!(w.act(OTHER, Wish::CarryOut { item_id: second }), Err(7));
    w.beat(ALICE, 102, &[(1, o.clone())]).unwrap();
    w.answer(OWNER, second, ALICE, 102, 1, o).unwrap();
    w.at += 400;
    assert_eq!(w.act(OTHER, Wish::CarryOut { item_id: second }), paid(&[(SHOP, 20)]));
    assert_eq!(w.act(OTHER, Wish::CarryOut { item_id: second }), Err(7));
    w.at = 10_900;
    assert_eq!(w.settle(second, &[]), paid(&[(ALICE, 5)]));
    assert_eq!(w.exec(&ALICE).locked, Amount::ZERO);
}

#[test]
fn whoever_loses_too_often_is_barred() {
    let (mut w, deal) = World::with(0);
    w.beats(0, 5);
    w.at = 10_700;
    for n in 0..2 {
        let item = w.bill(ALICE, deal, 2 * n, 2 * n + 1).unwrap();
        w.ask(OWNER, item, 2 * n).unwrap();
        w.at += 300;
        w.settle(item, &[]).unwrap();
    }
    assert_eq!(w.offer(ALICE, 1), Err(5));
    w.at = 11_000;
    assert_eq!(w.pay(ALICE, deal, 9, 1).unwrap_err().0, 5);
    // What she ran before is paid all the same, against a greater bond: 20 000 and twice 5 000 of 10 000
    w.bill(ALICE, deal, 4, 5).unwrap();
    assert_eq!(w.exec(&ALICE).locked, Amount::of(30));
}

#[test]
fn no_slot_after_the_end() {
    let (mut w, deal) = World::with(0);
    w.beats(0, 3);
    w.at = 10_450;
    assert_eq!(w.act(ALICE, Wish::End { deal_id: deal }), Err(3));
    w.act(OWNER, Wish::End { deal_id: deal }).unwrap();
    w.beat(ALICE, 104, &[(3, opening(3, RIGHT, NO_ACT))]).unwrap();
    w.beat(ALICE, 105, &[(4, opening(4, RIGHT, NO_ACT))]).unwrap();
    w.at = 10_700;
    assert_eq!(w.bill(ALICE, deal, 0, 5), Err(12));
    let item = w.bill(ALICE, deal, 0, 4).unwrap();
    w.at = 12_450;
    assert_eq!(w.act(OWNER, Wish::Finish { deal_id: deal }), Err(7));
    w.settle(item, &[]).unwrap();
    assert_eq!(w.act(OWNER, Wish::Finish { deal_id: deal }), paid(&[(OWNER, 660)]));
}

#[test]
fn the_names_and_hashes_of_others() {
    assert_eq!(note_key(&[0; 32]), b"note/result/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=");
    assert_eq!(act_hash(&TASK, 3, &SHOP, 12), prefixed("chronolog-task-act/v1\0", format!("{{\"n\":3,\"task\":\"{}\",\"what\":{{\"amount\":\"12\",\"kind\":\"pay\",\"to\":\"{}\"}}}}", "ee".repeat(32), "04".repeat(32)).as_bytes()));
}
