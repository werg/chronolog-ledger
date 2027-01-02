//! The contract on a market of its own, with Chronolog's host words over a map. What `compute_sla` decides is tested and proved there.
use super::*;
use contract::decode;
use contract::{encode, DomainId, ShownRead};
use std::collections::BTreeMap;

/// Chronolog's words for a topic's state, as far as a contract uses them here.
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
}

const ME: Id = [0xaa; 32];
const ASSET: Id = [0xbb; 32];
const CHECKERS: Id = [0xcc; 32];
const BUYER: Id = [1; 32];
const EXECUTOR: Id = [2; 32];
const OTHER: Id = [3; 32];
const UNIT: u64 = 1_000_000_000;
const NONCE: Id = [7; 32];
const OUTPUT: Id = [8; 32];
fn peer(n: u8) -> Id {
    [100 + n; 32]
}
fn right() -> Claim {
    claim_of(&[5; 32], UNIT)
}
fn wrong() -> Claim {
    claim_of(&[6; 32], UNIT)
}

fn market() -> Market {
    Market {
        asset: ASSET, open_ms: 20, show_ms: 30, take_ms: 10, toss_ms: 15, bond_bps: 80_000, miss_bps: 1_000, checkers: CHECKERS, judge_fee: Amount::of(200), window_ms: 40,
        finder_bps: 2_500, verdict_ms: 50, max_slashes: 2, check_pay_bps: 10_000, challenge_bond_bps: 10_000,
    }
}
struct World {
    at: u64,
    /// What the market's account has.
    held: u128,
    notes: BTreeMap<Id, Vec<u8>>,
}
type Paid = BTreeMap<Id, u128>;
impl World {
    fn of(cfg: &Market) -> Self {
        host::ROWS.take();
        let w = Self { at: 1_000, held: 0, notes: BTreeMap::new() };
        begin(cfg.clone(), &w.question(), &w.mine(&[], None), &mut State::own()).expect("it begins");
        w
    }
    /// A market with one executor, and so many others who check.
    fn with(peers: u8) -> Self {
        Self::where_they_have(peers, 10_000, 1_000, &market())
    }
    fn where_they_have(peers: u8, executor: u64, each: u64, cfg: &Market) -> Self {
        let mut w = Self::of(cfg);
        w.offer(EXECUTOR, executor, false).unwrap();
        for n in 0..peers {
            w.offer(peer(n), each, true).unwrap();
        }
        w
    }
    fn question(&self) -> Question {
        let from = vec![contract::Source::Account { owner: ME, resource_id: ASSET }];
        Question { deal: told(self.at, from), shown: Vec::new() }
    }
    fn mine(&self, signers: &[Id], note_of: Option<&Id>) -> Mine {
        let reads = note_of.map(|job| ShownRead { at: CHECKERS, key: note_key(job).into(), value: self.notes.get(job).map(|n| n.as_slice().into()) });
        Mine { me: ME, reads: reads.into_iter().collect(), brings: None, signers: signers.to_vec() }
    }
    fn ask_of(&mut self, signers: &[Id], wish: &Wish, note_of: Option<&Id>) -> Result<Paid, u32> {
        let before = host::ROWS.with_borrow(Clone::clone);
        let word = match run(wish.clone(), &self.question(), &self.mine(signers, note_of), &mut State::own()) {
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
        self.ask_of(&[who], &wish, None)
    }
    fn settle(&mut self, job: Id) -> Result<Paid, u32> {
        self.ask_of(&[], &Wish::Settle { job_id: job }, Some(&job))
    }
    fn offer(&mut self, executor: Id, bond: u64, checks: bool) -> Result<Paid, u32> {
        self.act(executor, Wish::Offer { kem_key: vec![9; KEY_BYTES].into(), deposit: Amount::of(bond), checks, executor, longest_ms: 1_000, least_price: Amount::of(1) })
    }
    fn ask(&mut self, how: impl FnOnce(&mut Asked)) -> Result<Id, u32> {
        let number = State::own().get::<u64>(&buyer_key(&BUYER)).unwrap().unwrap_or(0);
        let mut a = Asked { buyer: BUYER, number, peers: 0, chance_bps: 10_000, wait: 0, sealed: true, escrow: 100, price: 100, max_units: UNIT, for_ms: 1_000 };
        how(&mut a);
        let job = job_id(&ME, &a.buyer, a.number);
        self.act(a.buyer, Wish::Ask {
            coin_hash: coin_hash(&coin(&job)), wait: a.wait, work: [11; 32], buyer: a.buyer, peers: a.peers, price: Amount::of(a.price), escrow: Amount::of(a.escrow), late_ms: 500, number: a.number,
            sealed: a.sealed, late_bps: 1_000, request: [12; 32], executor: EXECUTOR, max_units: a.max_units, chance_bps: a.chance_bps, deadline_ms: self.at + a.for_ms,
        })?;
        Ok(job)
    }
    fn claim(&mut self, job: Id, claim: &Claim) -> Result<Paid, u32> {
        self.act(EXECUTOR, Wish::Claim { job_id: job, said: said_hash(&job, &EXECUTOR, claim, &OUTPUT, &NONCE) })
    }
    fn toss(&mut self, job: Id) -> Result<Paid, u32> {
        self.ask_of(&[], &Wish::Toss { job_id: job, secret: coin(&job) }, None)
    }
    fn open(&mut self, job: Id) -> Result<Paid, u32> {
        self.act(EXECUTOR, Wish::Open { job_id: job, party: EXECUTOR, opening: [13; 32] })
    }
    fn report(&mut self, job: Id, peer: Id, claim: &Claim) -> Result<Paid, u32> {
        self.act(peer, Wish::Report { job_id: job, peer, said: said_hash(&job, &peer, claim, &[0; 32], &NONCE) })
    }
    fn show(&mut self, job: Id, who: Id, claim: &Claim, delivered: Option<bool>) -> Result<Paid, u32> {
        let (result, units) = (claim[..32].try_into().unwrap(), u64::from_be_bytes(claim[32..].try_into().unwrap()));
        self.act(who, Wish::Show { job_id: job, party: who, nonce: NONCE, units, output: delivered.is_none().then_some(OUTPUT), result, delivered })
    }
    /// Claimed, drawn, opened, reported and shown by the executor.
    fn until_seen(&mut self, claim: &Claim, says: &[Claim]) -> (Id, Vec<Id>) {
        let job = self.ask(|a| a.peers = says.len() as u64).unwrap();
        self.claim(job, claim).unwrap();
        self.toss(job).unwrap();
        self.open(job).unwrap();
        let drawn: Vec<Id> = self.job(&job).drawn.iter().map(|p| p.who).collect();
        assert_eq!(drawn.len(), says.len());
        for (who, says) in drawn.iter().zip(says) {
            self.report(job, *who, says).unwrap();
        }
        self.show(job, EXECUTOR, claim, None).unwrap();
        (job, drawn)
    }
    fn until_heard(&mut self, claim: &Claim, says: &[Claim]) -> (Id, Vec<Id>) {
        let (job, drawn) = self.until_seen(claim, says);
        for (who, says) in drawn.iter().zip(says) {
            self.show(job, *who, says, Some(true)).unwrap();
        }
        (job, drawn)
    }
    fn until_shown(&mut self, claim: &Claim) -> Id {
        let job = self.ask(|_| ()).unwrap();
        self.claim(job, claim).unwrap();
        self.show(job, EXECUTOR, claim, None).unwrap();
        job
    }
    fn exec(&self, id: &Id) -> Exec {
        exec(&State::own(), id).unwrap()
    }
    fn job(&self, id: &Id) -> Job {
        job(&State::own(), id).unwrap()
    }
    fn jobs(&self) -> Vec<Id> {
        rows(b"job/").into_iter().map(|(id, _)| id.try_into().unwrap()).collect()
    }
    /// What holds after every entry: the account has just what its rows say, and each bond just the locks of the jobs that are open.
    fn sound(&self) {
        let cfg = market();
        let (mut owed, mut locks, mut checks) = (0, Paid::new(), BTreeMap::<Id, u64>::new());
        for (_, row) in rows(b"job/") {
            let j: Job = decode(&row).unwrap();
            owed += j.escrow.low() + j.check_pay.low() * u128::from(j.peers) + j.challenge.as_ref().map_or(0, |c| c.bond.low());
            *locks.entry(j.executor).or_default() += j.locked.low();
            for p in &j.drawn {
                *locks.entry(p.who).or_default() += cfg.stake(&j);
                *checks.entry(p.who).or_default() += 1;
            }
        }
        let mut listed = 0;
        for (id, row) in rows(b"exec/") {
            let (id, x): (Id, Exec) = (id.try_into().unwrap(), decode(&row).unwrap());
            assert!(x.locked <= x.bond);
            assert_eq!(x.locked.low(), locks.remove(&id).unwrap_or(0));
            assert_eq!(x.drawn, checks.remove(&id).unwrap_or(0));
            owed += x.bond.low();
            if let Some(slot) = x.slot {
                listed += 1;
                assert_eq!(State::own().get::<Id>(&peer_key(slot)).unwrap(), Some(id));
            }
        }
        assert!(locks.is_empty() && checks.is_empty());
        assert_eq!(rows(b"peer/").len() as u64, listed);
        assert_eq!(State::own().get::<u64>(PEERS).unwrap().unwrap_or(0), listed);
        assert_eq!(self.held, owed);
    }
}
struct Asked {
    buyer: Id,
    number: u64,
    peers: u64,
    chance_bps: u64,
    wait: u32,
    sealed: bool,
    escrow: u64,
    price: u64,
    max_units: u64,
    for_ms: u64,
}
fn coin(job: &Id) -> Id {
    prefixed("a coin for the test", job)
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
fn it_begins_only_with_times_and_shares_that_hold() {
    let w = World::of(&market());
    for broken in [
        Market { open_ms: 0, ..market() },
        Market { verdict_ms: 0, ..market() },
        Market { finder_bps: 10_001, ..market() },
        Market { miss_bps: 10_001, ..market() },
        Market { challenge_bond_bps: 9_999, ..market() },
        Market { max_slashes: 0, ..market() },
        Market { judge_fee: Amount::from_u128(MOST + 1), ..market() },
    ] {
        assert_eq!(begin(broken.clone(), &w.question(), &w.mine(&[], None), &mut State::own()), Err(MALFORMED));
    }
}

#[test]
fn the_judges_note_has_the_name_that_the_kit_gives_it() {
    assert_eq!(note_key(&[0; 32]), b"note/result/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=");
    assert_eq!(note_key(&[0xff; 32]), b"note/result///////////////////////////////////////////8=");
}

#[test]
fn a_job_without_a_draw() {
    let mut w = World::with(0);
    let job = w.until_shown(&right());
    w.at += 39;
    assert_eq!(w.settle(job), Err(8));
    w.at += 1;
    assert_eq!(w.settle(job), paid(&[(EXECUTOR, 100)]));
    assert_eq!(w.settle(job), Err(4));
    let x = w.exec(&EXECUTOR);
    assert_eq!((x.completed, x.checked, x.late, x.slashes, x.locked), (1, 0, 0, 0, Amount::ZERO));
    // Late: a tenth of the pay goes back
    let job = w.ask(|_| ()).unwrap();
    w.at += 501;
    w.claim(job, &right()).unwrap();
    w.show(job, EXECUTOR, &right(), None).unwrap();
    w.at += 40;
    assert_eq!(w.settle(job), paid(&[(EXECUTOR, 90), (BUYER, 10)]));
    assert_eq!(w.exec(&EXECUTOR).late, 1);
}

#[test]
fn a_coin_that_is_kept_back_costs_the_pay_for_the_check() {
    let mut w = World::with(2);
    let job = w.ask(|a| a.peers = 1).unwrap();
    w.claim(job, &right()).unwrap();
    assert_eq!(w.show(job, EXECUTOR, &right(), None), Err(8));
    w.at += 15;
    assert_eq!(w.toss(job), Err(9));
    w.show(job, EXECUTOR, &right(), None).unwrap();
    w.at += 40;
    assert_eq!(w.settle(job), paid(&[(EXECUTOR, 200)]));
    // Tossed, and nobody is there to check: the pay for it comes back
    let mut w = World::with(0);
    let job = w.ask(|a| a.peers = 1).unwrap();
    w.claim(job, &right()).unwrap();
    w.toss(job).unwrap();
    w.show(job, EXECUTOR, &right(), None).unwrap();
    w.at += 40;
    assert_eq!(w.settle(job), paid(&[(EXECUTOR, 100), (BUYER, 100)]));
}

#[test]
fn those_who_were_drawn_agree() {
    let mut w = World::with(2);
    let (job, drawn) = w.until_heard(&right(), &[right(), right()]);
    assert_eq!(w.settle(job), paid(&[(EXECUTOR, 100), (drawn[0], 100), (drawn[1], 100)]));
    assert_eq!((w.exec(&EXECUTOR).checked, w.exec(&drawn[0]).bond), (1, Amount::of(1_000)));
    // One reports and doesn't show, one does neither
    let job = w.ask(|a| a.peers = 2).unwrap();
    w.claim(job, &right()).unwrap();
    w.toss(job).unwrap();
    w.open(job).unwrap();
    let who = w.job(&job).drawn[0].who;
    w.report(job, who, &right()).unwrap();
    assert_eq!(w.show(job, EXECUTOR, &right(), None), Err(8));
    w.at += 1_020;
    w.show(job, EXECUTOR, &right(), None).unwrap();
    w.at += 30;
    assert_eq!(w.settle(job), Err(8));
    w.at += 40;
    assert_eq!(w.settle(job), paid(&[(EXECUTOR, 100), (BUYER, 260)]));
    assert_eq!(w.exec(&who).bond, Amount::of(970));
}

#[test]
fn the_judges_decide() {
    // A claim that was made up, and one of the two found out
    let mut w = World::with(2);
    let (job, drawn) = w.until_heard(&wrong(), &[right(), wrong()]);
    assert_eq!(w.ask_of(&[], &Wish::Settle { job_id: job }, None), Err(1));
    assert_eq!(w.settle(job), Err(8));
    w.notes.insert(job, right().to_vec());
    assert_eq!(w.ask_of(&[], &Wish::Settle { job_id: job }, None), Err(1));
    assert_eq!(w.settle(job), paid(&[(CHECKERS, 400), (drawn[0], 250), (BUYER, 750)]));
    assert_eq!((w.exec(&EXECUTOR).bond, w.exec(&EXECUTOR).slashes, w.exec(&drawn[1]).bond), (Amount::of(9_200), 1, Amount::of(700)));
    // A lie about an honest one
    let (job, drawn) = w.until_heard(&right(), &[wrong()]);
    w.notes.insert(job, right().to_vec());
    assert_eq!(w.settle(job), paid(&[(CHECKERS, 200), (EXECUTOR, 200), (BUYER, 100)]));
    assert_eq!((w.exec(&EXECUTOR).bond, w.exec(&EXECUTOR).checked), (Amount::of(9_200), 1));
    assert!(w.exec(&drawn[0]).bond < Amount::of(1_000));
}

#[test]
fn an_output_that_cant_be_had_or_opened() {
    let mut w = World::with(1);
    let (job, drawn) = w.until_seen(&right(), &[right()]);
    w.show(job, drawn[0], &right(), Some(false)).unwrap();
    w.notes.insert(job, vec![0xff; 40]);
    assert_eq!(w.settle(job), paid(&[(CHECKERS, 200), (drawn[0], 250), (BUYER, 550)]));
    // The opening was no good: the judges do that peer's work
    let (job, drawn) = w.until_heard(&right(), &[[0xee; 40]]);
    w.notes.insert(job, right().to_vec());
    assert_eq!(w.settle(job), paid(&[(CHECKERS, 100), (EXECUTOR, 100)]));
    assert_eq!(w.exec(&drawn[0]).locked, Amount::ZERO);
}

#[test]
fn judges_who_sleep() {
    let mut w = World::with(1);
    let (job, drawn) = w.until_heard(&right(), &[wrong()]);
    // What isn't 40 bytes says nothing
    w.notes.insert(job, vec![1; 39]);
    w.at += 49;
    assert_eq!(w.settle(job), Err(8));
    w.at += 1;
    assert_eq!(w.settle(job), paid(&[(BUYER, 100), (drawn[0], 100)]));
    let x = w.exec(&EXECUTOR);
    assert_eq!((x.bond, x.completed, x.slashes), (Amount::of(10_000), 0, 0));
    let job = w.until_shown(&right());
    w.act(BUYER, Wish::Challenge { job_id: job, challenger: BUYER }).unwrap();
    w.at += 50;
    assert_eq!(w.settle(job), paid(&[(BUYER, 100), (EXECUTOR, 200)]));
}

#[test]
fn anybody_else_challenges() {
    let mut w = World::with(0);
    let job = w.until_shown(&wrong());
    assert_eq!(w.act(EXECUTOR, Wish::Challenge { job_id: job, challenger: EXECUTOR }), Err(3));
    w.act(OTHER, Wish::Challenge { job_id: job, challenger: OTHER }).unwrap();
    assert_eq!(w.act(BUYER, Wish::Challenge { job_id: job, challenger: BUYER }), Err(7));
    w.notes.insert(job, right().to_vec());
    assert_eq!(w.settle(job), paid(&[(CHECKERS, 200), (OTHER, 350), (BUYER, 550)]));
    let job = w.until_shown(&right());
    w.act(OTHER, Wish::Challenge { job_id: job, challenger: OTHER }).unwrap();
    w.notes.insert(job, right().to_vec());
    assert_eq!(w.settle(job), paid(&[(CHECKERS, 200), (EXECUTOR, 100)]));
    let job = w.until_shown(&right());
    w.at += 40;
    assert_eq!(w.act(OTHER, Wish::Challenge { job_id: job, challenger: OTHER }), Err(9));
}

#[test]
fn the_judges_in_any_case() {
    let mut w = World::with(0);
    let job = w.ask(|a| a.wait = 1).unwrap();
    w.claim(job, &right()).unwrap();
    w.show(job, EXECUTOR, &right(), None).unwrap();
    assert_eq!(w.settle(job), Err(8));
    w.notes.insert(job, right().to_vec());
    assert_eq!(w.settle(job), paid(&[(EXECUTOR, 100)]));
    assert_eq!(w.exec(&EXECUTOR).checked, 1);
}

#[test]
fn the_buyer_asks_for_the_output_once_more() {
    let mut w = World::with(0);
    let job = w.until_shown(&right());
    w.at += 39;
    assert_eq!(w.act(OTHER, Wish::Missing { job_id: job }), Err(3));
    w.act(BUYER, Wish::Missing { job_id: job }).unwrap();
    w.at += 29;
    assert_eq!(w.settle(job), Err(8));
    assert_eq!(w.show(job, EXECUTOR, &wrong(), None), Err(2));
    w.show(job, EXECUTOR, &right(), None).unwrap();
    assert_eq!(w.act(BUYER, Wish::Missing { job_id: job }), Err(7));
    w.at += 39;
    assert_eq!(w.settle(job), Err(8));
    w.at += 1;
    assert_eq!(w.settle(job), paid(&[(EXECUTOR, 100)]));
    // No answer is no output
    let job = w.until_shown(&right());
    w.act(BUYER, Wish::Missing { job_id: job }).unwrap();
    w.at += 30;
    assert_eq!(w.show(job, EXECUTOR, &right(), None), Err(9));
    assert_eq!(w.settle(job), paid(&[(BUYER, 900)]));
    assert_eq!(w.exec(&EXECUTOR).slashes, 1);
}

#[test]
fn an_executor_who_isnt_there() {
    // Never claimed
    let mut w = World::with(1);
    let job = w.ask(|a| a.peers = 1).unwrap();
    w.at += 999;
    assert_eq!(w.settle(job), Err(8));
    w.at += 1;
    assert_eq!(w.claim(job, &right()), Err(9));
    assert_eq!(w.settle(job), paid(&[(BUYER, 280)]));
    assert_eq!((w.exec(&EXECUTOR).missed, w.exec(&EXECUTOR).bond), (1, Amount::of(9_920)));
    // Not opened to whom was drawn
    let job = w.ask(|a| a.peers = 1).unwrap();
    w.claim(job, &right()).unwrap();
    w.toss(job).unwrap();
    w.act(BUYER, Wish::Open { job_id: job, party: BUYER, opening: [1; 32] }).unwrap();
    w.at += 20;
    w.open(job).unwrap();
    assert_eq!(w.show(job, EXECUTOR, &right(), None), Err(9));
    assert_eq!(w.settle(job), paid(&[(BUYER, 900), (peer(0), 100)]));
    // Never shown. What is public needs no opening
    let job = w.ask(|a| (a.peers, a.sealed) = (1, false)).unwrap();
    w.claim(job, &right()).unwrap();
    w.toss(job).unwrap();
    w.report(job, peer(0), &right()).unwrap();
    w.at += 29;
    assert_eq!(w.settle(job), Err(8));
    w.at += 1;
    // The second lost bond asks for half as much again of the escrow
    assert_eq!(w.settle(job), paid(&[(BUYER, 950), (peer(0), 100)]));
    // That was the second: barred, and what is left can still be taken out
    assert_eq!(w.ask(|_| ()), Err(5));
    assert_eq!(w.offer(EXECUTOR, 1, false), Err(5));
    let left = w.exec(&EXECUTOR).bond;
    assert_eq!(w.act(EXECUTOR, Wish::Withdraw { amount: left, executor: EXECUTOR }), paid(&[(EXECUTOR, left.low())]));
}

#[test]
fn what_is_refused() {
    let mut w = World::with(1);
    // Offers and bonds
    assert_eq!(w.act(OTHER, Wish::Withdraw { amount: Amount::of(1), executor: EXECUTOR }), Err(3));
    assert_eq!(w.act(OTHER, Wish::Withdraw { amount: Amount::of(1), executor: OTHER }), Err(4));
    assert_eq!(w.act(EXECUTOR, Wish::Withdraw { amount: Amount::ZERO, executor: EXECUTOR }), Err(2));
    assert_eq!(w.act(OTHER, Wish::Offer { kem_key: vec![9; 3].into(), deposit: Amount::ZERO, checks: false, executor: OTHER, longest_ms: 0, least_price: Amount::ZERO }), Err(2));
    // Asks
    assert_eq!(w.ask(|a| a.number = 1), Err(12));
    assert_eq!(w.ask(|a| a.peers = 4), Err(2));
    assert_eq!(w.ask(|a| a.wait = 2), Err(2));
    assert_eq!(w.ask(|a| a.chance_bps = 10_001), Err(2));
    assert_eq!(w.ask(|a| a.escrow = 0), Err(2));
    assert_eq!(w.ask(|a| a.for_ms = 0), Err(2));
    assert_eq!(w.ask(|a| a.max_units = 1 << 53), Err(2));
    assert_eq!(w.ask(|a| a.escrow = 99), Err(10));
    assert_eq!(w.ask(|a| a.for_ms = 1_001), Err(11));
    assert_eq!(w.ask(|a| a.price = 0), Err(11));
    assert_eq!(w.ask(|a| a.escrow = 1_251), Err(6));
    // Refusals, in time alone
    let job = w.ask(|a| a.peers = 1).unwrap();
    assert_eq!(w.act(EXECUTOR, Wish::Withdraw { amount: Amount::of(9_201), executor: EXECUTOR }), Err(6));
    assert_eq!(w.act(BUYER, Wish::Refuse { job_id: job, reason: Reason::Busy }), Err(3));
    assert_eq!(w.act(EXECUTOR, Wish::Refuse { job_id: job, reason: Reason::Busy }), paid(&[(BUYER, 200)]));
    assert_eq!(w.claim(job, &right()), Err(4));
    let job = w.ask(|a| a.peers = 1).unwrap();
    w.at += 10;
    assert_eq!(w.act(EXECUTOR, Wish::Refuse { job_id: job, reason: Reason::Busy }), Err(9));
    // Claims, coins and reports
    assert_eq!(w.toss(job), Err(7));
    assert_eq!(w.act(OTHER, Wish::Claim { job_id: job, said: [0; 32] }), Err(3));
    w.claim(job, &right()).unwrap();
    assert_eq!(w.claim(job, &wrong()), Err(7));
    assert_eq!(w.act(OTHER, Wish::Toss { job_id: job, secret: [0; 32] }), Err(2));
    assert_eq!(w.report(job, peer(0), &right()), Err(3));
    w.toss(job).unwrap();
    assert_eq!(w.toss(job), Err(7));
    assert_eq!(w.act(OTHER, Wish::Open { job_id: job, party: OTHER, opening: [0; 32] }), Err(3));
    w.open(job).unwrap();
    assert_eq!(w.offer(peer(0), 0, false), Err(7));
    assert_eq!(w.report(job, OTHER, &right()), Err(3));
    w.report(job, peer(0), &right()).unwrap();
    assert_eq!(w.report(job, peer(0), &wrong()), Err(7));
    // Shown in turn, and only what was said
    assert_eq!(w.show(job, peer(0), &right(), Some(true)), Err(8));
    assert_eq!(w.show(job, EXECUTOR, &right(), Some(true)), Err(2));
    assert_eq!(w.show(job, EXECUTOR, &wrong(), None), Err(2));
    w.show(job, EXECUTOR, &right(), None).unwrap();
    assert_eq!(w.act(OTHER, Wish::Challenge { job_id: job, challenger: OTHER }), Err(7));
    assert_eq!(w.act(BUYER, Wish::Missing { job_id: job }), Err(7));
    assert_eq!(w.show(job, peer(0), &wrong(), Some(true)), Err(2));
    assert_eq!(w.show(job, peer(0), &right(), None), Err(2));
    w.show(job, peer(0), &right(), Some(true)).unwrap();
    assert_eq!(w.show(job, peer(0), &right(), Some(true)), Err(7));
    w.settle(job).unwrap();
    // What nobody may claim, and more than was agreed
    for (claim, code) in [([0xff; 40], 2), ([0xee; 40], 2), (claim_of(&[5; 32], UNIT + 1), 10)] {
        let job = w.ask(|_| ()).unwrap();
        w.claim(job, &claim).unwrap();
        assert_eq!(w.show(job, EXECUTOR, &claim, None), Err(code));
    }
}

#[test]
fn who_is_drawn_from_the_list() {
    for (listed, asked) in [(0u8, 3u64), (1, 3), (2, 3), (2, 1), (40, 3)] {
        let mut w = World::with(listed);
        // Who leaves, and the last one takes their place
        if listed > 1 {
            w.offer(peer(0), 0, false).unwrap();
            assert_eq!((w.exec(&peer(0)).slot, w.exec(&peer(listed - 1)).slot), (None, Some(0)));
        }
        // Who executes or asks isn't drawn, though they are listed, and neither is who has too little free
        w.offer(EXECUTOR, 0, true).unwrap();
        w.offer(BUYER, 1_000, true).unwrap();
        w.offer(OTHER, 299, true).unwrap();
        let fit = u64::from(if listed > 1 { listed - 1 } else { listed });
        let job = w.ask(|a| a.peers = asked).unwrap();
        w.claim(job, &right()).unwrap();
        w.toss(job).unwrap();
        let drawn: Vec<Id> = w.job(&job).drawn.iter().map(|p| p.who).collect();
        assert_eq!(drawn.len() as u64, fit.min(asked));
        assert!(drawn.iter().all(|d| ![EXECUTOR, BUYER, OTHER, peer(0)].contains(d) || listed == 1 && *d == peer(0)));
        assert_eq!(drawn.iter().collect::<std::collections::BTreeSet<_>>().len(), drawn.len());
    }
    // Without any chance nobody is
    let mut w = World::with(2);
    let job = w.ask(|a| (a.peers, a.chance_bps) = (1, 0)).unwrap();
    w.claim(job, &right()).unwrap();
    w.toss(job).unwrap();
    assert!(w.job(&job).drawn.is_empty());
}

#[test]
fn whatever_they_do_the_money_adds_up() {
    for seed in 1..=60u64 {
        let mut n = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let mut roll = move |below: u64| {
            n ^= n << 13;
            n ^= n >> 7;
            n ^= n << 17;
            (n >> 11) % below
        };
        // Nobody is barred and nobody runs out of money too soon, so that much happens
        let mut w = World::where_they_have(5, 10_000_000, 50_000, &Market { max_slashes: 1_000, ..market() });
        let (mut did, mut ended) = (0, 0);
        for _ in 0..400 {
            if roll(3) == 0 {
                w.at += [1, 5, 16, 31, 45][roll(5) as usize];
            }
            let jobs = w.jobs();
            let says = |k: u64| [right(), right(), wrong(), [0xee; 40]][k as usize];
            let done = if jobs.is_empty() || roll(8) == 0 {
                let (peers, wait, sealed, chance) = (roll(4), u32::from(roll(6) == 0), roll(2) == 0, [10_000, 5_000][roll(2) as usize]);
                w.ask(|a| (a.peers, a.wait, a.sealed, a.chance_bps) = (peers, wait, sealed, chance)).is_ok()
            } else {
                let job = jobs[roll(jobs.len() as u64) as usize];
                let j = w.job(&job);
                // Everybody shows what they said, as the hash binds them to it
                let of = |who: &Id, k: u64| says((u64::from(who[0]) + u64::from(job[0])) % k);
                let peer_of = |r: u64| j.drawn.get(r as usize % j.drawn.len().max(1)).map_or(peer(0), |p| p.who);
                match roll(12) {
                    0 => w.act(EXECUTOR, Wish::Refuse { job_id: job, reason: Reason::Terms }).is_ok(),
                    1 => w.claim(job, &of(&EXECUTOR, 3)).is_ok(),
                    2 => w.toss(job).is_ok(),
                    3 => w.open(job).is_ok(),
                    4 | 5 => {
                        let who = peer_of(roll(3));
                        w.report(job, who, &of(&who, 4)).is_ok()
                    }
                    6 => w.show(job, EXECUTOR, &of(&EXECUTOR, 3), None).is_ok(),
                    7 | 8 => {
                        let (who, delivered) = (peer_of(roll(3)), roll(4) > 0);
                        w.show(job, who, &of(&who, 4), Some(delivered)).is_ok()
                    }
                    9 => match roll(4) {
                        0 => w.act(BUYER, Wish::Missing { job_id: job }).is_ok(),
                        1 => w.act(OTHER, Wish::Challenge { job_id: job, challenger: OTHER }).is_ok(),
                        2 => {
                            w.notes.insert(job, says(roll(3)).to_vec());
                            true
                        }
                        _ => {
                            let (who, amount) = (peer(roll(5) as u8), Amount::of(roll(400) + 1));
                            w.act(who, Wish::Withdraw { amount, executor: who }).is_ok()
                        }
                    },
                    _ => {
                        let over = w.settle(job).is_ok();
                        ended += u32::from(over);
                        over
                    }
                }
            };
            did += u32::from(done);
        }
        assert!(did > 30 && ended > 0, "seed {seed}: {did} done, {ended} ended");
        // And once it is late enough all of it ends, and everybody can take out what is theirs
        w.at += 10_000;
        for job in w.jobs() {
            w.settle(job).expect("it ends");
        }
        for who in (0..5).map(peer).chain([EXECUTOR]) {
            let x = w.exec(&who);
            assert_eq!((x.locked, x.drawn), (Amount::ZERO, 0));
            if x.bond > Amount::ZERO {
                w.act(who, Wish::Withdraw { amount: x.bond, executor: who }).unwrap();
            }
        }
        assert_eq!(w.held, 0);
    }
}
