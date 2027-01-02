//! A market for computation (Spec 23). A buyer puts up what a run may cost, an executor runs it against a bond, and a coin that neither of them could foresee says
//! whether others run it again, and who. If all say the same it is settled. If not, the members of the market's `checkers` account run it, and their note decides.
//!
//! What follows what and who gets what is `compute_sla`, which is proved. Here rows are read, it is asked who speaks, and it is paid.
use compute_sla::{self as sla, bill, bond_required, can_withdraw, effective_bond_bps, lock_bond, Answer, Answers, Fate, Op, Rates, Said, Stage, Times, MOST};
use contract::{choice, names, prefixed, record, yes, Amount, Id, Look, Mine, MineLook, Needs, No, Question, State, To, Word, WordExt, MALFORMED};
use std::rc::Rc;

const NOT_AUTHORIZED: No = No(3);
const NOT_FOUND: No = No(4);
/// Lost as many bonds as the market allows.
const BARRED: No = No(5);
const INSUFFICIENT_BOND: No = No(6);
const WRONG_STATE: No = No(sla::WRONG_STATE);
const TOO_EARLY: No = No(sla::TOO_EARLY);
const BILLING_INVALID: No = No(10);
const NOT_OFFERED: No = No(11);
const OUT_OF_TURN: No = No(12);

/// Chronolog's `RunClaim`: the 32 bytes of a result's hash, and the units of fuel, big-endian.
type Claim = [u8; 40];
/// How many may be asked to check one job.
const MOST_PEERS: u64 = 3;
/// How far the list is looked along for them.
const LOOKS_AT: u64 = 16;
/// The public key of ML-KEM-768 to which whoever asks seals what the executor is to read.
const KEY_BYTES: usize = 1_184;
/// What a number of JavaScript holds exactly, as Chronolog bounds the fuel of a run.
const MOST_UNITS: u64 = (1 << 53) - 1;

record! {
    /// What a market begins with, and so what its id stands for.
    Market {
        asset: Id = "asset" as "Everything is paid in" (asset),
        open_ms: u64 = "openMs" (span),
        show_ms: u64 = "showMs" (span),
        take_ms: u64 = "takeMs" (span),
        toss_ms: u64 = "tossMs" (span),
        /// Of the escrow, what an executor locks for a job who never lost a bond.
        bond_bps: u64 = "bondBps" as "The part of a job that is locked as a bond" (bps),
        /// Of a bond or a stake, what it costs not to be there.
        miss_bps: u64 = "missBps" as "What it costs not to be there" (bps),
        /// The account whose members judge.
        checkers: Id = "checkers" as "The account whose members judge",
        /// What they get from each who was wrong.
        judge_fee: Amount = "judgeFee" as "What the judges get from each who was wrong" (sum "asset"),
        window_ms: u64 = "windowMs" (span),
        /// Of a lost bond, once the judges have theirs, what goes to who found it.
        finder_bps: u64 = "finderBps" as "What goes to who found a fault" (bps),
        verdict_ms: u64 = "verdictMs" (span),
        max_slashes: u64 = "maxSlashes" as "Who lost so many bonds is out",
        /// Of the most that a job can cost, what one check of it is paid.
        check_pay_bps: u64 = "checkPayBps" as "What a check is paid" (bps),
        challenge_bond_bps: u64 = "challengeBondBps" as "The bond for a challenge" (bps),
    }
}
record! {
    /// `exec/<id>`: what somebody offers, what lies for it, and what they are known for.
    Exec {
        bond: Amount = "bond" as "The bond" (sum "market:asset"),
        late: u64 = "late",
        /// Their place in the list of those who check.
        slot: Option<u64> = "slot",
        /// So many checks that they were drawn for are open.
        drawn: u64 = "drawn",
        locked: Amount = "locked" as "Of it, locked for jobs" (sum "market:asset"),
        missed: u64 = "missed",
        checked: u64 = "checked",
        since_ms: u64 = "sinceMs" (time),
        slashes: u64 = "slashes" as "Bonds lost",
        completed: u64 = "completed" as "Jobs done",
        longest_ms: u64 = "longestMs" as "The longest job" (span),
        /// For 10^9 units.
        least_price: Amount = "leastPrice" as "The least price for a billion units" (sum "market:asset"),
    }
}
names! {
    /// Where a job's row stands. Time takes it on from there (`compute_sla::stage`).
    Phase { Open = "open", Claimed = "claimed", Drawn = "drawn", Ready = "ready", Shown = "shown", Seen = "seen", Asked = "asked", Heard = "heard", }
}
impl Phase {
    fn now(self) -> sla::Phase {
        match self {
            Self::Open => sla::Phase::Open,
            Self::Claimed => sla::Phase::Claimed,
            Self::Drawn => sla::Phase::Drawn,
            Self::Ready => sla::Phase::Ready,
            Self::Shown => sla::Phase::Shown,
            Self::Seen => sla::Phase::Seen,
            Self::Asked => sla::Phase::Asked,
            Self::Heard => sla::Phase::Heard,
        }
    }
    /// None: no row says so.
    fn of(p: sla::Phase) -> Option<Self> {
        Some(match p {
            sla::Phase::Open => Self::Open,
            sla::Phase::Claimed => Self::Claimed,
            sla::Phase::Drawn => Self::Drawn,
            sla::Phase::Ready => Self::Ready,
            sla::Phase::Shown => Self::Shown,
            sla::Phase::Seen => Self::Seen,
            sla::Phase::Asked => Self::Asked,
            sla::Phase::Heard => Self::Heard,
            _ => return None,
        })
    }
}
names! {
    /// Why an executor doesn't take a job, as Chronolog names it for a run.
    Reason { Unreadable = "unreadable", OtherRun = "other_run", Incomplete = "incomplete", TooMuch = "too_much", Terms = "terms", Busy = "busy", }
}
record! {
    /// Somebody who was drawn.
    Peer {
        who: Id = "who",
        said: Option<Id> = "said",
        shown: Option<Claim> = "shown",
        delivered: bool = "delivered",
    }
}
record! { Openings { buyer: Option<Id> = "buyer", executor: Option<Id> = "executor", } }
record! { Challenger { who: Id = "who", bond: Amount = "bond" (sum "market:asset"), } }
record! {
    /// `job/<job id>`, from the ask to the end.
    Job {
        /// The hash of the buyer's coin.
        coin: Id = "coin",
        /// The hash of what the executor claims.
        said: Option<Id> = "said",
        /// 1: the judges decide in any case.
        wait: u32 = "wait",
        work: Id = "work" as "What is to be computed",
        buyer: Id = "buyer",
        drawn: Vec<Peer> = "drawn" as "Who checks it",
        /// So many checks are paid for.
        peers: u64 = "peers" as "Checks that are paid for",
        phase: Phase = "phase",
        price: Amount = "price" as "The price for a billion units" (sum "market:asset"),
        shown: Option<Claim> = "shown",
        escrow: Amount = "escrow" as "What lies here for it" (sum "market:asset"),
        late_ms: u64 = "lateMs" (span),
        /// The executor's bond for it.
        locked: Amount = "locked" as "The bond for it" (sum "market:asset"),
        /// Those who were drawn can read it.
        opened: bool = "opened",
        output: Option<Id> = "output",
        /// Only the executor can read it, so those who are drawn need an opening.
        sealed: bool = "sealed",
        tossed: bool = "tossed",
        asked_ms: u64 = "askedMs" (time),
        late_bps: u64 = "lateBps" (bps),
        /// The buyer has asked for the output once more.
        missing: bool = "missing",
        request: Id = "request",
        since_ms: u64 = "sinceMs" (time),
        check_pay: Amount = "checkPay" (sum "market:asset"),
        executor: Id = "executor",
        max_units: u64 = "maxUnits",
        openings: Openings = "openings",
        challenge: Option<Challenger> = "challenge",
        chance_bps: u64 = "chanceBps" (bps),
        claimed_ms: u64 = "claimedMs" (time),
        deadline_ms: u64 = "deadlineMs" (time),
    }
}
choice! {
    Wish {
        /// Takes the deposit into the bond, and sets what its maker takes and whether they check.
        Offer = "offer" as "Offer to run jobs, with a bond" { checks: bool = "checks" as "Also check the work of others", kem_key: Rc<[u8]> = "kemKey" as "The key that jobs are sealed for", deposit: Amount = "deposit" as "Added to the bond" (sum "market:asset"), executor: Id = "executor" as "Who runs them", longest_ms: u64 = "longestMs" as "The longest job" (span), least_price: Amount = "leastPrice" as "The least price for a billion units" (sum "market:asset") },
        Withdraw = "withdraw" as "Take some of the bond back" { amount: Amount = "amount" as "How much" (sum "market:asset"), executor: Id = "executor" as "Whose bond" (row "exec/") },
        Ask = "ask" as "Have something computed" {
            wait: u32 = "wait" as "Judges decide in any case if this is one",
            work: Id = "work" as "What is to be computed",
            buyer: Id = "buyer" as "Who pays and who gets back the rest",
            peers: u64 = "peers" as "So many others check it",
            price: Amount = "price" as "The price for a billion units" (sum "market:asset"),
            escrow: Amount = "escrow" as "At most so much is paid" (sum "market:asset"),
            late_ms: u64 = "lateMs" as "How late it may be" (span),
            number: u64 = "number",
            sealed: bool = "sealed" as "Only the executor can read it",
            late_bps: u64 = "lateBps" as "The price falls by this if it is late" (bps),
            request: Id = "request" as "The request in the log",
            coin_hash: Id = "coinHash" as "The seal on the coin that decides about checks",
            executor: Id = "executor" as "Who is to run it" (row "exec/"),
            max_units: u64 = "maxUnits" as "At most so many units",
            chance_bps: u64 = "chanceBps" as "How likely it is checked" (bps),
            deadline_ms: u64 = "deadlineMs" as "Until" (time)
        },
        Refuse = "refuse" as "Turn a job down" { job_id: Id = "jobId" as "The job" (row "job/"), reason: Reason = "reason" as "Why" },
        Claim = "claim" as "Say that a job is done" { said: Id = "said" as "The seal on its result", job_id: Id = "jobId" as "The job" (row "job/") },
        /// Whoever has the coin, which is `secret` until then.
        Toss = "toss" as "Show the coin that decides about checks" { job_id: Id = "jobId" as "The job" (row "job/"), secret: Id = "secret" as "The coin" },
        Open = "open" as "Let those who check read the job" { job_id: Id = "jobId" as "The job" (row "job/"), party: Id = "party", opening: Id = "opening" },
        Report = "report" as "Say what a check came to, sealed" { peer: Id = "peer" as "Who checked", said: Id = "said" as "The seal on the result", job_id: Id = "jobId" as "The job" (row "job/") },
        /// The executor shows with its `output`, and a peer with whether that was `delivered`.
        Show = "show" as "Show a result" {
            job_id: Id = "jobId" as "The job" (row "job/"),
            nonce: Id = "nonce",
            party: Id = "party" as "Whose result",
            units: u64 = "units" as "Units it took",
            output: Option<Id> = "output",
            result: Id = "result",
            delivered: Option<bool> = "delivered" as "Whether the output could be had"
        },
        /// The buyer can't get the output or can't open it.
        Missing = "missing" as "Say that the output is missing" { job_id: Id = "jobId" as "The job" (row "job/") },
        Challenge = "challenge" as "Say that a result is wrong, with a bond" { job_id: Id = "jobId" as "The job" (row "job/"), challenger: Id = "challenger" as "Who says so" },
        Settle = "settle" as "Settle a job" { job_id: Id = "jobId" as "The job" (row "job/") },
    }
}


/// By the buyer's next number, so a name never comes again, and what was found of one job says nothing about another.
fn job_id(market: &Id, buyer: &Id, number: u64) -> Id {
    prefixed("chronolog-ledger/compute/job/v1", &[&market[..], buyer, &number.to_be_bytes()].concat())
}
fn coin_hash(coin: &Id) -> Id {
    prefixed("chronolog-ledger/compute/coin/v1\0", coin)
}
/// What somebody has said before they show it. `output` is zeros in what a peer reports.
fn said_hash(job: &Id, who: &Id, claim: &Claim, output: &Id, nonce: &Id) -> Id {
    prefixed("chronolog-ledger/compute/said/v1\0", &[&job[..], who, claim, output, nonce].concat())
}
/// Two numbers of a hash of which the buyer fixed one part with the ask, and the executor another with the claim.
fn draw_of(job: &Id, coin: &Id, claim: &Id) -> (u64, u64) {
    let d = prefixed("chronolog-ledger/compute/draw/v1\0", &[&job[..], coin, claim].concat());
    let part = |at: usize| d[at..at + 8].iter().fold(0, |n, b| n << 8 | u64::from(*b));
    (part(0), part(8))
}
/// Where an account keeps what its members found (`recordResult` in the kit): `note/result/` and the job's id in Base64.
fn note_key(job: &Id) -> Vec<u8> {
    const DIGITS: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut key = b"note/result/".to_vec();
    for three in job.chunks(3) {
        let at = |i: usize| u32::from(three.get(i).copied().unwrap_or(0));
        let n = at(0) << 16 | at(1) << 8 | at(2);
        key.extend((0..4).map(|i| if i <= three.len() { DIGITS[(n >> (18 - 6 * i) & 63) as usize] } else { b'=' }));
    }
    key
}
fn claim_of(result: &Id, units: u64) -> Claim {
    let mut all = [0; 40];
    all[..32].copy_from_slice(result);
    all[32..].copy_from_slice(&units.to_be_bytes());
    all
}
fn numbers(claim: &Claim) -> Said {
    let number = |bytes: &[u8]| bytes.iter().fold(0u128, |n, b| n << 8 | u128::from(*b));
    Said { high: number(&claim[..16]), low: number(&claim[16..32]), units: number(&claim[32..]) as u64 }
}

/// An amount of a job, for all of which together there is room then.
fn sum(n: &Amount) -> Result<u128, No> {
    if n.is_u128() && n.low() <= MOST { Ok(n.low()) } else { Err(MALFORMED) }
}
fn bounded(n: Option<u128>) -> Result<u128, No> {
    n.filter(|n| *n <= MOST).ok_or(MALFORMED)
}
fn speaking(q: &Question, mine: &Mine, who: &Id, said: &mut Word) -> Result<(), No> {
    if q.speaks(who, mine, said) { Ok(()) } else { Err(NOT_AUTHORIZED) }
}
fn pay(q: &Question, me: &Id, said: &mut Word, asset: &Id, to: Id, amount: u128) -> Result<(), No> {
    if amount > 0 {
        said.pays_out(q.mine(me, asset)?, amount, To::Account { owner: to });
    }
    Ok(())
}

impl Market {
    fn times(&self) -> Times {
        Times { toss_ms: self.toss_ms, open_ms: self.open_ms, show_ms: self.show_ms, window_ms: self.window_ms, verdict_ms: self.verdict_ms }
    }
    fn bars(&self, x: &Exec) -> bool {
        x.slashes >= self.max_slashes
    }
    fn stake(&self, job: &Job) -> u128 {
        job.check_pay.low() + self.judge_fee.low()
    }
    /// What whoever challenges puts up. Nobody picked them, and a buyer must not gain by a challenge that nobody answers.
    fn challenge_bond(&self, escrow: u128) -> Result<u128, No> {
        bounded(bond_required(escrow, self.challenge_bond_bps).map(|n| n.max(self.judge_fee.low())))
    }
}
impl Job {
    fn answer(&self, i: usize) -> Answer {
        if i as u64 >= self.peers {
            return Answer::Unbought;
        }
        match self.drawn.get(i) {
            _ if !self.tossed => Answer::Untossed,
            None => Answer::Nobody,
            Some(Peer { shown: Some(claim), delivered, .. }) => Answer::Told { said: numbers(claim), delivered: *delivered },
            Some(Peer { said: Some(_), .. }) => Answer::Reported,
            Some(_) => Answer::Silent,
        }
    }
    fn answers(&self) -> Answers {
        Answers { a: self.answer(0), b: self.answer(1), c: self.answer(2) }
    }
    /// The job as `compute_sla` reckons with it.
    fn sums(&self, cfg: &Market) -> sla::Job {
        sla::Job {
            phase: self.phase.now(),
            since_ms: self.since_ms,
            deadline_ms: self.deadline_ms,
            span_ms: self.deadline_ms.saturating_sub(self.asked_ms),
            opened: self.opened,
            wait: self.wait == 1,
            claim: numbers(&self.shown.unwrap_or([0; 40])),
            max_units: self.max_units,
            price: self.price.low(),
            escrow: self.escrow.low(),
            elapsed_ms: self.claimed_ms.saturating_sub(self.asked_ms),
            late_ms: self.late_ms,
            late_bps: self.late_bps,
            locked: self.locked.low(),
            pay: self.check_pay.low(),
            fee: cfg.judge_fee.low(),
            challenge: self.challenge.as_ref().map_or(0, |c| c.bond.low()),
        }
    }
    fn stage(&self, cfg: &Market, now_ms: u64) -> Stage {
        sla::stage(&self.sums(cfg), &cfg.times(), &self.answers(), now_ms)
    }
    /// Takes it where `op` leads, or says why not.
    fn step(&mut self, cfg: &Market, now_ms: u64, op: Op) -> Result<(), No> {
        let to = sla::next(&self.phase.now(), &self.stage(cfg, now_ms).phase, &op).map_err(No)?;
        let to = Phase::of(to).ok_or(WRONG_STATE)?;
        if to != self.phase {
            self.phase = to;
            self.since_ms = now_ms;
        }
        Ok(())
    }
}

fn exec(state: &State, id: &Id) -> Result<Exec, No> {
    state.get::<Exec>(&exec_key(id))?.ok_or(NOT_FOUND)
}
fn job(state: &State, id: &Id) -> Result<Job, No> {
    state.get::<Job>(&job_key(id))?.ok_or(NOT_FOUND)
}
/// Of a bond that was locked so much is free again, and the rest of it is gone.
fn release(x: &mut Exec, locked: u128, freed: u128) -> Result<(), No> {
    let lost = locked.checked_sub(freed).ok_or(MALFORMED)?;
    x.locked = Amount::from_u128(x.locked.low().checked_sub(locked).ok_or(MALFORMED)?);
    x.bond = Amount::from_u128(x.bond.low().checked_sub(lost).ok_or(MALFORMED)?);
    Ok(())
}
/// The list of those who check has no gaps: the last one moves to the place that gets free. Reads and writes the rows as they stand.
fn leave(state: &mut State, id: &Id) -> Result<(), No> {
    let mut x = exec(state, id)?;
    let Some(slot) = x.slot.take() else { return Ok(()) };
    state.set(&exec_key(id), &x)?;
    let last = state.get::<u64>(PEERS)?.and_then(|n| n.checked_sub(1)).ok_or(MALFORMED)?;
    if slot != last {
        let moved = state.get::<Id>(&peer_key(last))?.ok_or(MALFORMED)?;
        let mut y = exec(state, &moved)?;
        y.slot = Some(slot);
        state.set(&exec_key(&moved), &y)?;
        state.set(&peer_key(slot), &moved)?;
    }
    state.drop(&peer_key(last));
    state.set(PEERS, &last)
}
fn join(state: &mut State, id: &Id) -> Result<(), No> {
    let mut x = exec(state, id)?;
    let slot = state.get::<u64>(PEERS)?.unwrap_or(0);
    x.slot = Some(slot);
    state.set(&exec_key(id), &x)?;
    state.set(&peer_key(slot), id)?;
    state.set(PEERS, &(slot + 1))
}
/// Whoever is next in the list from `place` on and fit for it, each with their stake locked.
fn drawn(state: &mut State, cfg: &Market, job: &Job, place: u64, listed: u64) -> Result<Vec<Peer>, No> {
    let mut found = Vec::new();
    for i in 0..listed.min(LOOKS_AT) {
        if found.len() as u64 == job.peers {
            break;
        }
        let who = state.get::<Id>(&peer_key((place + i) % listed))?.ok_or(MALFORMED)?;
        if who == job.executor || who == job.buyer {
            continue;
        }
        let mut x = exec(state, &who)?;
        let Some(locked) = lock_bond(x.bond.low(), x.locked.low(), cfg.stake(job)).filter(|_| !cfg.bars(&x)) else { continue };
        x.locked = Amount::from_u128(locked);
        x.drawn += 1;
        state.set(&exec_key(&who), &x)?;
        found.push(Peer { who, said: None, shown: None, delivered: false });
    }
    Ok(found)
}

contract::rows! { ROWS;
    MARKET = "market": Market,
    PEERS = "peers": u64 as "So many who check",
    exec_key(id) = "exec/": Exec as "Somebody who runs jobs",
    kem_key(id) = "kem/": contract::Raw as "The key that jobs are sealed for",
    job_key(id) = "job/": Job as "A job",
    buyer_key(id) = "buyer/": u64 as "So many jobs of a buyer",
    peer_key(u64) = "peer/": Id as "Somebody who checks",
}
contract::program! { needs, begin, run, first: Market, input: Wish, rows: ROWS }
/// Nobody who asks can raise this, so it is far above the heaviest thing asked here, which settles a job or draws for one (about 1 100 units).
fn needs(first: Option<&[u8]>, input: Option<&[u8]>) -> Needs {
    Needs::of(5_000, first, input)
}
fn begin(cfg: Market, _: &Question, _: &Mine, state: &mut State) -> Result<Word, No> {
    let times = [cfg.take_ms, cfg.toss_ms, cfg.open_ms, cfg.show_ms, cfg.window_ms, cfg.verdict_ms];
    if times.contains(&0) || cfg.finder_bps > 10_000 || cfg.miss_bps > 10_000 || cfg.challenge_bond_bps < 10_000 || cfg.max_slashes == 0 {
        return Err(MALFORMED);
    }
    sum(&cfg.judge_fee)?;
    state.set(MARKET, &cfg)?;
    Ok(yes())
}
fn run(wish: Wish, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let cfg = state.get::<Market>(MARKET)?.ok_or(MALFORMED)?;
    let mut said = yes();
    handle(q, mine, state, &cfg, wish, &mut said)?;
    Ok(said)
}

fn handle(q: &Question, mine: &Mine, state: &mut State, cfg: &Market, wish: Wish, said: &mut Word) -> Result<(), No> {
    match wish {
        Wish::Offer { checks, kem_key: key, deposit, executor, longest_ms, least_price } => {
            speaking(q, mine, &executor, said)?;
            if key.len() != KEY_BYTES || !deposit.is_u128() || !least_price.is_u128() {
                return Err(MALFORMED);
            }
            let mut x = state.get::<Exec>(&exec_key(&executor))?.unwrap_or(Exec {
                bond: Amount::ZERO, late: 0, slot: None, drawn: 0, locked: Amount::ZERO, missed: 0, checked: 0, since_ms: q.at_ms, slashes: 0, completed: 0, longest_ms: 0, least_price,
            });
            if cfg.bars(&x) {
                return Err(BARRED);
            }
            if x.slot.is_some() && !checks && x.drawn > 0 {
                return Err(WRONG_STATE);
            }
            x.bond = Amount::from_u128(x.bond.low().checked_add(deposit.low()).ok_or(MALFORMED)?);
            (x.longest_ms, x.least_price) = (longest_ms, least_price);
            let listed = x.slot.is_some();
            state.set(&exec_key(&executor), &x)?;
            state.set_bytes(&kem_key(&executor), &key)?;
            if checks && !listed {
                join(state, &executor)?;
            } else if !checks {
                leave(state, &executor)?;
            }
            said.want(mine.me, cfg.asset, deposit.low());
        }
        Wish::Withdraw { amount, executor } => {
            speaking(q, mine, &executor, said)?;
            if !amount.is_u128() || amount == Amount::ZERO {
                return Err(MALFORMED);
            }
            let mut x = exec(state, &executor)?;
            x.bond = Amount::from_u128(can_withdraw(x.bond.low(), x.locked.low(), amount.low()).ok_or(INSUFFICIENT_BOND)?);
            state.set(&exec_key(&executor), &x)?;
            pay(q, &mine.me, said, &cfg.asset, executor, amount.low())?;
        }
        Wish::Ask { wait, work, buyer, peers, price, escrow, late_ms, number, sealed, late_bps, request, coin_hash: coin, executor, max_units, chance_bps, deadline_ms } => {
            speaking(q, mine, &buyer, said)?;
            let (costs, held) = (sum(&price)?, sum(&escrow)?);
            if wait > 1 || peers > MOST_PEERS || held == 0 || late_bps > 10_000 || chance_bps > 10_000 || !(1..=MOST_UNITS).contains(&max_units) || deadline_ms <= q.at_ms {
                return Err(MALFORMED);
            }
            let (most, _) = bill(max_units, max_units, costs, held).ok_or(BILLING_INVALID)?;
            let check_pay = bounded(bond_required(most, cfg.check_pay_bps))?;
            // Nobody finds out only when they challenge that there is no room for it
            cfg.challenge_bond(held)?;
            if state.get::<u64>(&buyer_key(&buyer))?.unwrap_or(0) != number {
                return Err(OUT_OF_TURN);
            }
            state.set(&buyer_key(&buyer), &number.checked_add(1).ok_or(MALFORMED)?)?;
            let mut x = exec(state, &executor)?;
            if cfg.bars(&x) {
                return Err(BARRED);
            }
            if deadline_ms - q.at_ms > x.longest_ms || price < x.least_price {
                return Err(NOT_OFFERED);
            }
            let need = bounded(bond_required(held, effective_bond_bps(cfg.bond_bps, x.slashes)).map(|n| n.max(cfg.judge_fee.low())))?;
            x.locked = Amount::from_u128(lock_bond(x.bond.low(), x.locked.low(), need).ok_or(INSUFFICIENT_BOND)?);
            state.set(&exec_key(&executor), &x)?;
            said.want(mine.me, cfg.asset, held + check_pay * u128::from(peers));
            state.set(&job_key(&job_id(&mine.me, &buyer, number)), &Job {
                coin, said: None, wait, work, buyer, drawn: Vec::new(), peers, phase: Phase::Open, price, shown: None, escrow, late_ms, locked: Amount::from_u128(need),
                opened: !sealed, output: None, sealed, tossed: false, asked_ms: q.at_ms, late_bps, missing: false, request, since_ms: q.at_ms, check_pay: Amount::from_u128(check_pay),
                executor, max_units, openings: Openings { buyer: None, executor: None }, challenge: None, chance_bps, claimed_ms: 0, deadline_ms,
            })?;
        }
        Wish::Refuse { job_id: id, reason: _ } => {
            let j = job(state, &id)?;
            speaking(q, mine, &j.executor, said)?;
            let in_time = q.at_ms < sla::later(j.asked_ms, cfg.take_ms);
            sla::next(&j.phase.now(), &j.stage(cfg, q.at_ms).phase, &Op::Refuse { in_time }).map_err(No)?;
            let mut x = exec(state, &j.executor)?;
            release(&mut x, j.locked.low(), j.locked.low())?;
            state.set(&exec_key(&j.executor), &x)?;
            pay(q, &mine.me, said, &cfg.asset, j.buyer, j.escrow.low() + j.check_pay.low() * u128::from(j.peers))?;
            state.drop(&job_key(&id));
        }
        Wish::Claim { said: hash, job_id: id } => {
            let mut j = job(state, &id)?;
            speaking(q, mine, &j.executor, said)?;
            j.step(cfg, q.at_ms, Op::Claim { coin: j.peers > 0 })?;
            (j.said, j.claimed_ms) = (Some(hash), q.at_ms);
            state.set(&job_key(&id), &j)?;
        }
        Wish::Toss { job_id: id, secret: coin } => {
            let mut j = job(state, &id)?;
            if coin_hash(&coin) != j.coin {
                return Err(MALFORMED);
            }
            // Whether it can be tossed at all, before anybody's stake is locked
            sla::next(&j.phase.now(), &j.stage(cfg, q.at_ms).phase, &Op::Toss { drawn: false }).map_err(No)?;
            let (first, second) = draw_of(&id, &coin, &j.said.ok_or(MALFORMED)?);
            let listed = state.get::<u64>(PEERS)?.unwrap_or(0);
            let found = match sla::draw(first, second, j.chance_bps, listed) {
                Some(place) => drawn(state, cfg, &j, place, listed)?,
                None => Vec::new(),
            };
            j.step(cfg, q.at_ms, Op::Toss { drawn: !found.is_empty() })?;
            (j.tossed, j.drawn) = (true, found);
            state.set(&job_key(&id), &j)?;
        }
        Wish::Open { job_id: id, party, opening } => {
            let mut j = job(state, &id)?;
            if party != j.buyer && party != j.executor {
                return Err(NOT_AUTHORIZED);
            }
            speaking(q, mine, &party, said)?;
            if party == j.executor {
                j.openings.executor = Some(opening);
                // In time: a job that wasn't opened isn't at this stage any more once that is over
                j.opened |= j.stage(cfg, q.at_ms).phase == sla::Phase::Drawn;
            }
            if party == j.buyer {
                j.openings.buyer = Some(opening);
            }
            state.set(&job_key(&id), &j)?;
        }
        Wish::Report { peer, said: hash, job_id: id } => {
            let mut j = job(state, &id)?;
            speaking(q, mine, &peer, said)?;
            let mine_of = j.drawn.iter().position(|p| p.who == peer).ok_or(NOT_AUTHORIZED)?;
            let last = j.drawn.iter().enumerate().all(|(i, p)| i == mine_of || p.said.is_some());
            j.step(cfg, q.at_ms, Op::Report { last })?;
            if j.drawn[mine_of].said.replace(hash).is_some() {
                return Err(WRONG_STATE);
            }
            state.set(&job_key(&id), &j)?;
        }
        Wish::Show { job_id: id, nonce, party: who, units, output, result, delivered } => {
            let mut j = job(state, &id)?;
            speaking(q, mine, &who, said)?;
            let claim = claim_of(&result, units);
            if who == j.executor {
                let (Some(out), None) = (output, delivered) else { return Err(MALFORMED) };
                let reported = j.drawn.iter().any(|p| p.said.is_some());
                j.step(cfg, q.at_ms, Op::Show { reported, wait: j.wait == 1 })?;
                if j.said != Some(said_hash(&id, &who, &claim, &out, &nonce)) || !sla::claimable(&numbers(&claim)) {
                    return Err(MALFORMED);
                }
                if units > j.max_units {
                    return Err(BILLING_INVALID);
                }
                (j.shown, j.output) = (Some(claim), Some(out));
            } else {
                let at = j.drawn.iter().position(|p| p.who == who).ok_or(NOT_AUTHORIZED)?;
                let (None, Some(delivered)) = (output, delivered) else { return Err(MALFORMED) };
                let last = j.drawn.iter().enumerate().all(|(i, p)| i == at || p.said.is_none() || p.shown.is_some());
                j.step(cfg, q.at_ms, Op::Tell { last })?;
                let p = &mut j.drawn[at];
                let hash = p.said.ok_or(WRONG_STATE)?;
                if p.shown.is_some() {
                    return Err(WRONG_STATE);
                }
                if hash != said_hash(&id, &who, &claim, &[0; 32], &nonce) {
                    return Err(MALFORMED);
                }
                (p.shown, p.delivered) = (Some(claim), delivered);
            }
            state.set(&job_key(&id), &j)?;
        }
        Wish::Missing { job_id: id } => {
            let mut j = job(state, &id)?;
            speaking(q, mine, &j.buyer, said)?;
            if j.missing {
                return Err(WRONG_STATE);
            }
            j.step(cfg, q.at_ms, Op::Missing)?;
            j.missing = true;
            state.set(&job_key(&id), &j)?;
        }
        Wish::Challenge { job_id: id, challenger } => {
            let mut j = job(state, &id)?;
            speaking(q, mine, &challenger, said)?;
            if challenger == j.executor {
                return Err(NOT_AUTHORIZED);
            }
            j.step(cfg, q.at_ms, Op::Challenge)?;
            let bond = cfg.challenge_bond(j.escrow.low())?;
            said.want(mine.me, cfg.asset, bond);
            j.challenge = Some(Challenger { who: challenger, bond: Amount::from_u128(bond) });
            state.set(&job_key(&id), &j)?;
        }
        Wish::Settle { job_id: id } => settle(q, mine, state, cfg, &id, said)?,
    }
    Ok(())
}

/// The one end of a job, for anybody to call.
fn settle(q: &Question, mine: &Mine, state: &mut State, cfg: &Market, id: &Id, said: &mut Word) -> Result<(), No> {
    let j = job(state, id)?;
    let (sums, times, answers) = (j.sums(cfg), cfg.times(), j.answers());
    // Where it is for the judges, whoever settles has to name their note, whether it is there or not: nobody leaves one out
    let note = if sla::judged(&sums, &times, &answers, q.at_ms) {
        mine.read_bytes(&cfg.checkers, &note_key(id))?.and_then(|found| Claim::try_from(found).ok()).map(|found| numbers(&found))
    } else {
        None
    };
    let rates = Rates { finder_bps: cfg.finder_bps, miss_bps: cfg.miss_bps };
    let end = sla::end(&sums, &times, &rates, &answers, &note, q.at_ms).ok_or(TOO_EARLY)?;

    let mut x = exec(state, &j.executor)?;
    release(&mut x, j.locked.low(), end.freed)?;
    match end.fate {
        Fate::Late => x.missed = x.missed.saturating_add(1),
        Fate::Closed | Fate::Unshown | Fate::Refuted => x.slashes = x.slashes.saturating_add(1),
        Fate::Stands | Fate::Upheld => {
            x.completed = x.completed.saturating_add(1);
            x.late = x.late.saturating_add(u64::from(sums.elapsed_ms > sums.late_ms));
            x.checked = x.checked.saturating_add(u64::from(end.fate == Fate::Upheld || j.drawn.iter().any(|p| p.shown.is_some())));
        }
        Fate::Silent => {}
    }
    state.set(&exec_key(&j.executor), &x)?;
    let mut pays = vec![(j.buyer, end.buyer), (j.executor, end.executor), (cfg.checkers, end.judges)];
    pays.extend(j.challenge.iter().map(|c| (c.who, end.challenger)));
    for (p, gets) in j.drawn.iter().zip([end.a, end.b, end.c]) {
        let mut y = exec(state, &p.who)?;
        release(&mut y, cfg.stake(&j), gets.back)?;
        y.drawn = y.drawn.checked_sub(1).ok_or(MALFORMED)?;
        state.set(&exec_key(&p.who), &y)?;
        pays.push((p.who, gets.pay));
    }
    // Who is barred isn't drawn any more
    if cfg.bars(&x) {
        leave(state, &j.executor)?;
    }
    for (to, amount) in pays {
        pay(q, &mine.me, said, &cfg.asset, to, amount)?;
    }
    state.drop(&job_key(id));
    Ok(())
}

#[cfg(test)]
mod tests;
