//! Tasks that run again and again for pay (Spec 32). An owner puts up what the runs of a task may cost and what they may pay by themselves. Its seats, an executor and up to three
//! standbys, run it in turn and write one beat each period, in which every run has a leaf. What they bill and what they pay stands for a while, in which the owner, another seat or the
//! contract's `checkers` can ask for any of those leaves. Whoever can't show it, or shows one that the checkers find wrong, loses the bill and the bond that is locked for it alone.
//!
//! Which seat is paid, which act may come, what a question comes to and who gets what is `tasks_base`, which is proved. Here rows and proofs are read, it is asked who speaks, and it is paid.
use chronolog_tree::{layout, Answer, Limits, Store};
use compute_sla::{bill, bond_required, can_withdraw, claimable, effective_bond_bps, same, slash_split, Said};
use contract::{choice, decode, encode, names, prefixed, record, yes, Amount, Id, Look, Mine, MineLook, Needs, No, Question, State, To, Word, WordExt, MALFORMED};
use rights::{Limit, Used};
use std::fmt::Write;
use std::rc::Rc;
use tasks_base::{self as base, End, Every, Found, Seen, Times, MOST, MOST_MS};

const NOT_AUTHORIZED: No = No(3);
const NOT_FOUND: No = No(4);
/// Lost as many bonds as the contract allows.
const BARRED: No = No(5);
const INSUFFICIENT_BOND: No = No(6);
const WRONG_STATE: No = No(7);
const TOO_EARLY: No = No(8);
const TOO_LATE: No = No(9);
/// More than was agreed, or than there is.
const BILLING_INVALID: No = No(10);
const NOT_OFFERED: No = No(11);
/// The slot is another seat's, or nobody's.
const OUT_OF_TURN: No = No(12);

/// Chronolog's `RunClaim`: the 32 bytes of a result's hash, and the units of fuel, big-endian.
type Claim = [u8; 40];
/// The public key of ML-KEM-768 to which an owner seals what a seat is to read.
const KEY_BYTES: usize = 1_184;
/// An executor and its standbys.
const MOST_SEATS: usize = 4;
/// To whom the runs of one task may pay.
const MOST_PAYEES: usize = 16;
/// Lines in one bill, and slots in all of them.
const MOST_LINES: usize = 32;
const MOST_SLOTS: u64 = 1_024;
/// Leaves in one beat, as Chronolog has it.
const MOST_LEAVES: u64 = 1 << 20;
/// What a number of JavaScript holds exactly, as Chronolog bounds the fuel of a run.
const MOST_UNITS: u64 = (1 << 53) - 1;
/// How long anything may take. So no sum of a few times is ever too great.
const MOST_WAIT: u64 = 366 * 24 * 3_600_000;

/// Chronolog's word for whether the entry declares a content, by its hash.
mod host {
    #[link(wasm_import_module = "state")]
    extern "C" {
        pub fn declared(hash: *const u8) -> u32;
    }
}
fn declared(content: &Id) -> bool {
    unsafe { host::declared(content.as_ptr()) == 1 }
}

record! {
    /// What the contract begins with, and so what its id stands for.
    Terms {
        /// So many beats are kept of each executor.
        keep: u64 = "keep",
        asset: Id = "asset" as "Everything is paid in" (asset),
        /// Each executor writes one beat for each period of so many ms, in the next one.
        beat_ms: u64 = "beatMs" (span),
        /// How long after the end of a task its last slots can be billed.
        bill_ms: u64 = "billMs" as "How long after its end a task can be billed" (span),
        /// Of a bill or an act, what an executor locks for it who never lost a bond.
        bond_bps: u64 = "bondBps" as "The part of a bill that is locked as a bond" (bps),
        answer_ms: u64 = "answerMs" as "How long an answer may take" (span),
        /// The account whose members judge.
        checkers: Id = "checkers" as "The account whose members judge",
        /// What they get from each who was wrong.
        judge_fee: Amount = "judgeFee" as "What the judges get from each who was wrong" (sum "asset"),
        /// How long one can ask about a bill or an act, and say that an answer is wrong.
        window_ms: u64 = "windowMs" as "How long a bill can be questioned" (span),
        /// Of a lost bond, once the judges have theirs, what goes to who found it.
        finder_bps: u64 = "finderBps" as "What goes to who found a fault" (bps),
        verdict_ms: u64 = "verdictMs" (span),
        max_slashes: u64 = "maxSlashes" as "Who lost so many bonds is out",
        /// What a question costs that is answered. It is the executor's.
        question_fee: Amount = "questionFee" as "What a question costs" (sum "asset"),
        challenge_bond_bps: u64 = "challengeBondBps" as "The bond for a challenge" (bps),
    }
}
record! {
    /// `exec/<id>`: what somebody offers, what lies for it, and what they are known for.
    Exec {
        bond: Amount = "bond" as "The bond" (sum "terms:asset"),
        locked: Amount = "locked" as "Of it, locked for bills" (sum "terms:asset"),
        since_ms: u64 = "sinceMs" (time),
        slashes: u64 = "slashes" as "Bonds lost",
        /// So many slots were paid.
        completed: u64 = "completed" as "Runs that were paid",
        /// For each slot.
        least_each: Amount = "leastEach" as "The least for each run" (sum "terms:asset"),
        /// For 10^9 units.
        least_price: Amount = "leastPrice" as "The least price for a billion units" (sum "terms:asset"),
    }
}
record! {
    /// It serves the slots that are due from `from_ms` on and before `until_ms`.
    Seat {
        who: Id = "who",
        /// The first slot that it hasn't billed.
        next: u64 = "next",
        from_ms: Option<u64> = "fromMs" (time),
        until_ms: Option<u64> = "untilMs" (time),
    }
}
impl Seat {
    fn serves(&self, due: u64) -> bool {
        self.from_ms.is_some_and(|from| base::serves(from, self.until_ms.unwrap_or(u64::MAX), due))
    }
}
record! {
    /// What the runs of a task may pay by themselves.
    MayPay {
        to: Vec<Id> = "to" as "To these alone",
        /// At most so much in each period.
        each: Amount = "each" as "At most so much in each period" (sum "terms:asset"),
        total: Amount = "total" as "At most so much in all" (sum "terms:asset"),
        /// How long after a slot was due it may still act.
        late_ms: u64 = "lateMs" as "How long after its time a run may still pay" (span),
        /// How long an act stands announced, so that it can be stopped. 0: it pays at once.
        wait_ms: u64 = "waitMs" as "How long a payment can be stopped" (span),
        period_ms: u64 = "periodMs" as "How long a period is" (span),
    }
}
record! { Spent { all: Amount = "all", latest: Amount = "latest", period: u64 = "period", } }
record! {
    /// `deal/<id>`: a task that somebody has run for pay, until all of it is over.
    Deal {
        /// So many bills and acts haven't ended.
        open: u64 = "open" as "Bills and payments that wait",
        /// The id of its record in Chronolog.
        task: Id = "task" as "The task in the log",
        used: Spent = "used",
        /// What lies for acts.
        aside: Amount = "aside" as "What lies here for its payments" (sum "terms:asset"),
        owner: Id = "owner",
        /// For 10^9 units.
        price: Amount = "price" as "The price for a billion units" (sum "terms:asset"),
        seats: Vec<Seat> = "seats" as "Who runs it",
        /// What lies for bills.
        escrow: Amount = "escrow" as "What lies here for its runs" (sum "terms:asset"),
        may_pay: Option<MayPay> = "mayPay" as "What its runs may pay by themselves",
        ended_ms: Option<u64> = "endedMs" (time),
        every_ms: u64 = "everyMs" (span),
        first_ms: u64 = "firstMs" (time),
        grace_ms: u64 = "graceMs" (span),
        /// The first slot that may still act.
        next_act: u64 = "nextAct",
        /// What a slot is paid beside its units.
        per_slot: Amount = "perSlot" (sum "terms:asset"),
        until_ms: u64 = "untilMs" (time),
        max_units: u64 = "maxUnits",
    }
}
impl Deal {
    /// No slot is due after that.
    fn over_ms(&self) -> u64 {
        self.ended_ms.map_or(self.until_ms, |ended| ended.min(self.until_ms))
    }
    fn due(&self, n: u64) -> Result<u64, No> {
        base::due(&Every { first_ms: self.first_ms, every_ms: self.every_ms, until_ms: self.over_ms() }, n).ok_or(OUT_OF_TURN)
    }
    fn seat_of(&self, who: &Id) -> Result<usize, No> {
        self.seats.iter().position(|s| s.who == *who).ok_or(NOT_AUTHORIZED)
    }
    /// The period in whose beat a run of this seat stands.
    fn place(&self, cfg: &Terms, due: u64, seat: usize) -> Result<u64, No> {
        base::turn_from(due, self.grace_ms, seat as u64).and_then(|at| base::period(at, cfg.beat_ms)).ok_or(MALFORMED)
    }
}
record! { Beat { root: Id = "root", count: u64 = "count", period: u64 = "period", } }
names! { Standing { Open = "open", Answered = "answered", Challenged = "challenged", } }
record! {
    /// Somebody asked about a slot of a bill or an act.
    Asked {
        n: u64 = "n",
        /// From when its time runs.
        at: u64 = "at" (time),
        who: Id = "who",
        /// What whoever asked put up against the answer.
        bond: Amount = "bond" (sum "terms:asset"),
        leaf: Option<Id> = "leaf",
        said: Option<Claim> = "said",
        state: Standing = "state",
    }
}
record! {
    /// `item/<id>`: slots that were billed, or an act, until nobody can ask about it any more.
    Item {
        /// Whom an act pays. None: it is a bill, which pays its executor.
        to: Option<Id> = "to" as "Who is paid",
        /// What is still to be paid.
        pay: Amount = "pay" as "What is still to be paid" (sum "terms:asset"),
        asks: Vec<Asked> = "asks",
        deal: Id = "deal",
        /// Of an act, the run that asked for it.
        leaf: Option<Id> = "leaf",
        seat: u64 = "seat",
        /// The slots are those from `first` on, and `after` isn't one of them.
        after: u64 = "after",
        first: u64 = "first",
        /// Of a bill, the units that it counts for each slot.
        units: u64 = "units",
        /// What it was about at first, whether it is paid or not.
        worth: Amount = "worth" (sum "terms:asset"),
        locked: Amount = "locked" (sum "terms:asset"),
        /// Of an act, from when it can be carried out.
        pays_ms: u64 = "paysMs" as "Can be paid from" (time),
        /// From when the time to ask runs.
        since_ms: u64 = "sinceMs" (time),
        executor: Id = "executor",
    }
}
record! {
    /// One line of a bill: for each slot of `first..after` its price, and `units`, of which every one of them took at least so many.
    Line { after: u64 = "after" as "Up to this run, and without it", first: u64 = "first" as "From this run on", units: u64 = "units" as "Units of each", deal_id: Id = "dealId" as "The task" (row "deal/"), }
}
record! {
    /// What a leaf of Chronolog's stands for beside its task and slot (`chronolog-task-leaf/v1`).
    Opening { act: Id = "act", salt: Id = "salt", fresh: Id = "fresh", units: u64 = "units", output: Id = "output", result: Id = "result", }
}
choice! {
    Wish {
        /// Takes the deposit into the bond, and sets what its maker takes.
        Offer = "offer" as "Offer to run tasks, with a bond" { kem_key: Rc<[u8]> = "kemKey" as "The key that tasks are sealed for", deposit: Amount = "deposit" as "Added to the bond" (sum "terms:asset"), executor: Id = "executor" as "Who runs them", least_each: Amount = "leastEach" as "The least for each run" (sum "terms:asset"), least_price: Amount = "leastPrice" as "The least price for a billion units" (sum "terms:asset") },
        Withdraw = "withdraw" as "Take some of the bond back" { amount: Amount = "amount" as "How much" (sum "terms:asset"), executor: Id = "executor" as "Whose bond" (row "exec/") },
        Begin = "begin" as "Have a task run again and again, for pay" {
            task: Id = "task" as "The task in the log",
            aside: Amount = "aside" as "Set aside for what its runs pay" (sum "terms:asset"),
            owner: Id = "owner" as "Whose task it is",
            price: Amount = "price" as "The price for a billion units" (sum "terms:asset"),
            seats: Vec<Id> = "seats" as "Who runs it" (row "exec/"),
            escrow: Amount = "escrow" as "Set aside for its runs" (sum "terms:asset"),
            may_pay: Option<MayPay> = "mayPay" as "What its runs may pay by themselves",
            every_ms: u64 = "everyMs" as "One run in each" (span),
            first_ms: u64 = "firstMs" as "The first run" (time),
            grace_ms: u64 = "graceMs" as "How late a run may be" (span),
            per_slot: Amount = "perSlot" as "For each run beside its units" (sum "terms:asset"),
            until_ms: u64 = "untilMs" as "No run after" (time),
            max_units: u64 = "maxUnits" as "At most so many units in each run"
        },
        /// A seat serves the task from now on.
        Take = "take" as "Take a seat and run the task" { deal_id: Id = "dealId" as "The task" (row "deal/"), executor: Id = "executor" as "Who runs it" },
        /// And no slot after now, for good.
        Leave = "leave" as "Leave a seat, for good" { deal_id: Id = "dealId" as "The task" (row "deal/"), executor: Id = "executor" as "Who leaves" },
        TopUp = "topUp" as "Set more aside for a task" { aside: Amount = "aside" as "For what its runs pay" (sum "terms:asset"), deal_id: Id = "dealId" as "The task" (row "deal/"), escrow: Amount = "escrow" as "For its runs" (sum "terms:asset") },
        /// No slot is due any more after now.
        End = "end" as "End a task now" { deal_id: Id = "dealId" as "The task" (row "deal/") },
        /// Gives back what is left, once nothing can be billed any more.
        Finish = "finish" as "Give back what is left of a task" { deal_id: Id = "dealId" as "The task" (row "deal/") },
        /// The list of leaves of one period, by its root in Chronolog's state tree. The entry declares the file that has them and the sealed outputs.
        Beat = "beat" as "Write down the runs of a period" { root: Id = "root", count: u64 = "count" as "So many runs", period: u64 = "period", executor: Id = "executor" as "Who ran them", file_hash: Id = "fileHash" },
        Bill = "bill" as "Bill runs" { lines: Vec<Line> = "lines", executor: Id = "executor" as "Who ran them" },
        /// Pays what the run of a slot says, which `opening` shows.
        Pay = "pay" as "Pay what a run says" { slot: u64 = "slot" as "The run", payee: Id = "payee" as "Who is paid", amount: Amount = "amount" as "How much" (sum "terms:asset"), deal_id: Id = "dealId" as "The task" (row "deal/"), opening: Opening = "opening", executor: Id = "executor" as "Who ran it" },
        /// An act has waited long enough.
        CarryOut = "carryOut" as "Carry out a payment that has waited long enough" { item_id: Id = "itemId" as "The payment" (row "item/") },
        Stop = "stop" as "Stop a payment" { party: Id = "party" as "Who stops it", item_id: Id = "itemId" as "The payment" (row "item/") },
        Question = "question" as "Question a run, for a fee" { slot: u64 = "slot" as "The run", asker: Id = "asker" as "Who asks", item_id: Id = "itemId" as "The bill or payment" (row "item/") },
        /// Whoever has it can show it: the leaf says by itself whose it is.
        Answer = "answer" as "Answer a question about a run" { asker: Id = "asker" as "Who asked", index: u64 = "index", proof: Rc<[u8]> = "proof", item_id: Id = "itemId" as "The bill or payment" (row "item/"), opening: Opening = "opening" },
        /// What was shown is wrong, says whoever asked for it.
        Challenge = "challenge" as "Say that an answer is wrong, with a bond" { asker: Id = "asker" as "Who says so", item_id: Id = "itemId" as "The bill or payment" (row "item/") },
        Settle = "settle" as "Settle a bill or a payment" { item_id: Id = "itemId" as "The bill or payment" (row "item/") },
    }
}

fn beat_key(cfg: &Terms, who: &Id, period: u64) -> Vec<u8> { [&b"beat/"[..], who, &((period % cfg.keep) as u16).to_be_bytes()].concat() }

fn deal_id(me: &Id, owner: &Id, task: &Id) -> Id {
    prefixed("chronolog-ledger/tasks/deal/v1\0", &[&me[..], owner, task].concat())
}
fn line_id(deal: &Id, seat: u64, first: u64) -> Id {
    prefixed("chronolog-ledger/tasks/line/v1\0", &[&deal[..], &seat.to_be_bytes(), &first.to_be_bytes()].concat())
}
fn act_id(deal: &Id, slot: u64) -> Id {
    prefixed("chronolog-ledger/tasks/act/v1\0", &[&deal[..], &slot.to_be_bytes()].concat())
}
/// Chronolog's leaf of a slot (`leafOf` in `@chronolog/derivations/standing`).
fn leaf_of(task: &Id, n: u64, o: &Opening) -> Id {
    prefixed("chronolog-task-leaf/v1\0", &[&o.salt[..], task, &n.to_be_bytes(), &o.fresh, &o.result, &o.units.to_be_bytes(), &o.output, &o.act].concat())
}
fn hex(id: &Id) -> String {
    id.iter().fold(String::with_capacity(64), |mut text, b| {
        let _ = write!(text, "{b:02x}");
        text
    })
}
/// Chronolog's hash of what a run asks to be done (`actHash` there), where that is `{ amount, kind: 'pay', to }`.
fn act_hash(task: &Id, n: u64, to: &Id, amount: u128) -> Id {
    let text = format!(r#"{{"n":{n},"task":"{}","what":{{"amount":"{amount}","kind":"pay","to":"{}"}}}}"#, hex(task), hex(to));
    prefixed("chronolog-task-act/v1\0", text.as_bytes())
}
/// Where an account keeps what its members found (`recordResult` in the kit): `note/result/` and the leaf in Base64.
fn note_key(leaf: &Id) -> Vec<u8> {
    const DIGITS: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut key = b"note/result/".to_vec();
    for three in leaf.chunks(3) {
        let at = |i: usize| u32::from(three.get(i).copied().unwrap_or(0));
        let n = at(0) << 16 | at(1) << 8 | at(2);
        key.extend((0..4).map(|i| if i <= three.len() { DIGITS[(n >> (18 - 6 * i) & 63) as usize] } else { b'=' }));
    }
    key
}
fn claim_of(o: &Opening) -> Claim {
    let mut all = [0; 40];
    all[..32].copy_from_slice(&o.result);
    all[32..].copy_from_slice(&o.units.to_be_bytes());
    all
}
fn numbers(claim: &Claim) -> Said {
    let number = |bytes: &[u8]| bytes.iter().fold(0u128, |n, b| n << 8 | u128::from(*b));
    Said { high: number(&claim[..16]), low: number(&claim[16..32]), units: number(&claim[32..]) as u64 }
}
/// Whether `leaf` is item `index` of the list whose root and length the beat has.
fn stands_in(beat: &Beat, index: u64, leaf: &Id, proof: &[u8]) -> bool {
    let Ok(step) = i64::try_from(index) else { return false };
    let value = encode(leaf);
    let limits = Limits::of(1, 0, 1, layout::depth(beat.count) as usize, value.len());
    let mut store = Store::with_most(4 * limits.nodes + 64);
    let Ok(tree) = store.open_witness(&beat.root, proof, limits) else { return false };
    matches!(store.get(tree, &[]), Ok(Answer::Container(_, layout::Kind::List, count)) if count == beat.count)
        && matches!(store.get(tree, &[layout::number(step)]), Ok(Answer::Value(_, bytes)) if bytes[..] == value[..])
}

/// An amount, for a few of which together there is room then.
fn sum(n: &Amount) -> Result<u128, No> {
    if n.is_u128() && n.low() <= MOST { Ok(n.low()) } else { Err(MALFORMED) }
}
fn bounded(n: Option<u128>) -> Result<u128, No> {
    n.filter(|n| *n <= MOST).ok_or(BILLING_INVALID)
}
fn more(n: &mut Amount, by: &Amount) -> Result<(), No> {
    *n = Amount::from_u128(n.low().checked_add(sum(by)?).filter(|n| *n <= MOST).ok_or(MALFORMED)?);
    Ok(())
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

impl Terms {
    fn times(&self) -> Times {
        Times { window_ms: self.window_ms, answer_ms: self.answer_ms, verdict_ms: self.verdict_ms }
    }
    fn bars(&self, x: &Exec) -> bool {
        x.slashes >= self.max_slashes
    }
    /// What an executor locks for one bill or act.
    fn lock(&self, x: &Exec, worth: u128) -> Result<u128, No> {
        bounded(bond_required(worth, effective_bond_bps(self.bond_bps, x.slashes)).map(|n| n.max(self.judge_fee.low())))
    }
    /// What whoever challenges puts up. An owner must not gain by a challenge that nobody answers.
    fn challenge_bond(&self, worth: u128) -> Result<u128, No> {
        bounded(bond_required(worth, self.challenge_bond_bps).map(|n| n.max(self.judge_fee.low())))
    }
    /// The beat is there until the last question about an item can be answered, whose time to ask begins at `since`.
    fn keeps(&self, period: u64, since: u64) -> bool {
        base::kept(period, self.beat_ms, self.keep, since + self.window_ms + self.answer_ms)
    }
}
impl Asked {
    fn now(&self) -> base::Asked {
        match self.state {
            Standing::Open => base::Asked::Open,
            Standing::Answered => base::Asked::Answered,
            Standing::Challenged => base::Asked::Challenged,
        }
    }
}

fn exec(state: &State, id: &Id) -> Result<Exec, No> {
    state.get::<Exec>(&exec_key(id))?.ok_or(NOT_FOUND)
}
fn deal(state: &State, id: &Id) -> Result<Deal, No> {
    state.get::<Deal>(&deal_key(id))?.ok_or(NOT_FOUND)
}
fn item(state: &State, id: &Id) -> Result<Item, No> {
    state.get::<Item>(&item_key(id))?.ok_or(NOT_FOUND)
}
fn beat(state: &State, cfg: &Terms, who: &Id, period: u64) -> Result<Option<Beat>, No> {
    Ok(state.get::<Beat>(&beat_key(cfg, who, period))?.filter(|b| b.period == period))
}

/// Whether slots belong to a seat, by the beats that the log has. Slots that lie near each other stand in the same beats, so each is looked up once.
struct Looks<'a> { state: &'a State, cfg: &'a Terms, deal: &'a Deal, last: [Option<(u64, bool)>; MOST_SEATS] }
impl Looks<'_> {
    fn beat(&mut self, seat: usize, period: u64) -> Result<bool, No> {
        if let Some((of, there)) = self.last[seat] {
            if of == period {
                return Ok(there);
            }
        }
        let there = beat(self.state, self.cfg, &self.deal.seats[seat].who, period)?.is_some();
        self.last[seat] = Some((period, there));
        Ok(there)
    }
    /// The seat is to be paid for slot `n`. Nothing that was written later could change that.
    fn is_paid(&mut self, seat: usize, n: u64, now: u64) -> Result<(), No> {
        let (cfg, deal) = (self.cfg, self.deal);
        let due = deal.due(n)?;
        let mut seen = [Seen { serves: false, beat: false }; MOST_SEATS];
        for (i, s) in deal.seats.iter().enumerate().take(seat + 1) {
            if !s.serves(due) {
                continue;
            }
            let period = deal.place(cfg, due, i)?;
            if !base::closed(period, cfg.beat_ms, now) {
                return Err(TOO_EARLY);
            }
            if !cfg.keeps(period, now) {
                return Err(TOO_LATE);
            }
            seen[i] = Seen { serves: true, beat: self.beat(i, period)? };
        }
        let [a, b, c, d] = seen;
        if base::payee(a, b, c, d) == Some(seat as u64) { Ok(()) } else { Err(OUT_OF_TURN) }
    }
}

contract::rows! { ROWS;
    TERMS = "terms": Terms,
    exec_key(id) = "exec/": Exec as "Somebody who runs tasks",
    kem_key(id) = "kem/": contract::Raw as "The key that tasks are sealed for",
    deal_key(id) = "deal/": Deal as "A task that somebody has run",
    past_key(id) = "past/": bool as "There was such a task",
    item_key(id) = "item/": Item as "A bill or a payment that waits",
    _(rest) = "beat/": Beat as "The runs of a period",
}
contract::program! { needs, begin, run, first: Terms, input: Wish, rows: ROWS }
/// Nobody who asks can raise this, so it is far above what each thing takes. A bill looks for every slot at the beats of up to four seats.
fn needs(first: Option<&[u8]>, input: Option<&[u8]>) -> Needs {
    let slots = match input.map(decode::<Wish>) {
        Some(Ok(Wish::Bill { lines, .. })) => lines.iter().fold(0u64, |n, l| n.saturating_add(l.after.saturating_sub(l.first))).min(MOST_SLOTS) + 32 * lines.len().min(MOST_LINES) as u64,
        _ => 0,
    };
    Needs::of(5_000 + 32 * slots, first, input)
}
fn begin(cfg: Terms, _: &Question, _: &Mine, state: &mut State) -> Result<Word, No> {
    let times = [cfg.beat_ms, cfg.bill_ms, cfg.answer_ms, cfg.window_ms, cfg.verdict_ms];
    if times.iter().any(|ms| !(1..=MOST_WAIT).contains(ms)) || cfg.finder_bps > 10_000 || cfg.challenge_bond_bps < 10_000 || cfg.max_slashes == 0 {
        return Err(MALFORMED);
    }
    // A beat is there while it is billed, and while somebody can ask about that
    if !(4..=1_024).contains(&cfg.keep) || (cfg.window_ms + cfg.answer_ms) / cfg.beat_ms + 4 > cfg.keep {
        return Err(MALFORMED);
    }
    sum(&cfg.judge_fee)?;
    sum(&cfg.question_fee)?;
    state.set(TERMS, &cfg)?;
    Ok(yes())
}
fn run(wish: Wish, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let cfg = state.get::<Terms>(TERMS)?.ok_or(MALFORMED)?;
    let mut said = yes();
    handle(q, mine, state, &cfg, wish, &mut said)?;
    Ok(said)
}

fn handle(q: &Question, mine: &Mine, state: &mut State, cfg: &Terms, wish: Wish, said: &mut Word) -> Result<(), No> {
    let now = q.at_ms;
    if now > MOST_MS {
        return Err(MALFORMED);
    }
    match wish {
        Wish::Offer { kem_key: key, deposit, executor, least_each, least_price } => {
            speaking(q, mine, &executor, said)?;
            if key.len() != KEY_BYTES {
                return Err(MALFORMED);
            }
            sum(&least_each)?;
            sum(&least_price)?;
            let mut x = state.get::<Exec>(&exec_key(&executor))?.unwrap_or(Exec {
                bond: Amount::ZERO, locked: Amount::ZERO, since_ms: now, slashes: 0, completed: 0, least_each, least_price,
            });
            if cfg.bars(&x) {
                return Err(BARRED);
            }
            more(&mut x.bond, &deposit)?;
            (x.least_each, x.least_price) = (least_each, least_price);
            state.set(&exec_key(&executor), &x)?;
            state.set_bytes(&kem_key(&executor), &key)?;
            said.want(mine.me, cfg.asset, deposit.low());
        }
        Wish::Withdraw { amount, executor } => {
            speaking(q, mine, &executor, said)?;
            if sum(&amount)? == 0 {
                return Err(MALFORMED);
            }
            let mut x = exec(state, &executor)?;
            x.bond = Amount::from_u128(can_withdraw(x.bond.low(), x.locked.low(), amount.low()).ok_or(INSUFFICIENT_BOND)?);
            state.set(&exec_key(&executor), &x)?;
            pay(q, &mine.me, said, &cfg.asset, executor, amount.low())?;
        }
        Wish::Begin { task, aside, owner, price, seats, escrow, may_pay, every_ms, first_ms, grace_ms, per_slot, until_ms, max_units } => {
            speaking(q, mine, &owner, said)?;
            let (costs, held, set_aside) = (sum(&price)?, sum(&escrow)?, sum(&aside)?);
            let twice = (0..seats.len()).any(|i| seats[i] == owner || seats[..i].contains(&seats[i]));
            if !(1..=MOST_SEATS).contains(&seats.len()) || twice || every_ms == 0 || until_ms < first_ms || until_ms <= now || until_ms - now > MOST_WAIT || !(1..=MOST_UNITS).contains(&max_units) {
                return Err(MALFORMED);
            }
            // Before a standby begins, all know whether an earlier seat has the slot. And whoever was last has their time to bill it
            let standbys = seats.len() as u64 - 1;
            if grace_ms > MOST_WAIT || standbys > 0 && grace_ms < 2 * cfg.beat_ms || standbys * grace_ms + 3 * cfg.beat_ms > cfg.bill_ms {
                return Err(MALFORMED);
            }
            // What one slot can cost at most has to be a sum that can be billed
            bounded(bill(max_units, max_units, costs, MOST).and_then(|(most, _)| most.checked_add(sum(&per_slot).ok()?)))?;
            match &may_pay {
                Some(m) => {
                    sum(&m.each)?;
                    sum(&m.total)?;
                    if !(1..=MOST_PAYEES).contains(&m.to.len()) || m.period_ms == 0 || m.late_ms == 0 || m.late_ms > cfg.bill_ms || m.wait_ms > cfg.window_ms {
                        return Err(MALFORMED);
                    }
                }
                None if set_aside > 0 => return Err(MALFORMED),
                None => {}
            }
            let id = deal_id(&mine.me, &owner, &task);
            if state.has(&past_key(&id)) {
                return Err(WRONG_STATE);
            }
            for who in &seats {
                let x = exec(state, who)?;
                if cfg.bars(&x) {
                    return Err(BARRED);
                }
                if price < x.least_price || per_slot < x.least_each {
                    return Err(NOT_OFFERED);
                }
            }
            state.set(&past_key(&id), &true)?;
            state.set(&deal_key(&id), &Deal {
                open: 0, task, used: Spent { all: Amount::ZERO, latest: Amount::ZERO, period: 0 }, aside, owner, price,
                seats: seats.into_iter().map(|who| Seat { who, next: 0, from_ms: None, until_ms: None }).collect(),
                escrow, may_pay, ended_ms: None, every_ms, first_ms, grace_ms, next_act: 0, per_slot, until_ms, max_units,
            })?;
            said.want(mine.me, cfg.asset, held + set_aside);
        }
        Wish::Take { deal_id: id, executor } => {
            speaking(q, mine, &executor, said)?;
            let mut d = deal(state, &id)?;
            let seat = d.seat_of(&executor)?;
            if cfg.bars(&exec(state, &executor)?) {
                return Err(BARRED);
            }
            if d.seats[seat].from_ms.is_some() || now >= d.over_ms() {
                return Err(WRONG_STATE);
            }
            d.seats[seat].from_ms = Some(now);
            state.set(&deal_key(&id), &d)?;
        }
        Wish::Leave { deal_id: id, executor } => {
            speaking(q, mine, &executor, said)?;
            let mut d = deal(state, &id)?;
            let seat = d.seat_of(&executor)?;
            if d.seats[seat].until_ms.is_some() {
                return Err(WRONG_STATE);
            }
            d.seats[seat].until_ms = Some(now);
            state.set(&deal_key(&id), &d)?;
        }
        Wish::TopUp { aside, deal_id: id, escrow } => {
            let mut d = deal(state, &id)?;
            speaking(q, mine, &d.owner, said)?;
            if now >= d.over_ms() || d.may_pay.is_none() && aside != Amount::ZERO {
                return Err(WRONG_STATE);
            }
            more(&mut d.escrow, &escrow)?;
            more(&mut d.aside, &aside)?;
            state.set(&deal_key(&id), &d)?;
            said.want(mine.me, cfg.asset, escrow.low() + aside.low());
        }
        Wish::End { deal_id: id } => {
            let mut d = deal(state, &id)?;
            speaking(q, mine, &d.owner, said)?;
            if now >= d.over_ms() {
                return Err(WRONG_STATE);
            }
            d.ended_ms = Some(now);
            state.set(&deal_key(&id), &d)?;
        }
        Wish::Finish { deal_id: id } => {
            let d = deal(state, &id)?;
            if d.open > 0 {
                return Err(WRONG_STATE);
            }
            if !base::passed(d.over_ms(), cfg.bill_ms, now) {
                return Err(TOO_EARLY);
            }
            pay(q, &mine.me, said, &cfg.asset, d.owner, d.escrow.low() + d.aside.low())?;
            state.drop(&deal_key(&id));
        }
        Wish::Beat { root, count, period, executor, file_hash } => {
            speaking(q, mine, &executor, said)?;
            // No root counts whose leaves and outputs aren't to be had
            if !(1..=MOST_LEAVES).contains(&count) || !declared(&file_hash) {
                return Err(MALFORMED);
            }
            exec(state, &executor)?;
            if !base::in_beat(period, cfg.beat_ms, now) {
                return Err(if base::closed(period, cfg.beat_ms, now) { TOO_LATE } else { TOO_EARLY });
            }
            if beat(state, cfg, &executor, period)?.is_some() {
                return Err(WRONG_STATE);
            }
            state.set(&beat_key(cfg, &executor, period), &Beat { root, count, period })?;
        }
        Wish::Bill { lines, executor } => {
            speaking(q, mine, &executor, said)?;
            let slots = lines.iter().fold(0u64, |n, l| n.saturating_add(l.after.saturating_sub(l.first)));
            if !(1..=MOST_LINES).contains(&lines.len()) || slots > MOST_SLOTS {
                return Err(MALFORMED);
            }
            for line in &lines {
                bill_line(state, cfg, &executor, line, now)?;
            }
        }
        Wish::Pay { slot, payee, amount, deal_id: id, opening, executor } => {
            speaking(q, mine, &executor, said)?;
            let mut d = deal(state, &id)?;
            let seat = d.seat_of(&executor)?;
            let mut x = exec(state, &executor)?;
            if cfg.bars(&x) {
                return Err(BARRED);
            }
            let may = d.may_pay.as_ref().ok_or(NOT_OFFERED)?;
            let (due, worth) = (d.due(slot)?, sum(&amount)?);
            if !may.to.contains(&payee) {
                return Err(NOT_OFFERED);
            }
            if !d.seats[seat].serves(due) {
                return Err(OUT_OF_TURN);
            }
            if base::turn_from(due, d.grace_ms, seat as u64).ok_or(MALFORMED)? > now {
                return Err(TOO_EARLY);
            }
            if !base::may_act(d.next_act, slot, due, may.late_ms, now) {
                return Err(if slot < d.next_act { WRONG_STATE } else { TOO_LATE });
            }
            if worth == 0 || opening.act != act_hash(&d.task, slot, &payee, worth) || opening.units > d.max_units || !claimable(&numbers(&claim_of(&opening))) {
                return Err(MALFORMED);
            }
            // Its beat may not be there yet, so there is time to ask from when it has to be
            let period = d.place(cfg, due, seat)?;
            let since = now.max((period + 2) * cfg.beat_ms);
            if !cfg.keeps(period, since) {
                return Err(TOO_LATE);
            }
            let limit = Limit { total: may.total.low(), once: MOST, each: may.each.low(), period_ms: may.period_ms };
            let used = Used { all: d.used.all.low(), period: d.used.period, latest: d.used.latest.low() };
            let used = rights::take(&limit, &used, now, worth).ok_or(BILLING_INVALID)?;
            let wait = may.wait_ms;
            let need = cfg.lock(&x, worth)?;
            let locked = open(&mut d.aside, &mut x, worth, need)?;
            d.used = Spent { all: Amount::from_u128(used.all), latest: Amount::from_u128(used.latest), period: used.period };
            d.next_act = base::acted(slot).ok_or(MALFORMED)?;
            d.open += 1;
            state.set(&item_key(&act_id(&id, slot)), &Item {
                to: Some(payee), pay: if wait == 0 { Amount::ZERO } else { amount }, asks: Vec::new(), deal: id, leaf: Some(leaf_of(&d.task, slot, &opening)), seat: seat as u64, after: slot + 1, first: slot,
                units: 0, worth: amount, locked, pays_ms: now + wait, since_ms: since, executor,
            })?;
            state.set(&deal_key(&id), &d)?;
            state.set(&exec_key(&executor), &x)?;
            if wait == 0 {
                pay(q, &mine.me, said, &cfg.asset, payee, worth)?;
            }
        }
        Wish::CarryOut { item_id: id } => {
            let mut i = item(state, &id)?;
            let Some(to) = i.to.filter(|_| i.pay != Amount::ZERO) else { return Err(WRONG_STATE) };
            if now < i.pays_ms {
                return Err(TOO_EARLY);
            }
            // While there is a question it waits with the act for its answer
            let (_, ends) = ending(mine, cfg, &i, now)?;
            if !ends.iter().all(|e| matches!(e, End::Stands)) {
                return Err(WRONG_STATE);
            }
            pay(q, &mine.me, said, &cfg.asset, to, i.pay.low())?;
            i.pay = Amount::ZERO;
            state.set(&item_key(&id), &i)?;
        }
        Wish::Stop { party, item_id: id } => {
            let i = item(state, &id)?;
            speaking(q, mine, &party, said)?;
            if party != deal(state, &i.deal)?.owner && party != cfg.checkers {
                return Err(NOT_AUTHORIZED);
            }
            if i.to.is_none() || i.pay == Amount::ZERO {
                return Err(WRONG_STATE);
            }
            if now >= i.pays_ms {
                return Err(TOO_LATE);
            }
            // That it was stopped is nobody's fault. What was found against it stays one
            let (how, ends) = ending(mine, cfg, &i, now)?;
            end_item(q, mine, state, cfg, &id, i, if base::lost(how) { how } else { End::Silent }, &ends, said)?;
        }
        Wish::Question { slot, asker, item_id: id } => {
            let mut i = item(state, &id)?;
            speaking(q, mine, &asker, said)?;
            let d = deal(state, &i.deal)?;
            if asker == i.executor || asker != d.owner && asker != cfg.checkers && d.seat_of(&asker).is_err() {
                return Err(NOT_AUTHORIZED);
            }
            if !(i.first..i.after).contains(&slot) {
                return Err(MALFORMED);
            }
            // One wrong slot takes the whole item, so one question each is enough, and nobody takes the place of another
            if i.asks.iter().any(|a| a.who == asker) {
                return Err(WRONG_STATE);
            }
            if base::passed(i.since_ms, cfg.window_ms, now) {
                return Err(TOO_LATE);
            }
            i.asks.push(Asked { n: slot, at: now.max(i.since_ms), who: asker, bond: Amount::ZERO, leaf: None, said: None, state: Standing::Open });
            state.set(&item_key(&id), &i)?;
            said.want(mine.me, cfg.asset, cfg.question_fee.low());
        }
        Wish::Answer { asker, index, proof, item_id: id, opening } => {
            let mut i = item(state, &id)?;
            let d = deal(state, &i.deal)?;
            let at = i.asks.iter().position(|a| a.who == asker && a.state == Standing::Open).ok_or(NOT_FOUND)?;
            let n = i.asks[at].n;
            if base::passed(i.asks[at].at, cfg.answer_ms, now) {
                return Err(TOO_LATE);
            }
            let (leaf, claim) = (leaf_of(&d.task, n, &opening), claim_of(&opening));
            // A bill counts no more units than the run took, and an act is that of this run
            if opening.units < i.units || opening.units > d.max_units || !claimable(&numbers(&claim)) || i.leaf.is_some_and(|acted| acted != leaf) {
                return Err(MALFORMED);
            }
            let period = d.place(cfg, d.due(n)?, i.seat as usize)?;
            let there = beat(state, cfg, &i.executor, period)?.ok_or(NOT_FOUND)?;
            if !stands_in(&there, index, &leaf, &proof) {
                return Err(MALFORMED);
            }
            let a = &mut i.asks[at];
            (a.state, a.at, a.leaf, a.said) = (Standing::Answered, now, Some(leaf), Some(claim));
            state.set(&item_key(&id), &i)?;
        }
        Wish::Challenge { asker, item_id: id } => {
            let mut i = item(state, &id)?;
            speaking(q, mine, &asker, said)?;
            let bond = cfg.challenge_bond(i.worth.low())?;
            let a = i.asks.iter_mut().find(|a| a.who == asker).ok_or(NOT_FOUND)?;
            if a.state != Standing::Answered {
                return Err(WRONG_STATE);
            }
            if base::passed(a.at, cfg.window_ms, now) {
                return Err(TOO_LATE);
            }
            (a.state, a.at, a.bond) = (Standing::Challenged, now, Amount::from_u128(bond));
            state.set(&item_key(&id), &i)?;
            said.want(mine.me, cfg.asset, bond);
        }
        Wish::Settle { item_id: id } => {
            let i = item(state, &id)?;
            let (how, ends) = ending(mine, cfg, &i, now)?;
            end_item(q, mine, state, cfg, &id, i, how, &ends, said)?;
        }
    }
    Ok(())
}

/// Takes `worth` out of the pot and locks `need` of the bond for it alone.
fn open(pot: &mut Amount, x: &mut Exec, worth: u128, need: u128) -> Result<Amount, No> {
    if worth > pot.low() {
        return Err(BILLING_INVALID);
    }
    let left = base::take(pot.low(), x.bond.low(), x.locked.low(), worth, need).ok_or(INSUFFICIENT_BOND)?;
    (*pot, x.locked) = (Amount::from_u128(left.pot), Amount::from_u128(left.locked));
    Ok(Amount::from_u128(need))
}

fn bill_line(state: &mut State, cfg: &Terms, executor: &Id, line: &Line, now: u64) -> Result<(), No> {
    let mut d = deal(state, &line.deal_id)?;
    let seat = d.seat_of(executor)?;
    if !base::bills(d.seats[seat].next, line.first, line.after, MOST_SLOTS) {
        return Err(WRONG_STATE);
    }
    if base::passed(d.over_ms(), cfg.bill_ms, now) {
        return Err(TOO_LATE);
    }
    let mut looks = Looks { state: &*state, cfg, deal: &d, last: [None; MOST_SEATS] };
    for n in line.first..line.after {
        looks.is_paid(seat, n, now)?;
    }
    let (units, _) = bill(line.units, d.max_units, d.price.low(), MOST).ok_or(BILLING_INVALID)?;
    let worth = bounded(units.checked_add(d.per_slot.low()).and_then(|n| n.checked_mul(u128::from(line.after - line.first))))?;
    let mut x = exec(state, executor)?;
    let need = cfg.lock(&x, worth)?;
    let locked = open(&mut d.escrow, &mut x, worth, need)?;
    d.seats[seat].next = line.after;
    d.open += 1;
    let worth = Amount::from_u128(worth);
    state.set(&item_key(&line_id(&line.deal_id, seat as u64, line.first)), &Item {
        to: None, pay: worth, asks: Vec::new(), deal: line.deal_id, leaf: None, seat: seat as u64, after: line.after, first: line.first, units: line.units, worth, locked, pays_ms: now, since_ms: now,
        executor: *executor,
    })?;
    state.set(&deal_key(&line.deal_id), &d)?;
    state.set(&exec_key(executor), &x)
}

/// What an item comes to now, and each question about it. Whoever asks for this has to name the note of every leaf that was challenged, whether it is there or not: nobody leaves one out.
fn ending(mine: &Mine, cfg: &Terms, i: &Item, now: u64) -> Result<(End, Vec<End>), No> {
    let mut how = base::unasked(i.since_ms, cfg.times(), now);
    let mut ends = Vec::with_capacity(i.asks.len());
    for a in &i.asks {
        let mut found = Found::Nothing;
        if let (Standing::Challenged, Some(leaf), Some(claim)) = (a.state, &a.leaf, &a.said) {
            if let Some(note) = mine.read_bytes(&cfg.checkers, &note_key(leaf))?.and_then(|n| Claim::try_from(n).ok()) {
                found = if same(&numbers(&note), &numbers(claim)) { Found::Same } else { Found::Other };
            }
        }
        let end = base::says(a.now(), a.at, cfg.times(), found, now);
        how = base::join(how, end);
        ends.push(end);
    }
    Ok((how, ends))
}

/// The one end of an item, and of all questions about it.
fn end_item(q: &Question, mine: &Mine, state: &mut State, cfg: &Terms, id: &Id, i: Item, how: End, ends: &[End], said: &mut Word) -> Result<(), No> {
    let (mut d, mut x) = (deal(state, &i.deal)?, exec(state, &i.executor)?);
    let (locked, fee) = (i.locked.low(), cfg.judge_fee.low());
    let rest = if matches!(how, End::Refuted) { locked - fee.min(locked) } else { locked };
    let (_, reward, _) = slash_split(rest, 0, cfg.finder_bps);
    let s = base::share(how, i.pay.low(), locked, fee, reward).ok_or(TOO_EARLY)?;
    let left = base::release(x.bond.low(), x.locked.low(), locked, s.freed).ok_or(MALFORMED)?;
    (x.bond, x.locked) = (Amount::from_u128(left.bond), Amount::from_u128(left.locked));
    let over = base::lost(how);
    if over {
        x.slashes = x.slashes.saturating_add(1);
    } else if i.to.is_none() && matches!(how, End::Stands) {
        x.completed = x.completed.saturating_add(i.after - i.first);
    }
    d.open = d.open.checked_sub(1).ok_or(MALFORMED)?;
    // It is lost by the first that it is lost by, as `join` has it
    let finder = i.asks.iter().zip(ends).find(|(_, e)| base::lost(**e)).map_or(d.owner, |(a, _)| a.who);
    let mut pays = vec![(i.to.unwrap_or(i.executor), s.payee), (d.owner, s.back), (d.owner, s.owner), (finder, s.finder), (cfg.checkers, s.judges)];
    for (a, end) in i.asks.iter().zip(ends) {
        let r = base::returns(a.now(), *end, over, cfg.question_fee.low(), a.bond.low(), fee);
        pays.extend([(a.who, r.fee_back), (i.executor, r.fee_paid), (a.who, r.bond_back), (i.executor, r.bond_paid), (cfg.checkers, r.judges)]);
    }
    state.set(&deal_key(&i.deal), &d)?;
    state.set(&exec_key(&i.executor), &x)?;
    state.drop(&item_key(id));
    // One give for each who gets something: an answer has room for 32
    let mut all: Vec<(Id, u128)> = Vec::new();
    for (to, amount) in pays {
        match all.iter_mut().find(|(who, _)| *who == to) {
            Some((_, n)) => *n = n.checked_add(amount).ok_or(MALFORMED)?,
            None => all.push((to, amount)),
        }
    }
    for (to, amount) in all {
        pay(q, &mine.me, said, &cfg.asset, to, amount)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests;
