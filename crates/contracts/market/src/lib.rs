//! A pool of two assets. Anybody trades one for the other at the price that what lies in it makes, or puts some in and takes it out again. Who has a part
//! in it has shares, which are an asset that the pool issues.
//!
//! Its first owner can choose a limit, for as long as it lasts (Spec 17 §9). Then only one part in `days` of each asset leaves in a day, in the order in which people
//! said that they leave; and whoever holds enough of the shares, or somebody named, can stop the trading for a while. Nobody can stop the leaving.
//!
//! What is done here is only to read the question and write the answer. What a share is worth, one base decides, whatever the terms say (`pool`). Another one says who
//! can have theirs, and who may stop it (`leaving`). What is proved stands there.
//!
//! With a limit it can also name somebody who may give the pool another program (§8). Everybody sees that beforehand, for as long as leaving takes at the most and then the
//! notice on top. It holds only once everybody who had left has all that is theirs: so nobody's way out is ever decided by a program they did not know.
use contract::account::says;
use contract::{choice, decode, record, Amount, Goes, Id, Look, No, Question, Yes, MALFORMED};
use leaving::{announce, begin, bring, may_stop, on, take, Kept, Queue};
use pool::{leave, open, trade, Pool, Terms};

record! {
    Limit {
        /// One part in so many leaves in a day. So whoever says that they leave has all of it so many days later at the latest.
        days: u32 = "days",
        /// Those who together have one part in so many of the shares can stop the trading. 0: nobody can.
        one_in: u32 = "oneIn",
        /// For how long shares have to lie here before they count for that, and again after each time.
        hold_ms: u64 = "holdMs",
        stop_ms: u64 = "stopMs",
        /// Who may give it another program. Nobody: it keeps this one for good.
        changer: Option<Id> = "changer",
        /// Who else can stop it, and as seldom.
        stopper: Option<Id> = "stopper",
        /// How long people have to look at another program, on top of the time that leaving takes.
        notice_ms: u64 = "noticeMs",
    }
}
record! {
    /// Who waits for one asset (`leaving::Queue`).
    Line { day: u64 = "day", left: u64 = "left", most: Vec<u64> = "most", within: u64 = "within", through: Amount = "through", announced: Amount = "announced", }
}
record! { Next { due_ms: u64 = "dueMs", program: Id = "program", } }
record! { Limited { next: Option<Next> = "next", open: u64 = "open", limit: Limit = "limit", lines: Vec<Line> = "lines", stopper_from: u64 = "stopperFrom", stopped_until: u64 = "stoppedUntil", } }
record! {
    /// What stands in its state. `open`, above: how many have something coming that they haven't got yet.
    Book { of: Vec<Id> = "of", has: Vec<u64> = "has", limit: Option<Limited> = "limit", share: Id = "share", shares: u64 = "shares", }
}
record! {
    /// What somebody has coming who leaves: so much of each, once that place is through.
    Ticket { day: u64 = "day", gets: Vec<u64> = "gets", payee: Id = "payee", places: Vec<Amount> = "places", }
}
record! {
    /// Shares that somebody has laid down here to have a say, and from when on they count.
    Say { from: u64 = "from", shares: u64 = "shares", }
}
// `payee`: who gets what the pool lets go. Whoever brings something says it, and signs or is asked for that.
choice! { Wish {
    /// The first one brings both, and says which asset the shares are: one that the pool issues, defined in the same entry.
    Open = "open" { limit: Option<Limit> = "limit", payee: Id = "payee", share: Id = "share", of: Vec<Id> = "assets", puts: Vec<u64> = "brings" },
    /// So much of one for at least so much of the other. `side`: which one they bring.
    Swap = "swap" { side: u32 = "side", least: u64 = "least", payee: Id = "payee", brings: u64 = "brings" },
    /// The part of everything for so many shares, which the entry destroys. Where there is a limit it lies ready under `ticket`, a name that nobody has used, and what
    /// is through is paid at once.
    Leave = "leave" { payee: Id = "payee", shares: u64 = "shares", ticket: Option<Id> = "ticket" },
    /// What is through by now, to whoever left. Anybody can ask for it.
    Collect = "collect" { ticket: Id = "ticket" },
    /// They lay down shares to have a say, on top of those that lie here already.
    Keep = "keep" { who: Id = "owner", shares: u64 = "shares" },
    /// They have all of them back.
    Back = "back" { who: Id = "owner" },
    /// These stop the trading, each of whom signs. Nobody named: whoever the limit names.
    Stop = "stop" { who: Vec<Id> = "owners" },
    /// The one who may change it says to which program. Nothing: it stays as it is after all.
    Propose = "propose" { program: Option<Id> = "program" },
    /// Its time has come. Anybody can carry it out.
    Carry = "carry" {},
    /// It begins, with nothing in it.
    Begin = "begin" {},
} }

const NOT_LET: No = No(3);
const TOO_LITTLE: No = No(4);
const STOPPED: No = No(5);
/// Too few shares, or not for long enough yet.
const NO_SAY: No = No(6);
const NOT_YET: No = No(7);
const NOT_YOURS: No = No(8);

const DAY_MS: u64 = 86_400_000;
const MAX_SAY: usize = 16;

impl Limited {
    fn new(limit: Limit, puts: &[u64], day: u64) -> Option<Self> {
        let seldom = limit.stop_ms > 0 && limit.hold_ms > limit.stop_ms;
        if !seldom && (limit.one_in > 0 || limit.stopper.is_some()) || limit.changer.is_some() && limit.notice_ms == 0 {
            return None;
        }
        let lines = puts.iter().map(|n| begin(limit.days.into(), day, *n).map(Line::of)).collect::<Option<_>>()?;
        Some(Limited { next: None, open: 0, limit, lines, stopped_until: 0, stopper_from: 0 })
    }
    /// The one at `i` goes on as `f` says, once the days since are counted.
    fn turn<T>(&mut self, i: usize, day: u64, f: impl FnOnce(Queue) -> Option<(Queue, T)>) -> Result<T, No> {
        let (line, out) = f(on(self.lines[i].queue(), day)).ok_or(NOT_LET)?;
        self.lines[i] = Line::of(line);
        Ok(out)
    }
}
impl Line {
    fn of(q: Queue) -> Self {
        Line { day: q.day, left: q.left, most: q.most, within: q.within, through: Amount::from_u128(q.through), announced: Amount::from_u128(q.announced) }
    }
    fn queue(&self) -> Queue {
        Queue { announced: self.announced.low(), through: self.through.low(), within: self.within, left: self.left, day: self.day, most: self.most.clone() }
    }
}
/// Pays what is through by now, and says whether anything is still to come.
fn hand_out(q: &Question, book: &Book, ticket: &mut Ticket, yes: &mut Yes) -> Result<bool, No> {
    let limited = book.limit.as_ref().ok_or(MALFORMED)?;
    for (i, line) in limited.lines.iter().enumerate() {
        if ticket.gets[i] > 0 && ticket.places[i].low() <= line.through.low() {
            yes.give(q.mine(&book.of[i])?, ticket.gets[i].into(), Goes::One { id: ticket.payee });
            ticket.gets[i] = 0;
        }
    }
    Ok(ticket.gets.iter().any(|n| *n > 0))
}
fn key(kind: &str, id: &Id) -> Vec<u8> {
    [kind.as_bytes(), id].concat()
}

/// What was brought counts for one part in 332 less, which stays with everybody.
struct Swap { brings: usize }
impl Terms for Swap {
    fn answer(&self, pool: &Pool, puts: &Vec<u64>) -> Option<Vec<u64>> {
        let (i, o) = if self.brings == 0 { (0, 1) } else { (1, 0) };
        let x = puts[i] as u128 * 997;
        let out = pool.has[o] as u128 * x / (pool.has[i] as u128 * 1000 + x);
        let mut gets = vec![0, 0];
        gets[o] = u64::try_from(out).ok()?;
        Some(gets)
    }
}

contract::program!(answer);
fn answer(q: &Question) -> Result<Yes, No> {
    let wish: Wish = decode(q.input()).map_err(|_| MALFORMED)?;
    let (at, book) = q.own::<Book>(b"book")?;
    let (mut yes, day) = (Yes::default(), q.at_ms / DAY_MS);
    let mut b = match (&wish, book) {
        (Wish::Begin {}, None) => return Ok(yes),
        (Wish::Open { payee, of, share, limit, puts }, None) => {
            let mine = q.defined.iter().any(|d| d.id == *share && d.definition.issuer == q.me);
            if !mine || of.len() != 2 || puts.len() != 2 || of[0] == of[1] || puts[1] == 0 || of.contains(share) {
                return Err(MALFORMED);
            }
            let limit = limit.clone().map(|l| Limited::new(l, puts, day).ok_or(MALFORMED)).transpose()?;
            yes.want(of[0], puts[0].into());
            yes.want(of[1], puts[1].into());
            let pool = open(puts.clone()).ok_or(MALFORMED)?;
            yes.give(q.unmade(share)?, pool.shares.into(), Goes::One { id: *payee });
            yes.put(at, &Book { of: of.clone(), has: pool.has, limit, share: *share, shares: pool.shares });
            return Ok(yes);
        }
        (Wish::Begin {} | Wish::Open { .. }, _) | (_, None) => return Err(MALFORMED),
        (_, Some(book)) => book,
    };
    let pool = Pool { has: b.has.clone(), shares: b.shares };
    match wish {
        Wish::Begin {} | Wish::Open { .. } => return Err(MALFORMED),
        Wish::Swap { side, least, payee, brings } => {
            let (i, o) = if side == 0 { (0, 1) } else { (1, 0) };
            let mut puts = vec![0, 0];
            puts[i] = brings;
            let (pool, gets) = trade(&Swap { brings: i }, pool, &puts).ok_or(NOT_LET)?;
            if gets[o] < least || gets[o] == 0 {
                return Err(TOO_LITTLE);
            }
            if let Some(limited) = &mut b.limit {
                if limited.stopped_until > q.at_ms {
                    return Err(STOPPED);
                }
                limited.turn(i, day, |line| Some((bring(line, brings)?, ())))?;
                limited.turn(o, day, |line| Some((take(line, gets[o])?, ())))?;
            }
            yes.want(b.of[i], brings.into());
            yes.give(q.mine(&b.of[o])?, gets[o].into(), Goes::One { id: payee });
            b.has = pool.has;
        }
        Wish::Leave { payee, shares, ticket } => {
            let gone = q.takes.iter().filter(|t| t.to == Goes::Supply { unit: None, resource_id: b.share }).try_fold(Amount::ZERO, |sum, t| sum.plus(t.amount));
            if gone != Some(Amount::of(shares)) || ticket.is_some() != b.limit.is_some() {
                return Err(MALFORMED);
            }
            let (pool, out) = leave(pool, shares).ok_or(NOT_LET)?;
            (b.has, b.shares) = (pool.has, pool.shares);
            if let (Some(ticket), Some(limited)) = (ticket, &mut b.limit) {
                let (row, None) = q.own::<Ticket>(&key("out", &ticket))? else { return Err(MALFORMED) };
                let mut places = Vec::new();
                for (i, n) in out.iter().enumerate() {
                    places.push(Amount::from_u128(limited.turn(i, day, |line| announce(line, *n))?));
                }
                let mut waits = Ticket { day: limited.lines[0].day + u64::from(limited.limit.days), gets: out, payee, places };
                if hand_out(q, &b, &mut waits, &mut yes)? {
                    yes.put(row, &waits);
                    b.limit.as_mut().expect("it has one").open += 1;
                }
            } else {
                for (what, n) in b.of.iter().zip(out) {
                    if n > 0 {
                        yes.give(q.mine(what)?, n.into(), Goes::One { id: payee });
                    }
                }
            }
        }
        Wish::Collect { ticket } => {
            let (row, Some(mut waits)) = q.own::<Ticket>(&key("out", &ticket))? else { return Err(MALFORMED) };
            let limited = b.limit.as_mut().ok_or(MALFORMED)?;
            for i in 0..limited.lines.len() {
                limited.turn(i, day, |line| Some((line, ())))?;
            }
            let left = waits.gets.clone();
            if hand_out(q, &b, &mut waits, &mut yes)? {
                if waits.gets == left {
                    return Err(NOT_YET);
                }
                yes.put(row, &waits);
            } else {
                yes.drop(row);
                b.limit.as_mut().expect("it has one").open -= 1;
            }
        }
        Wish::Keep { who, shares } => {
            let limited = b.limit.as_ref().ok_or(MALFORMED)?;
            let (row, said) = q.own::<Say>(&key("say", &who))?;
            // Whoever adds to them starts their time anew, so it takes their own word
            if !says(q, &who) {
                return Err(NO_SAY);
            }
            let sum = said.map_or(0, |s| s.shares).checked_add(shares).filter(|_| shares > 0).ok_or(MALFORMED)?;
            yes.want(b.share, shares.into());
            yes.put(row, &Say { from: q.at_ms.saturating_add(limited.limit.hold_ms), shares: sum });
            return Ok(yes);
        }
        Wish::Back { who } => {
            let (row, Some(said)) = q.own::<Say>(&key("say", &who))? else { return Err(MALFORMED) };
            if !says(q, &who) {
                return Err(NO_SAY);
            }
            yes.give(q.mine(&b.share)?, said.shares.into(), Goes::One { id: who });
            yes.drop(row);
            return Ok(yes);
        }
        Wish::Stop { who } => {
            let limited = b.limit.as_mut().ok_or(MALFORMED)?;
            let rests = q.at_ms.saturating_add(limited.limit.hold_ms);
            if who.is_empty() {
                let named = limited.limit.stopper.is_some_and(|s| says(q, &s));
                if !named || limited.stopper_from > q.at_ms {
                    return Err(NO_SAY);
                }
                limited.stopper_from = rests;
            } else {
                // Each once: in order, and nobody twice
                if who.len() > MAX_SAY || !who.windows(2).all(|w| w[0] < w[1]) {
                    return Err(MALFORMED);
                }
                let mut kept = Vec::new();
                for who in &who {
                    let (row, Some(said)) = q.own::<Say>(&key("say", who))? else { return Err(NO_SAY) };
                    if !says(q, who) {
                        return Err(NO_SAY);
                    }
                    kept.push(Kept { amount: said.shares, from: said.from });
                    yes.put(row, &Say { from: rests, shares: said.shares });
                }
                if !may_stop(&kept, q.at_ms, b.shares, limited.limit.one_in.into()) {
                    return Err(NO_SAY);
                }
            }
            limited.stopped_until = limited.stopped_until.max(q.at_ms.saturating_add(limited.limit.stop_ms));
        }
        Wish::Propose { program } => {
            let limited = b.limit.as_mut().ok_or(MALFORMED)?;
            if !limited.limit.changer.is_some_and(|c| says(q, &c)) {
                return Err(NOT_YOURS);
            }
            // The day that begins now is not over: one more, so that whoever leaves today is through
            let wait = (u64::from(limited.limit.days) + 1) * DAY_MS;
            limited.next = program.map(|program| Next { due_ms: q.at_ms.saturating_add(wait).saturating_add(limited.limit.notice_ms), program });
        }
        Wish::Carry {} => {
            let limited = b.limit.as_mut().ok_or(MALFORMED)?;
            if limited.stopped_until > q.at_ms {
                return Err(STOPPED);
            }
            let next = limited.next.take().ok_or(MALFORMED)?;
            if q.at_ms < next.due_ms || limited.open > 0 {
                return Err(NOT_YET);
            }
            yes.becomes = Some(next.program);
        }
    }
    yes.put(at, &b);
    Ok(yes)
}
