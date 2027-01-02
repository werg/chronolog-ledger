//! A pool of two assets (`pool` and `leaving` have the proved arithmetic).
//! Nobody changes the program of a pool that others have money in: its owner opens another, and people move over when they like.
use contract::{Agrees, asset_principal, choice, record, yes, Amount, To, Id, Look, Mine, Needs, No, Question, Word, WordExt, State, MALFORMED};
use leaving::{announce, begin as empty_line, bring, may_stop, on, take, Kept, Queue};
use pool::{leave, open, trade, Pool, Terms};

record! {
    Limit {
        days: u32 = "days" as "Days that an exit waits at most",
        one_in: u32 = "oneIn" as "One in so many shares can stop it",
        hold_ms: u64 = "holdMs" as "How long shares have to lie here before they have a say" (span),
        stop_ms: u64 = "stopMs" as "How long a stop lasts" (span),
        stopper: Option<Id> = "stopper" as "Who else may stop it",
    }
}
record! {
    Line { day: u64 = "day", left: u64 = "left", most: Vec<u64> = "most", within: u64 = "within", through: Amount = "through", announced: Amount = "announced", }
}
record! { Limited { open: u64 = "open" as "Exits that wait", limit: Limit = "limit", lines: Vec<Line> = "lines", stopper_from: u64 = "stopperFrom" (time), stopped_until: u64 = "stoppedUntil" (time), } }
record! {
    Book { of: Vec<Id> = "of" as "The two assets" (asset), has: Vec<u64> = "has" as "What it has of each" (sum "of"), limit: Option<Limited> = "limit", share: Id = "share" as "Its shares" (asset), shares: u64 = "shares" as "How many shares there are" (sum "share"), }
}
record! {
    Ticket { day: u64 = "day", gets: Vec<u64> = "gets" as "What is still to come of each asset" (sum "book:of"), payee: Id = "payee", places: Vec<Amount> = "places", }
}
record! {
    Say { from: u64 = "from" as "They count from" (time), shares: u64 = "shares" as "Shares that lie here" (sum "book:share"), }
}

choice! { Wish {
    Open = "open" as "Open the pool" { limit: Option<Limit> = "limit" as "How fast money may leave", payee: Id = "payee" as "Who gets the first shares", share: Id = "share" as "The shares" (asset), of: Vec<Id> = "assets" as "The two assets" (asset), puts: Vec<u64> = "brings" as "What is put in of each" (sum "assets") },
    Swap = "swap" as "Swap one asset for the other" { side: u32 = "side" as "Which of the two is given, counted from zero" (item "book:of"), least: u64 = "least" as "At least so much of the other, in its smallest units", payee: Id = "payee" as "Who gets it", brings: u64 = "brings" as "So much is given, in its smallest units" },
    Leave = "leave" as "Give back shares for what they stand for" { payee: Id = "payee" as "Who gets it", shares: u64 = "shares" as "How many shares" (sum "book:share"), ticket: Option<Id> = "ticket" as "The name of a place in line" },
    Collect = "collect" as "Pay out a place in line whose turn has come" { ticket: Id = "ticket" as "The place in line" (row "out/") },
    Keep = "keep" as "Lay shares here to have a say" { who: Id = "owner" as "Whose they are", shares: u64 = "shares" as "How many shares" (sum "book:share") },
    Back = "back" as "Take all shares back that lie here" { who: Id = "owner" as "Whose they are" (row "say/") },
    Stop = "stop" as "Stop all swaps for a while" { who: Vec<Id> = "owners" as "Whose shares say so" (row "say/") },
} }
record! {
    /// What a pool begins with: who may open it. Money can lie there before it is opened.
    Opening { owner: Id = "owner" as "Who may open the pool", }
}

const NOT_LET: No = No(3);
const TOO_LITTLE: No = No(4);
const STOPPED: No = No(5);
const NO_SAY: No = No(6);
const NOT_YET: No = No(7);

const DAY_MS: u64 = 86_400_000;
const MAX_SAY: usize = 16;

impl Limited {
    fn new(limit: Limit, puts: &[u64], day: u64) -> Option<Self> {
        let seldom = limit.stop_ms > 0 && limit.hold_ms > limit.stop_ms;
        if !seldom && (limit.one_in > 0 || limit.stopper.is_some()) {
            return None;
        }
        let lines = puts.iter().map(|n| empty_line(limit.days.into(), day, *n).map(Line::of)).collect::<Option<_>>()?;
        Some(Limited { open: 0, limit, lines, stopped_until: 0, stopper_from: 0 })
    }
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
fn hand_out(q: &Question, me: &Id, book: &Book, ticket: &mut Ticket, said: &mut Word, owed: bool) -> Result<bool, No> {
    let limited = book.limit.as_ref().ok_or(MALFORMED)?;
    for (i, line) in limited.lines.iter().enumerate() {
        if ticket.gets[i] > 0 && ticket.places[i].low() <= line.through.low() {
            let (row, n, to) = (q.mine(me, &book.of[i])?, ticket.gets[i].into(), To::Account { owner: ticket.payee });
            if owed {
                said.pays_out(row, n, to);
            } else {
                said.spends(row, n, to);
            }
            ticket.gets[i] = 0;
        }
    }
    Ok(ticket.gets.iter().any(|n| *n > 0))
}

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

contract::rows! { ROWS;
    OWNER = "owner": Id as "Who may open it",
    BOOK = "book": Book as "The pool",
    say_key(id) = "say/": Say as "Shares that have a say",
    out_key(id) = "out/": Ticket as "A place in line",
}
contract::program! { needs, begin, run, first: Opening, input: Wish, rows: ROWS }
fn needs(first: Option<&[u8]>, input: Option<&[u8]>) -> Needs {
    Needs::of(850, first, input)
}
fn begin(Opening { owner }: Opening, _: &Question, _: &Mine, state: &mut State) -> Result<Word, No> {
    state.set(OWNER, &owner)?;
    Ok(yes())
}
fn run(wish: Wish, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let book = state.get::<Book>(BOOK)?;
    let (mut said, day) = (yes(), q.at_ms / DAY_MS);
    let mut b = match (&wish, book) {
        (Wish::Open { payee, of, share, limit, puts }, None) => {
            let owner = state.get::<Id>(OWNER)?.ok_or(MALFORMED)?;
            if !q.speaks(&owner, mine, &mut said) {
                return Err(NO_SAY);
            }
            // Its shares are the one asset that is defined in its name, and it says that it decides, or the book takes no such definition
            let mut named = q.defined.iter().filter(|d| d.definition.issuer == mine.me).map(|d| d.id);
            if named.next() != Some(*share) || named.next().is_some() || of.len() != 2 || puts.len() != 2 || of[0] == of[1] || puts[1] == 0 || of.contains(share) {
                return Err(MALFORMED);
            }
            let limit = limit.clone().map(|l| Limited::new(l, puts, day).ok_or(MALFORMED)).transpose()?;
            said.want(mine.me, of[0], puts[0].into());
            said.want(mine.me, of[1], puts[1].into());
            let pool = open(puts.clone()).ok_or(MALFORMED)?;
            said.spends(q.unmade(share)?, pool.shares.into(), To::Account { owner: *payee });
            state.set(BOOK, &Book { of: of.clone(), has: pool.has, limit, share: *share, shares: pool.shares })?;
            said.agrees = Agrees::Deal {};
            return Ok(said);
        }
        (Wish::Open { .. }, _) | (_, None) => return Err(MALFORMED),
        (_, Some(book)) => book,
    };
    let pool = Pool { has: b.has.clone(), shares: b.shares };
    match wish {
        Wish::Open { .. } => return Err(MALFORMED),
        Wish::Swap { side, least, payee, brings } => {
            if side > 1 { return Err(MALFORMED); }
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
            said.want(mine.me, b.of[i], brings.into());
            said.spends(q.mine(&mine.me, &b.of[o])?, gets[o].into(), To::Account { owner: payee });
            b.has = pool.has;
        }
        Wish::Leave { payee, shares, ticket } => {
            if ticket.is_some() != b.limit.is_some() {
                return Err(MALFORMED);
            }
            // The shares are burnt in this entry, by whoever's word: what goes back to a supply is wanted for that supply like money for anybody
            said.want(asset_principal(&b.share), b.share, shares.into());
            let (pool, out) = leave(pool, shares).ok_or(NOT_LET)?;
            (b.has, b.shares) = (pool.has, pool.shares);
            if let (Some(ticket), Some(limited)) = (ticket, &mut b.limit) {
                let k = out_key(&ticket);
                if state.has(&k) { return Err(MALFORMED); }
                let mut places = Vec::new();
                for (i, n) in out.iter().enumerate() {
                    places.push(Amount::from_u128(limited.turn(i, day, |line| announce(line, *n))?));
                }
                let mut waits = Ticket { day: limited.lines[0].day + u64::from(limited.limit.days), gets: out, payee, places };
                if hand_out(q, &mine.me, &b, &mut waits, &mut said, false)? {
                    state.set(&k, &waits)?;
                    b.limit.as_mut().expect("it has one").open += 1;
                }
            } else {
                for (what, n) in b.of.iter().zip(out) {
                    if n > 0 {
                        said.spends(q.mine(&mine.me, what)?, n.into(), To::Account { owner: payee });
                    }
                }
            }
        }
        Wish::Collect { ticket } => {
            let k = out_key(&ticket);
            let Some(mut waits) = state.get::<Ticket>(&k)? else { return Err(MALFORMED) };
            let limited = b.limit.as_mut().ok_or(MALFORMED)?;
            for i in 0..limited.lines.len() {
                limited.turn(i, day, |line| Some((line, ())))?;
            }
            let left = waits.gets.clone();
            if hand_out(q, &mine.me, &b, &mut waits, &mut said, true)? {
                if waits.gets == left { return Err(NOT_YET); }
                state.set(&k, &waits)?;
            } else {
                state.drop(&k);
                b.limit.as_mut().expect("it has one").open -= 1;
            }
        }
        Wish::Keep { who, shares } => {
            let limited = b.limit.as_ref().ok_or(MALFORMED)?;
            let k = say_key(&who);
            let existing = state.get::<Say>(&k)?;
            if !q.speaks(&who, mine, &mut said) { return Err(NO_SAY); }
            let sum = existing.map_or(0, |s| s.shares).checked_add(shares).filter(|_| shares > 0).ok_or(MALFORMED)?;
            said.want(mine.me, b.share, shares.into());
            state.set(&k, &Say { from: q.at_ms.saturating_add(limited.limit.hold_ms), shares: sum })?;
            return Ok(said);
        }
        Wish::Back { who } => {
            let k = say_key(&who);
            let Some(existing) = state.get::<Say>(&k)? else { return Err(MALFORMED) };
            if !q.speaks(&who, mine, &mut said) { return Err(NO_SAY); }
            said.pays_out(q.mine(&mine.me, &b.share)?, existing.shares.into(), To::Account { owner: who });
            state.drop(&k);
            return Ok(said);
        }
        Wish::Stop { who } => {
            let limited = b.limit.as_mut().ok_or(MALFORMED)?;
            let rests = q.at_ms.saturating_add(limited.limit.hold_ms);
            if who.is_empty() {
                let named = limited.limit.stopper.is_some_and(|s| q.speaks(&s, mine, &mut said));
                if !named || limited.stopper_from > q.at_ms { return Err(NO_SAY); }
                limited.stopper_from = rests;
            } else {
                if who.len() > MAX_SAY || !who.windows(2).all(|w| w[0] < w[1]) { return Err(MALFORMED); }
                let mut kept = Vec::new();
                for who in &who {
                    let k = say_key(who);
                    let Some(existing) = state.get::<Say>(&k)? else { return Err(NO_SAY) };
                    if !q.speaks(who, mine, &mut said) { return Err(NO_SAY); }
                    kept.push(Kept { amount: existing.shares, from: existing.from });
                    state.set(&k, &Say { from: rests, shares: existing.shares })?;
                }
                if !may_stop(&kept, q.at_ms, b.shares, limited.limit.one_in.into()) { return Err(NO_SAY); }
            }
            limited.stopped_until = limited.stopped_until.max(q.at_ms.saturating_add(limited.limit.stop_ms));
        }
    }
    state.set(BOOK, &b)?;
    Ok(said)
}
