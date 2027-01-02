//! What a job of the market for computation comes to (Spec 23): whether a claim is checked and by whom, which step may follow which, and who gets what at the end.
//! Whole numbers alone, without state, texts or anything from outside. `contracts/compute` reads the rows, asks who speaks, calls this and pays. What is proved about
//! this very source stands in `proof/`.
#![no_std]

/// What shares are parts of: 10,000 of them are all.
pub const BPS_DENOM: u128 = 10_000;
/// A price is for so many units of fuel.
pub const PRICED_UNITS: u128 = 1_000_000_000;
/// How somebody is known who never did anything.
pub const INITIAL_REPUTATION_BPS: u64 = 5_000;
/// What each lost bond takes from that.
pub const SLASH_REPUTATION_PENALTY_BPS: u128 = 2_500;
/// How much more of the escrow somebody has to lock for each bond they lost.
pub const SLASH_BOND_RATCHET_BPS: u64 = 5_000;
/// The most that any one sum of a job may be, 2^120: then all of them together have room.
pub const MOST: u128 = 1_329_227_995_784_915_872_903_807_060_280_344_576;

/// So many of 10,000 parts, rounded down, and never more than all of it. In two steps, so that there is room for any amount.
fn mul_div_floor_bps(amount: u128, bps: u64) -> u128 {
    let clamped = if bps > 10_000 { 10_000u128 } else { bps as u128 };
    let q = amount / BPS_DENOM;
    let r = amount % BPS_DENOM;
    q * clamped + (r * clamped) / BPS_DENOM
}

/// What so many units cost, rounded up, and what is left of the escrow. None: more units than were agreed, or more than there is.
pub fn bill(units: u64, max_units: u64, price: u128, escrow: u128) -> Option<(u128, u128)> {
    if units > max_units {
        return None;
    }
    let Some(raw) = (units as u128).checked_mul(price) else { return None };
    let cost = if raw == 0 {
        0
    } else {
        (raw - 1) / PRICED_UNITS + 1
    };
    if cost > escrow {
        return None;
    }
    Some((cost, escrow - cost))
}

/// Late work costs a share of the pay, which goes back to the buyer.
pub fn apply_latency_sla(pay: u128, refund: u128, elapsed_ms: u64, late_ms: u64, late_bps: u64) -> (u128, u128) {
    if elapsed_ms <= late_ms || late_bps == 0 || pay == 0 {
        return (pay, refund);
    }
    let raw_penalty = mul_div_floor_bps(pay, late_bps);
    let max_add = u128::MAX - refund;
    let penalty = if raw_penalty < max_add { raw_penalty } else { max_add };
    (pay - penalty, refund + penalty)
}

/// That share of the escrow, rounded up, which may be more than all of it. None: more than there can be.
pub fn bond_required(escrow: u128, bond_multiplier_bps: u64) -> Option<u128> {
    if escrow == 0 || bond_multiplier_bps == 0 {
        return Some(0);
    }
    let bps = bond_multiplier_bps as u128;
    let q = escrow / BPS_DENOM;
    let r = escrow % BPS_DENOM;
    let Some(hi) = q.checked_mul(bps) else { return None };
    // Room for it always: less than 10,000 times a u64
    let lo_prod = r * bps;
    let lo = if lo_prod == 0 {
        0
    } else {
        (lo_prod - 1) / BPS_DENOM + 1
    };
    hi.checked_add(lo)
}

/// A bond is lost: to the buyer with the escrow, to whoever found it, and what there is no room for.
pub fn slash_split(bond_locked: u128, escrow: u128, finder_bps: u64) -> (u128, u128, u128) {
    let finder = mul_div_floor_bps(bond_locked, finder_bps);
    let buyer_comp = bond_locked - finder;
    let room = u128::MAX - escrow;
    if buyer_comp <= room {
        (escrow + buyer_comp, finder, 0)
    } else {
        (u128::MAX, finder, buyer_comp - room)
    }
}

/// Nobody did the work in time: the escrow goes back to the buyer with a share of the bond, and the rest of the bond is free.
pub fn miss_split(bond_locked: u128, escrow: u128, miss_bps: u64) -> (u128, u128) {
    let raw = mul_div_floor_bps(bond_locked, miss_bps);
    let room = u128::MAX - escrow;
    let lost = if raw < room { raw } else { room };
    (escrow + lost, bond_locked - lost)
}

/// Locks `need` more of a bond. None: so much isn't free.
pub fn lock_bond(bond: u128, locked_bond: u128, need: u128) -> Option<u128> {
    if locked_bond > bond {
        return None;
    }
    if need > bond - locked_bond {
        return None;
    }
    Some(locked_bond + need)
}

/// What is left of a bond when `amount` is taken out. None: so much isn't free.
pub fn can_withdraw(bond: u128, locked_bond: u128, amount: u128) -> Option<u128> {
    if locked_bond > bond {
        return None;
    }
    if amount > bond - locked_bond {
        return None;
    }
    Some(bond - amount)
}

/// What an executor is known for, in 10,000 parts: of all jobs that they did or missed, those done in time, and less for each bond they lost.
pub fn reputation_bps(completed: u64, late: u64, missed: u64, slashes: u64) -> u64 {
    let trials = (completed as u128) + (missed as u128);
    let base = if trials == 0 {
        INITIAL_REPUTATION_BPS as u128
    } else {
        let good = if completed > late { (completed - late) as u128 } else { 0 };
        (good * BPS_DENOM) / trials
    };
    let penalty = (slashes as u128) * SLASH_REPUTATION_PENALTY_BPS;
    if base > penalty { (base - penalty) as u64 } else { 0 }
}

/// What share of the escrow somebody has to lock who lost so many bonds.
pub fn effective_bond_bps(base_bond_bps: u64, slashes: u64) -> u64 {
    let sum = (base_bond_bps as u128) + (slashes as u128) * (SLASH_BOND_RATCHET_BPS as u128);
    if sum > u64::MAX as u128 { u64::MAX } else { sum as u64 }
}

/// Whether a claim is checked, and from which place of the list on peers are looked for. `first` and `second` are 8 bytes each of a hash of which the buyer fixed one
/// part and the executor another.
pub fn draw(first: u64, second: u64, chance_bps: u64, listed: u64) -> Option<u64> {
    if listed == 0 || first % 10_000 >= chance_bps {
        return None;
    }
    Some(second % listed)
}

/// The 40 bytes that are claimed of a run: a hash in two halves, and the units of fuel.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub struct Said {
    pub high: u128,
    pub low: u128,
    pub units: u64,
}
/// 40 bytes `ff`: the run is as claimed, and its output can't be had or opened.
pub const UNDELIVERED: Said = Said { high: 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff, low: 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff, units: 0xffff_ffff_ffff_ffff };
/// 40 bytes `ee`: the opening that a peer got doesn't open.
pub const GARBLED: Said = Said { high: 0xeeee_eeee_eeee_eeee_eeee_eeee_eeee_eeee, low: 0xeeee_eeee_eeee_eeee_eeee_eeee_eeee_eeee, units: 0xeeee_eeee_eeee_eeee };

pub fn same(a: &Said, b: &Said) -> bool {
    a.high == b.high && a.low == b.low && a.units == b.units
}
pub fn garbled(said: &Said) -> bool {
    let it = GARBLED;
    same(said, &it)
}
/// Nobody may claim these: whoever delivers nothing would agree with the judges and be paid.
pub fn claimable(said: &Said) -> bool {
    let ff = UNDELIVERED;
    let ee = GARBLED;
    !same(said, &ff) && !same(said, &ee)
}
/// What a peer's answer comes to: the run is as claimed, and without its output that is another result.
pub fn meant(claim: &Said, said: &Said, delivered: bool) -> Said {
    if delivered {
        *said
    } else if same(claim, said) {
        UNDELIVERED
    } else {
        *said
    }
}

/// One of the three places for peers.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum Answer {
    /// The buyer didn't ask for so many.
    Unbought,
    /// Paid for, and the buyer never tossed.
    Untossed,
    /// Paid for, and nobody was drawn for it.
    Nobody,
    /// Drawn, and hasn't said anything.
    Silent,
    /// Drawn, and has fixed what it says without showing it.
    Reported,
    Told { said: Said, delivered: bool },
}
pub struct Answers {
    pub a: Answer,
    pub b: Answer,
    pub c: Answer,
}

/// Where a job stands. Those from `Late` on are never written: time alone brings them.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum Phase {
    Open,
    /// A hash of the claim is there, and the coin isn't.
    Claimed,
    /// Peers were drawn and run it.
    Drawn,
    /// The executor can show its claim.
    Ready,
    /// It has, and nobody who was drawn has anything to say.
    Shown,
    /// It has, and now the peers show what they reported.
    Seen,
    /// The buyer can't get the output or can't open it, and the executor has to show it again.
    Asked,
    /// All have said what they have to say. It ends, or the judges decide.
    Heard,
    /// Nobody claimed it in time.
    Late,
    /// Those who were drawn got no opening in time.
    Closed,
    /// The claim wasn't shown in time.
    Unshown,
    /// The claim was shown and nobody has objected in time.
    Stood,
    Ended,
}
pub struct Times {
    pub toss_ms: u64,
    pub open_ms: u64,
    pub show_ms: u64,
    pub window_ms: u64,
    pub verdict_ms: u64,
}
pub struct Job {
    pub phase: Phase,
    /// When that began.
    pub since_ms: u64,
    pub deadline_ms: u64,
    /// How long the executor had, and so each peer has.
    pub span_ms: u64,
    /// Peers can read the input: it is public, or the executor opened it to them in time.
    pub opened: bool,
    /// The judges decide in any case.
    pub wait: bool,
    pub claim: Said,
    pub max_units: u64,
    pub price: u128,
    pub escrow: u128,
    pub elapsed_ms: u64,
    pub late_ms: u64,
    pub late_bps: u64,
    /// The executor's bond for this job.
    pub locked: u128,
    /// The pay for one check.
    pub pay: u128,
    /// What the judges get from whoever was wrong. With `pay` it is a peer's stake.
    pub fee: u128,
    /// The bond of whoever challenged the claim. 0: nobody has.
    pub challenge: u128,
}
pub struct Rates {
    pub finder_bps: u64,
    pub miss_bps: u64,
}

/// So long after that, or the last moment there is.
pub fn later(since: u64, ms: u64) -> u64 {
    let room = u64::MAX - since;
    if ms > room { u64::MAX } else { since + ms }
}
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub struct Stage {
    pub phase: Phase,
    pub since: u64,
}
/// Where time alone has brought it, one step on. `heard`: judges or an end come next once the peers' time to show is over.
fn lapse(s: Stage, j: &Job, t: &Times, heard: bool, now: u64) -> Stage {
    match s.phase {
        Phase::Open => {
            if now >= j.deadline_ms { Stage { phase: Phase::Late, since: j.deadline_ms } } else { s }
        }
        Phase::Claimed => {
            let over = later(s.since, t.toss_ms);
            if now >= over { Stage { phase: Phase::Ready, since: over } } else { s }
        }
        Phase::Drawn => {
            let opening = later(s.since, t.open_ms);
            if j.opened {
                let over = later(opening, j.span_ms);
                if now >= over { Stage { phase: Phase::Ready, since: over } } else { s }
            } else {
                if now >= opening { Stage { phase: Phase::Closed, since: opening } } else { s }
            }
        }
        Phase::Ready => {
            let over = later(s.since, t.show_ms);
            if now >= over { Stage { phase: Phase::Unshown, since: over } } else { s }
        }
        Phase::Asked => {
            let over = later(s.since, t.show_ms);
            if now >= over { Stage { phase: Phase::Unshown, since: over } } else { s }
        }
        Phase::Shown => {
            let over = later(s.since, t.window_ms);
            if now >= over { Stage { phase: Phase::Stood, since: over } } else { s }
        }
        Phase::Seen => {
            let over = later(s.since, t.show_ms);
            if now >= over {
                if heard { Stage { phase: Phase::Heard, since: over } } else { Stage { phase: Phase::Shown, since: over } }
            } else {
                s
            }
        }
        _ => s,
    }
}
fn told(a: &Answer) -> bool {
    match a {
        Answer::Told { .. } => true,
        _ => false,
    }
}
/// Where a job stands at `now`, whatever its row says. Time takes it two steps on at most.
pub fn stage(j: &Job, t: &Times, x: &Answers, now: u64) -> Stage {
    let heard = j.wait || told(&x.a) || told(&x.b) || told(&x.c);
    let first = lapse(Stage { phase: j.phase, since: j.since_ms }, j, t, heard, now);
    lapse(first, j, t, heard, now)
}

/// What somebody does with a job.
pub enum Op {
    Refuse { in_time: bool },
    /// `coin`: peers were paid for, so the buyer's coin comes next.
    Claim { coin: bool },
    Toss { drawn: bool },
    /// `last`: all who were drawn have reported now.
    Report { last: bool },
    /// The executor shows its claim. `reported`: some of those who were drawn have reported. `wait`: the judges decide in any case.
    Show { reported: bool, wait: bool },
    /// A peer shows what it reported. `last`: all who reported have shown now.
    Tell { last: bool },
    Missing,
    Challenge,
}
pub const WRONG_STATE: u32 = 7;
pub const TOO_EARLY: u32 = 8;
pub const TOO_LATE: u32 = 9;
/// Where it leads, or why not. `row`: what the job's row says. `now`: where time has brought it (`stage`).
pub fn next(row: &Phase, now: &Phase, op: &Op) -> Result<Phase, u32> {
    match op {
        Op::Refuse { in_time } => match now {
            Phase::Open => if *in_time { Ok(Phase::Ended) } else { Err(TOO_LATE) },
            Phase::Late => Err(TOO_LATE),
            _ => Err(WRONG_STATE),
        },
        Op::Claim { coin } => match now {
            Phase::Open => if *coin { Ok(Phase::Claimed) } else { Ok(Phase::Ready) },
            Phase::Late => Err(TOO_LATE),
            _ => Err(WRONG_STATE),
        },
        Op::Toss { drawn } => match now {
            Phase::Claimed => if *drawn { Ok(Phase::Drawn) } else { Ok(Phase::Ready) },
            _ => match row {
                Phase::Claimed => Err(TOO_LATE),
                _ => Err(WRONG_STATE),
            },
        },
        Op::Report { last } => match now {
            Phase::Drawn => if *last { Ok(Phase::Ready) } else { Ok(Phase::Drawn) },
            _ => match row {
                Phase::Drawn => Err(TOO_LATE),
                _ => Err(WRONG_STATE),
            },
        },
        Op::Show { reported, wait } => match now {
            Phase::Ready => {
                if *reported {
                    Ok(Phase::Seen)
                } else if *wait {
                    Ok(Phase::Heard)
                } else {
                    Ok(Phase::Shown)
                }
            }
            Phase::Asked => Ok(Phase::Shown),
            Phase::Claimed => Err(TOO_EARLY),
            Phase::Drawn => Err(TOO_EARLY),
            Phase::Closed => Err(TOO_LATE),
            Phase::Unshown => Err(TOO_LATE),
            _ => Err(WRONG_STATE),
        },
        Op::Tell { last } => match now {
            Phase::Seen => if *last { Ok(Phase::Heard) } else { Ok(Phase::Seen) },
            Phase::Drawn => Err(TOO_EARLY),
            Phase::Ready => Err(TOO_EARLY),
            _ => match row {
                Phase::Seen => Err(TOO_LATE),
                _ => Err(WRONG_STATE),
            },
        },
        Op::Missing => match now {
            Phase::Shown => Ok(Phase::Asked),
            Phase::Stood => Err(TOO_LATE),
            _ => Err(WRONG_STATE),
        },
        Op::Challenge => match now {
            Phase::Shown => Ok(Phase::Heard),
            Phase::Stood => Err(TOO_LATE),
            _ => Err(WRONG_STATE),
        },
    }
}

fn differs(claim: &Said, a: &Answer) -> bool {
    match a {
        Answer::Told { said, delivered } => if *delivered { !same(claim, said) } else { true },
        _ => false,
    }
}
fn contested(j: &Job, x: &Answers) -> bool {
    j.wait || j.challenge > 0 || differs(&j.claim, &x.a) || differs(&j.claim, &x.b) || differs(&j.claim, &x.c)
}
/// Whether it is for the judges now: then it ends by what they recorded, or by their silence.
pub fn judged(j: &Job, t: &Times, x: &Answers, now: u64) -> bool {
    let s = stage(j, t, x, now);
    match s.phase {
        Phase::Heard => contested(j, x),
        _ => false,
    }
}

/// How a job ends.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum Fate {
    /// Nobody claimed it in time.
    Late,
    /// Those who were drawn got no opening.
    Closed,
    /// The claim wasn't shown.
    Unshown,
    /// Nobody said anything against it.
    Stands,
    /// The judges found what was claimed.
    Upheld,
    /// They found something else.
    Refuted,
    /// They said nothing in all their time.
    Silent,
}
/// None: not yet.
pub fn fate(j: &Job, t: &Times, x: &Answers, note: &Option<Said>, now: u64) -> Option<Fate> {
    let s = stage(j, t, x, now);
    match s.phase {
        Phase::Late => Some(Fate::Late),
        Phase::Closed => Some(Fate::Closed),
        Phase::Unshown => Some(Fate::Unshown),
        Phase::Stood => Some(Fate::Stands),
        Phase::Heard => {
            if contested(j, x) {
                match note {
                    Some(n) => if same(&j.claim, n) { Some(Fate::Upheld) } else { Some(Fate::Refuted) },
                    None => {
                        let over = later(s.since, t.verdict_ms);
                        if now >= over { Some(Fate::Silent) } else { None }
                    }
                }
            } else {
                Some(Fate::Stands)
            }
        }
        _ => None,
    }
}

/// What one of the three places comes to.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum Seat {
    Unbought,
    /// Its pay goes back to the buyer.
    Spare,
    /// Its pay goes to the executor: the buyer never tossed.
    Kept,
    /// Pay and stake.
    Paid,
    /// The same, and a part of what was found.
    Right,
    /// Drawn and not there: a small part of the stake is lost.
    Missed,
    /// Showed something else than the judges found.
    Wrong,
    /// Couldn't open it: the stake back, and nothing else.
    Garbled,
}
pub fn seat(f: &Fate, claim: &Said, note: &Option<Said>, a: &Answer) -> Seat {
    match a {
        Answer::Unbought => Seat::Unbought,
        Answer::Untossed => match f {
            Fate::Stands => Seat::Kept,
            Fate::Upheld => Seat::Kept,
            _ => Seat::Spare,
        },
        Answer::Nobody => Seat::Spare,
        Answer::Silent => match f {
            Fate::Closed => Seat::Paid,
            _ => Seat::Missed,
        },
        Answer::Reported => match f {
            Fate::Closed => Seat::Paid,
            Fate::Unshown => Seat::Paid,
            _ => Seat::Missed,
        },
        Answer::Told { said, delivered } => {
            if garbled(said) {
                Seat::Garbled
            } else {
                match note {
                    None => Seat::Paid,
                    Some(n) => {
                        let m = meant(claim, said, *delivered);
                        if same(&m, n) { Seat::Right } else { Seat::Wrong }
                    }
                }
            }
        }
    }
}

/// Where the pay and the stake of one place go.
pub struct Split {
    /// Paid out to the peer.
    pub peer: u128,
    /// Free again of its stake.
    pub back: u128,
    pub judges: u128,
    pub executor: u128,
    pub buyer: u128,
}
pub fn divided(s: &Seat, f: &Fate, pay: u128, fee: u128, miss_bps: u64) -> Split {
    let stake = pay + fee;
    match s {
        Seat::Unbought => Split { peer: 0, back: 0, judges: 0, executor: 0, buyer: 0 },
        Seat::Spare => Split { peer: 0, back: 0, judges: 0, executor: 0, buyer: pay },
        Seat::Kept => Split { peer: 0, back: 0, judges: 0, executor: pay, buyer: 0 },
        Seat::Paid => Split { peer: pay, back: stake, judges: 0, executor: 0, buyer: 0 },
        Seat::Right => Split { peer: pay, back: stake, judges: 0, executor: 0, buyer: 0 },
        Seat::Missed => {
            let lost = mul_div_floor_bps(stake, miss_bps);
            let back = stake - lost;
            let buyer = pay + lost;
            Split { peer: 0, back, judges: 0, executor: 0, buyer }
        }
        // Without its fee the stake is as much as the pay for the check
        Seat::Wrong => match f {
            Fate::Upheld => Split { peer: 0, back: 0, judges: fee, executor: pay, buyer: pay },
            _ => {
                let buyer = pay + pay;
                Split { peer: 0, back: 0, judges: fee, executor: 0, buyer }
            }
        },
        // The judges did its work, if they did
        Seat::Garbled => match f {
            Fate::Silent => Split { peer: 0, back: stake, judges: 0, executor: 0, buyer: pay },
            _ => Split { peer: 0, back: stake, judges: pay, executor: 0, buyer: 0 },
        },
    }
}

/// Where the escrow, the executor's bond and a challenger's bond go.
pub struct Rest {
    pub buyer: u128,
    pub executor: u128,
    pub judges: u128,
    pub challenger: u128,
    /// Of the executor's bond, free again. The rest of it is lost.
    pub freed: u128,
    /// For each peer who was right.
    pub each: u128,
}
/// The bill, less for lateness, and what is left of the escrow.
pub fn paid(j: &Job) -> (u128, u128) {
    match bill(j.claim.units, j.max_units, j.price, j.escrow) {
        Some((pay, rest)) => apply_latency_sla(pay, rest, j.elapsed_ms, j.late_ms, j.late_bps),
        None => (0, j.escrow),
    }
}
fn least(a: u128, b: u128) -> u128 {
    if a < b { a } else { b }
}
/// The judges found something else than was claimed. `right`: so many peers had found the same as they.
fn refuted(j: &Job, finder_bps: u64, right: u128) -> Rest {
    let judges = least(j.fee, j.locked);
    let left = j.locked - judges;
    if j.challenge > 0 {
        let (buyer, finder, _) = slash_split(left, j.escrow, finder_bps);
        let challenger = finder + j.challenge;
        Rest { buyer, executor: 0, judges, challenger, freed: 0, each: 0 }
    } else if right == 0 {
        let buyer = j.escrow + left;
        Rest { buyer, executor: 0, judges, challenger: 0, freed: 0, each: 0 }
    } else {
        let (most, finder, _) = slash_split(left, j.escrow, finder_bps);
        let each = finder / right;
        let given = each * right;
        let over = finder - given;
        let buyer = most + over;
        Rest { buyer, executor: 0, judges, challenger: 0, freed: 0, each }
    }
}
fn rest(j: &Job, r: &Rates, f: &Fate, right: u128) -> Rest {
    match f {
        Fate::Late => {
            let (buyer, freed) = miss_split(j.locked, j.escrow, r.miss_bps);
            Rest { buyer, executor: 0, judges: 0, challenger: j.challenge, freed, each: 0 }
        }
        Fate::Closed => {
            let buyer = j.escrow + j.locked;
            Rest { buyer, executor: 0, judges: 0, challenger: j.challenge, freed: 0, each: 0 }
        }
        Fate::Unshown => {
            let buyer = j.escrow + j.locked;
            Rest { buyer, executor: 0, judges: 0, challenger: j.challenge, freed: 0, each: 0 }
        }
        Fate::Stands => {
            let (executor, buyer) = paid(j);
            Rest { buyer, executor, judges: 0, challenger: j.challenge, freed: j.locked, each: 0 }
        }
        Fate::Upheld => {
            let (pay, buyer) = paid(j);
            let judges = least(j.fee, j.challenge);
            let won = j.challenge - judges;
            let executor = pay + won;
            Rest { buyer, executor, judges, challenger: 0, freed: j.locked, each: 0 }
        }
        Fate::Refuted => refuted(j, r.finder_bps, right),
        // Nobody earns from the escrow by silence, and a buyer who counts on it pays a bond as large as that
        Fate::Silent => Rest { buyer: j.escrow, executor: j.challenge, judges: 0, challenger: 0, freed: j.locked, each: 0 },
    }
}

/// What one of the three has of it: paid out, and free again of its stake. The rest of the stake is lost.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub struct Gets {
    pub pay: u128,
    pub back: u128,
}
/// All that a job ends with. Nothing of it stays where it lay.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub struct End {
    pub fate: Fate,
    pub buyer: u128,
    pub executor: u128,
    pub judges: u128,
    pub challenger: u128,
    /// Of the executor's bond, free again. The rest of it is lost.
    pub freed: u128,
    pub a: Gets,
    pub b: Gets,
    pub c: Gets,
}
fn found(s: &Seat) -> u128 {
    match s {
        Seat::Right => 1,
        _ => 0,
    }
}
fn gets(s: &Seat, p: &Split, each: u128) -> Gets {
    match s {
        Seat::Right => {
            let pay = p.peer + each;
            Gets { pay, back: p.back }
        }
        _ => Gets { pay: p.peer, back: p.back },
    }
}
fn four(a: u128, b: u128, c: u128, d: u128) -> u128 {
    a + b + c + d
}
fn close(j: &Job, r: &Rates, x: &Answers, note: &Option<Said>, f: Fate) -> End {
    let sa = seat(&f, &j.claim, note, &x.a);
    let sb = seat(&f, &j.claim, note, &x.b);
    let sc = seat(&f, &j.claim, note, &x.c);
    let na = found(&sa);
    let nb = found(&sb);
    let nc = found(&sc);
    let right = four(na, nb, nc, 0);
    let k = rest(j, r, &f, right);
    let pa = divided(&sa, &f, j.pay, j.fee, r.miss_bps);
    let pb = divided(&sb, &f, j.pay, j.fee, r.miss_bps);
    let pc = divided(&sc, &f, j.pay, j.fee, r.miss_bps);
    let buyer = four(k.buyer, pa.buyer, pb.buyer, pc.buyer);
    let executor = four(k.executor, pa.executor, pb.executor, pc.executor);
    let judges = four(k.judges, pa.judges, pb.judges, pc.judges);
    let a = gets(&sa, &pa, k.each);
    let b = gets(&sb, &pb, k.each);
    let c = gets(&sc, &pc, k.each);
    End { fate: f, buyer, executor, judges, challenger: k.challenger, freed: k.freed, a, b, c }
}
/// **The one end of a job.** None: too early. `note`: what the judges recorded, where it is for them (`judged`).
pub fn end(j: &Job, t: &Times, r: &Rates, x: &Answers, note: &Option<Said>, now: u64) -> Option<End> {
    match fate(j, t, x, note, now) {
        None => None,
        Some(f) => Some(close(j, r, x, note, f)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_bill_is_rounded_up_and_leaves_the_rest() {
        let unit = PRICED_UNITS as u64;
        assert_eq!(bill(0, unit, 500, 1_000), Some((0, 1_000)));
        assert_eq!(bill(2 * unit, 4 * unit, 300, 1_200), Some((600, 600)));
        assert_eq!(bill(1, unit, 1, 10), Some((1, 9)));
        assert_eq!(bill(unit + 1, 2 * unit, 100, 200), Some((101, 99)));
        assert_eq!(bill(unit, unit, 750, 750), Some((750, 0)));
        assert_eq!(bill(unit + 1, unit, 10, 100_000), None);
        assert_eq!(bill(unit, unit, 500, 499), None);
        assert_eq!(bill(u64::MAX, u64::MAX, u128::MAX, u128::MAX), None);
    }

    #[test]
    fn late_work_costs_its_share() {
        assert_eq!(apply_latency_sla(800, 200, 500, 500, 2_500), (800, 200));
        assert_eq!(apply_latency_sla(800, 200, 501, 500, 2_500), (600, 400));
        assert_eq!(apply_latency_sla(777, 223, 999, 100, 25_000), (0, 1_000));
        let big = u128::MAX - 100;
        assert_eq!(apply_latency_sla(big, 100, 10, 5, 5_000), (big - big / 2, 100 + big / 2));
    }

    #[test]
    fn bonds() {
        assert_eq!(bond_required(0, 20_000), Some(0));
        assert_eq!(bond_required(1_000, 0), Some(0));
        assert_eq!(bond_required(1_000, 15_000), Some(1_500));
        assert_eq!(bond_required(1, 1), Some(1));
        assert_eq!(bond_required(333, 5_000), Some(167));
        assert_eq!(bond_required(u128::MAX, 20_000), None);
        assert_eq!(bond_required(u128::MAX, 10_000), Some(u128::MAX));
        assert_eq!(slash_split(2_000, 1_000, 5_000), (2_000, 1_000, 0));
        assert_eq!(slash_split(101, 500, 3_333), (568, 33, 0));
        assert_eq!(slash_split(1_000, 500, 99_999), (500, 1_000, 0));
        assert_eq!(miss_split(800, 100, 1_000), (180, 720));
        assert_eq!(miss_split(800, 100, 0), (100, 800));
        assert_eq!(miss_split(800, u128::MAX, 1_000), (u128::MAX, 800));
        assert_eq!(lock_bond(1_000, 200, 800), Some(1_000));
        assert_eq!(lock_bond(1_000, 200, 801), None);
        assert_eq!(can_withdraw(1_000, 400, 600), Some(400));
        assert_eq!(can_withdraw(1_000, 400, 601), None);
        assert_eq!(can_withdraw(400, 500, 1), None);
    }

    #[test]
    fn what_somebody_is_known_for() {
        assert_eq!(reputation_bps(0, 0, 0, 0), 5_000);
        assert_eq!(reputation_bps(10, 0, 0, 0), 10_000);
        assert_eq!(reputation_bps(10, 2, 0, 0), 8_000);
        assert_eq!(reputation_bps(8, 0, 2, 0), 8_000);
        assert_eq!(reputation_bps(0, 0, 1, 0), 0);
        assert_eq!(reputation_bps(10, 0, 0, 1), 7_500);
        assert_eq!(reputation_bps(u64::MAX, 0, u64::MAX, u64::MAX), 0);
        assert_eq!(effective_bond_bps(15_000, 0), 15_000);
        assert_eq!(effective_bond_bps(15_000, 2), 25_000);
        assert_eq!(effective_bond_bps(15_000, u64::MAX), u64::MAX);
    }

    #[test]
    fn a_draw_goes_by_the_remainder() {
        assert_eq!((0..10_000).filter(|n| draw(*n, 7, 1_000, 5).is_some()).count(), 1_000);
        assert_eq!(draw(u64::MAX, 7, 10_000, 5), Some(2));
        assert_eq!(draw(0, 7, 0, 5), None);
        assert_eq!(draw(0, 7, 10_000, 0), None);
    }

    const CLAIM: Said = Said { high: 1, low: 2, units: PRICED_UNITS as u64 };
    const OTHER: Said = Said { high: 9, low: 2, units: PRICED_UNITS as u64 };
    const TIMES: Times = Times { toss_ms: 10, open_ms: 20, show_ms: 30, window_ms: 40, verdict_ms: 50 };
    const RATES: Rates = Rates { finder_bps: 2_500, miss_bps: 1_000 };
    /// The sums of docs/specs/23: a job pays 100, a check 100, the judges 200, and 800 of the executor's bond lie for it.
    fn job(phase: Phase) -> Job {
        Job {
            phase, since_ms: 1_000, deadline_ms: 5_000, span_ms: 4_000, opened: true, wait: false, claim: CLAIM, max_units: PRICED_UNITS as u64, price: 100, escrow: 100,
            elapsed_ms: 5, late_ms: 10, late_bps: 1_000, locked: 800, pay: 100, fee: 200, challenge: 0,
        }
    }
    fn say(said: Said) -> Answer {
        Answer::Told { said, delivered: true }
    }
    fn of(a: Answer, b: Answer) -> Answers {
        Answers { a, b, c: Answer::Unbought }
    }
    /// What there was is what is given out.
    fn whole(j: &Job, x: &Answers, e: &End) {
        let put = |a: &Answer| match a {
            Answer::Unbought => 0,
            Answer::Untossed | Answer::Nobody => j.pay,
            _ => 2 * j.pay + j.fee,
        };
        let got = [&e.a, &e.b, &e.c].iter().map(|g| g.pay + g.back).sum::<u128>();
        assert_eq!(e.buyer + e.executor + e.judges + e.challenger + e.freed + got, j.escrow + j.locked + j.challenge + put(&x.a) + put(&x.b) + put(&x.c));
    }
    fn ends(j: &Job, x: &Answers, note: Option<Said>, now: u64) -> End {
        let e = end(j, &TIMES, &RATES, x, &note, now).expect("it ends");
        whole(j, x, &e);
        e
    }
    fn early(j: &Job, x: &Answers, now: u64) {
        assert_eq!(end(j, &TIMES, &RATES, x, &None, now), None);
    }

    #[test]
    fn nobody_claims() {
        let (j, x) = (job(Phase::Open), of(Answer::Untossed, Answer::Unbought));
        early(&j, &x, 4_999);
        let e = ends(&j, &x, None, 5_000);
        assert_eq!((e.fate, e.buyer, e.executor, e.freed), (Fate::Late, 280, 0, 720));
    }

    #[test]
    fn nobody_was_drawn() {
        let (j, x) = (job(Phase::Shown), of(Answer::Nobody, Answer::Unbought));
        early(&j, &x, 1_039);
        let e = ends(&j, &x, None, 1_040);
        assert_eq!((e.fate, e.buyer, e.executor, e.freed), (Fate::Stands, 100, 100, 800));
        // The buyer kept the coin back
        let e = ends(&j, &of(Answer::Untossed, Answer::Unbought), None, 1_040);
        assert_eq!((e.buyer, e.executor), (0, 200));
        // Late work
        let e = ends(&Job { elapsed_ms: 11, ..job(Phase::Shown) }, &x, None, 1_040);
        assert_eq!((e.buyer, e.executor), (110, 90));
    }

    #[test]
    fn a_claim_that_isnt_shown_is_lost() {
        let x = of(Answer::Nobody, Answer::Unbought);
        for (phase, until) in [(Phase::Ready, 1_030), (Phase::Asked, 1_030), (Phase::Claimed, 1_040)] {
            early(&job(phase), &x, until - 1);
            let e = ends(&job(phase), &x, None, until);
            assert_eq!((e.fate, e.buyer, e.executor, e.freed), (Fate::Unshown, 1_000, 0, 0));
        }
        // Who reported has done their part, and who didn't hasn't
        let (j, x) = (job(Phase::Drawn), of(Answer::Reported, Answer::Silent));
        early(&j, &x, 5_049);
        let e = ends(&j, &x, None, 5_050);
        assert_eq!((e.fate, e.a, e.b), (Fate::Unshown, Gets { pay: 100, back: 300 }, Gets { pay: 0, back: 270 }));
        assert_eq!(e.buyer, 100 + 800 + 100 + 30);
        // No opening for those who were drawn
        let (j, x) = (Job { opened: false, ..job(Phase::Drawn) }, of(Answer::Silent, Answer::Silent));
        early(&j, &x, 1_019);
        let e = ends(&j, &x, None, 1_020);
        assert_eq!((e.fate, e.a, e.b, e.buyer), (Fate::Closed, Gets { pay: 100, back: 300 }, Gets { pay: 100, back: 300 }, 900));
    }

    #[test]
    fn those_who_were_drawn_agree() {
        let (j, x) = (job(Phase::Heard), of(say(CLAIM), say(CLAIM)));
        let e = ends(&j, &x, None, 1_000);
        assert_eq!((e.fate, e.executor, e.judges, e.freed, e.a, e.b), (Fate::Stands, 100, 0, 800, Gets { pay: 100, back: 300 }, Gets { pay: 100, back: 300 }));
        // One of them isn't there
        let (j, x) = (job(Phase::Seen), of(say(CLAIM), Answer::Silent));
        early(&j, &x, 1_029);
        let e = ends(&j, &x, None, 1_030);
        assert_eq!((e.fate, e.buyer, e.b), (Fate::Stands, 130, Gets { pay: 0, back: 270 }));
        // None of them is: as if nobody had been drawn
        let x = of(Answer::Reported, Answer::Silent);
        early(&j, &x, 1_069);
        let e = ends(&j, &x, None, 1_070);
        assert_eq!((e.fate, e.a, e.b), (Fate::Stands, Gets { pay: 0, back: 270 }, Gets { pay: 0, back: 270 }));
    }

    #[test]
    fn the_judges_find_something_else() {
        let (j, x) = (job(Phase::Heard), of(say(OTHER), say(CLAIM)));
        assert!(judged(&j, &TIMES, &x, 1_000));
        early(&j, &x, 1_000);
        let e = ends(&j, &x, Some(OTHER), 1_000);
        // Of 800 the judges have 200 and the finder a quarter of the rest. The other peer's stake: 200 to the judges, 100 to the buyer with its pay
        assert_eq!((e.fate, e.executor, e.freed, e.judges, e.buyer), (Fate::Refuted, 0, 0, 400, 100 + 450 + 200));
        assert_eq!((e.a, e.b), (Gets { pay: 250, back: 300 }, Gets { pay: 0, back: 0 }));
        // Two who found it share, and what doesn't divide is the buyer's
        let x = Answers { a: say(OTHER), b: say(OTHER), c: say(OTHER) };
        let e = ends(&Job { locked: 801, ..job(Phase::Heard) }, &x, Some(OTHER), 1_000);
        assert_eq!((e.a.pay, e.b.pay, e.c.pay, e.buyer), (150, 150, 150, 100 + 451));
        // The run is right and its output can't be had
        let x = of(Answer::Told { said: CLAIM, delivered: false }, Answer::Nobody);
        let e = ends(&j, &x, Some(UNDELIVERED), 1_000);
        assert_eq!((e.fate, e.a), (Fate::Refuted, Gets { pay: 250, back: 300 }));
        // Somebody who challenged
        let (j, x) = (Job { challenge: 200, ..job(Phase::Heard) }, of(Answer::Unbought, Answer::Unbought));
        let e = ends(&j, &x, Some(OTHER), 1_000);
        assert_eq!((e.buyer, e.judges, e.challenger, e.executor), (550, 200, 350, 0));
    }

    #[test]
    fn the_judges_find_what_was_claimed() {
        let (j, x) = (job(Phase::Heard), of(say(OTHER), say(CLAIM)));
        let e = ends(&j, &x, Some(CLAIM), 1_000);
        assert_eq!((e.fate, e.executor, e.freed, e.judges, e.buyer), (Fate::Upheld, 200, 800, 200, 100));
        assert_eq!((e.a, e.b), (Gets { pay: 0, back: 0 }, Gets { pay: 100, back: 300 }));
        let (j, x) = (Job { challenge: 250, ..job(Phase::Heard) }, of(Answer::Unbought, Answer::Unbought));
        let e = ends(&j, &x, Some(CLAIM), 1_000);
        assert_eq!((e.executor, e.judges, e.challenger), (150, 200, 0));
        // For the judges in any case
        let e = ends(&Job { wait: true, ..job(Phase::Heard) }, &x, Some(CLAIM), 1_000);
        assert_eq!((e.fate, e.executor, e.judges), (Fate::Upheld, 100, 0));
    }

    #[test]
    fn an_opening_that_doesnt_open() {
        let (j, x) = (job(Phase::Heard), of(say(GARBLED), Answer::Nobody));
        for (note, judges) in [(Some(CLAIM), 100), (Some(OTHER), 300), (None, 0)] {
            let e = ends(&j, &x, note, 1_050);
            assert_eq!((e.a, e.judges), (Gets { pay: 0, back: 300 }, judges));
        }
    }

    #[test]
    fn the_judges_sleep() {
        let (j, x) = (Job { challenge: 200, ..job(Phase::Heard) }, of(Answer::Unbought, Answer::Unbought));
        early(&j, &x, 1_049);
        let e = ends(&j, &x, None, 1_050);
        assert_eq!((e.fate, e.buyer, e.executor, e.freed, e.judges), (Fate::Silent, 100, 200, 800, 0));
        let e = ends(&job(Phase::Heard), &of(say(OTHER), say(CLAIM)), None, 1_050);
        assert_eq!((e.executor, e.a, e.b), (0, Gets { pay: 100, back: 300 }, Gets { pay: 100, back: 300 }));
    }

    #[test]
    fn what_may_follow() {
        use Phase::*;
        assert_eq!(next(&Open, &Open, &Op::Claim { coin: true }), Ok(Claimed));
        assert_eq!(next(&Open, &Open, &Op::Claim { coin: false }), Ok(Ready));
        assert_eq!(next(&Open, &Late, &Op::Claim { coin: true }), Err(TOO_LATE));
        assert_eq!(next(&Claimed, &Claimed, &Op::Claim { coin: true }), Err(WRONG_STATE));
        assert_eq!(next(&Open, &Open, &Op::Refuse { in_time: false }), Err(TOO_LATE));
        assert_eq!(next(&Claimed, &Ready, &Op::Toss { drawn: true }), Err(TOO_LATE));
        assert_eq!(next(&Claimed, &Claimed, &Op::Show { reported: false, wait: false }), Err(TOO_EARLY));
        assert_eq!(next(&Claimed, &Ready, &Op::Show { reported: false, wait: false }), Ok(Shown));
        assert_eq!(next(&Ready, &Unshown, &Op::Show { reported: false, wait: false }), Err(TOO_LATE));
        assert_eq!(next(&Shown, &Stood, &Op::Challenge), Err(TOO_LATE));
        assert_eq!(next(&Seen, &Shown, &Op::Tell { last: true }), Err(TOO_LATE));
        assert_eq!(next(&Seen, &Shown, &Op::Challenge), Ok(Heard));
    }

    #[test]
    fn time_has_an_end() {
        assert_eq!(later(u64::MAX - 1, 5), u64::MAX);
        let j = Job { since_ms: u64::MAX - 1, ..job(Phase::Shown) };
        early(&j, &of(Answer::Nobody, Answer::Nobody), u64::MAX - 1);
        ends(&j, &of(Answer::Nobody, Answer::Nobody), None, u64::MAX);
    }
}
