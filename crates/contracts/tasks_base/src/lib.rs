//! The base of the contract `tasks` (Spec 32): when a slot is due and in which beat it stands, which of the seats is paid for it, what comes of a bill or an act that
//! somebody has asked about, and who gets what then. Times are whole milliseconds. `proof/TasksBaseProof.lean` proves its laws about this very source.
#![no_std]
#![forbid(unsafe_code)]

/// No amount of one item is above this, so there is always room for a few of them together.
pub const MOST: u128 = 1_329_227_995_784_915_872_903_807_060_280_344_576;
/// What a number of JavaScript holds exactly. No time of a task is above it.
pub const MOST_MS: u64 = 9_007_199_254_740_992;

/// Whether `ms` have gone by since `at`.
pub fn passed(at: u64, ms: u64, now: u64) -> bool {
    at <= now && ms <= now - at
}

/// A task that runs again and again.
pub struct Every { pub first_ms: u64, pub every_ms: u64, pub until_ms: u64 }
/// When slot `n` is due. None: never, since the task has ended by then.
pub fn due(w: &Every, n: u64) -> Option<u64> {
    if w.every_ms == 0 { return None }
    if w.first_ms > w.until_ms { return None }
    let most = (w.until_ms - w.first_ms) / w.every_ms;
    if n > most { return None }
    Some(w.first_ms + n * w.every_ms)
}

/// From when seat `seat` may run a slot, if none before it did. Seat 0 is the executor, the others its standbys. None: these are no such numbers.
pub fn turn_from(due: u64, grace: u64, seat: u64) -> Option<u64> {
    if due > MOST_MS { return None }
    if grace > MOST_MS { return None }
    if seat > 3 { return None }
    Some(due + seat * grace)
}
/// The period in whose beat that run stands.
pub fn period(at: u64, beat: u64) -> Option<u64> {
    if beat == 0 { return None }
    Some(at / beat)
}
/// Whether the beat of `period` may be written now: in the period after it, and never again.
pub fn in_beat(period: u64, beat: u64, now: u64) -> bool {
    if beat == 0 { return false }
    let d = now / beat;
    if d == 0 { return false }
    d - 1 == period
}
/// Whether the beat of `period` can't be written any more.
pub fn closed(period: u64, beat: u64, now: u64) -> bool {
    if beat == 0 { return false }
    let d = now / beat;
    if d < 2 { return false }
    period <= d - 2
}
/// Whether the beat of `period` is still there at `at`, where the last `keep` of an executor are kept, each in the place of `period % keep`.
pub fn kept(period: u64, beat: u64, keep: u64, at: u64) -> bool {
    if beat == 0 { return false }
    let d = at / beat;
    if d <= period { return true }
    d - period <= keep
}

/// Whether a seat serves a slot: it had taken the task by then, and hadn't left it. Who hasn't left has the greatest number for `until`.
pub fn serves(from: u64, until: u64, due: u64) -> bool {
    from <= due && due < until
}
/// What the log says of a seat and a slot.
#[derive(Clone, Copy)]
pub struct Seen { pub serves: bool, pub beat: bool }
fn ran(s: Seen) -> bool {
    s.serves && s.beat
}
/// Which seat is paid for a slot: the first that serves it and has a beat there. What that beat says of the slot, it answers for. None: nobody is.
pub fn payee(a: Seen, b: Seen, c: Seen, d: Seen) -> Option<u64> {
    if ran(a) { return Some(0) }
    if ran(b) { return Some(1) }
    if ran(c) { return Some(2) }
    if ran(d) { return Some(3) }
    None
}
/// Whether a seat may bill the slots from `first` up to `after`, which it doesn't bill any more. `next`: the first slot after all that it has billed.
pub fn bills(next: u64, first: u64, after: u64, most: u64) -> bool {
    if first < next { return false }
    if after <= first { return false }
    after - first <= most
}
/// Whether slot `n` may act now, which began to be due at `due`. `next`: the first slot after the last that acted.
pub fn may_act(next: u64, n: u64, due: u64, late: u64, now: u64) -> bool {
    if n < next { return false }
    if now < due { return false }
    now - due < late
}
/// What `next` is once slot `n` has acted.
pub fn acted(n: u64) -> Option<u64> {
    if n == u64::MAX { return None }
    Some(n + 1)
}

/// How long there is for each thing.
#[derive(Clone, Copy)]
pub struct Times {
    /// To ask about an item, and to say that an answer is wrong.
    pub window_ms: u64,
    /// To answer.
    pub answer_ms: u64,
    /// For the judges.
    pub verdict_ms: u64,
}
/// Where a question about an item stands.
#[derive(Clone, Copy)]
pub enum Asked {
    Open,
    /// The leaf was shown in its beat.
    Answered,
    /// Whoever asked says that the leaf is wrong, and has put up a bond for that.
    Challenged,
}
/// What the judges found of a leaf.
#[derive(Clone, Copy)]
pub enum Found { Nothing, Same, Other }
/// What comes of a question, and of an item.
#[derive(Clone, Copy)]
pub enum End {
    /// It is too early to say.
    Waits,
    Stands,
    /// It is for the judges, and they say nothing.
    Silent,
    /// Nobody answered.
    Struck,
    /// The judges found something else.
    Refuted,
}
/// What a question comes to. `at` is from when its time runs: of an open one from the question, or from when the beat can be there, and else from the last that was said.
pub fn says(asked: Asked, at: u64, t: Times, found: Found, now: u64) -> End {
    match asked {
        Asked::Open => if passed(at, t.answer_ms, now) { End::Struck } else { End::Waits },
        Asked::Answered => if passed(at, t.window_ms, now) { End::Stands } else { End::Waits },
        Asked::Challenged => match found {
            Found::Same => End::Stands,
            Found::Other => End::Refuted,
            Found::Nothing => if passed(at, t.verdict_ms, now) { End::Silent } else { End::Waits },
        },
    }
}
/// What an item comes to that nobody asks about, where one can since `since`.
pub fn unasked(since: u64, t: Times, now: u64) -> End {
    if passed(since, t.window_ms, now) { End::Stands } else { End::Waits }
}
/// Whether an item is lost by this.
pub fn lost(e: End) -> bool {
    match e {
        End::Struck => true,
        End::Refuted => true,
        End::Waits => false,
        End::Stands => false,
        End::Silent => false,
    }
}
/// What an item comes to by what was found so far and by one question more. The first that it is lost by takes it, at once. It stands only if nothing speaks against it.
pub fn join(so_far: End, next: End) -> End {
    match so_far {
        End::Struck => End::Struck,
        End::Refuted => End::Refuted,
        End::Stands => next,
        End::Waits => if lost(next) { next } else { End::Waits },
        End::Silent => match next {
            End::Stands => End::Silent,
            End::Silent => End::Silent,
            End::Waits => End::Waits,
            End::Struck => End::Struck,
            End::Refuted => End::Refuted,
        },
    }
}

/// What is left in the task once an item is paid out of it, and what is locked of the bond.
#[derive(Clone, Copy)]
pub struct Opened { pub pot: u128, pub locked: u128 }
/// An item takes `pay` out of the pot, and locks `need` of the bond for itself alone. None: there isn't so much.
pub fn take(pot: u128, bond: u128, locked: u128, pay: u128, need: u128) -> Option<Opened> {
    if pay > MOST { return None }
    if need > MOST { return None }
    if pay > pot { return None }
    if locked > bond { return None }
    if need > bond - locked { return None }
    Some(Opened { pot: pot - pay, locked: locked + need })
}
fn least(a: u128, b: u128) -> u128 {
    if a < b { a } else { b }
}
/// Who gets what of an item: `payee` and `back` are its pay, and the others its lock.
#[derive(Clone, Copy)]
pub struct Shares {
    pub payee: u128,
    /// To the task's owner.
    pub back: u128,
    /// Of the lock, what is the executor's again.
    pub freed: u128,
    pub owner: u128,
    pub finder: u128,
    pub judges: u128,
}
/// The end of an item that has so much left to pay and so much locked. `fee` is the judges', and `reward` the finder's, as far as the lock goes. None: it waits.
pub fn share(how: End, pay: u128, locked: u128, fee: u128, reward: u128) -> Option<Shares> {
    match how {
        End::Waits => None,
        End::Stands => Some(Shares { payee: pay, back: 0, freed: locked, owner: 0, finder: 0, judges: 0 }),
        End::Silent => Some(Shares { payee: 0, back: pay, freed: locked, owner: 0, finder: 0, judges: 0 }),
        End::Struck => {
            let finder = least(reward, locked);
            Some(Shares { payee: 0, back: pay, freed: 0, owner: locked - finder, finder, judges: 0 })
        }
        End::Refuted => {
            let judges = least(fee, locked);
            let rest = locked - judges;
            let finder = least(reward, rest);
            Some(Shares { payee: 0, back: pay, freed: 0, owner: rest - finder, finder, judges })
        }
    }
}
/// A bond, and what of it is locked.
#[derive(Clone, Copy)]
pub struct Bond { pub bond: u128, pub locked: u128 }
/// Of a bond so much was locked for an item that ends, of which `freed` is free again and the rest gone.
pub fn release(bond: u128, locked: u128, of: u128, freed: u128) -> Option<Bond> {
    if freed > of { return None }
    if of > locked { return None }
    if locked > bond { return None }
    Some(Bond { bond: bond - (of - freed), locked: locked - of })
}
/// Who gets what was put up for a question.
#[derive(Clone, Copy)]
pub struct Returns {
    /// Of the fee, to whoever asked.
    pub fee_back: u128,
    /// And to the executor, for the answer.
    pub fee_paid: u128,
    pub bond_back: u128,
    pub bond_paid: u128,
    pub judges: u128,
}
/// The end of a question, once its item ends. `bond` is 0 if nobody challenged, and `over` says that the item is lost, by this question or another.
pub fn returns(asked: Asked, how: End, over: bool, fee: u128, bond: u128, judge: u128) -> Returns {
    match asked {
        Asked::Open => Returns { fee_back: fee, fee_paid: 0, bond_back: bond, bond_paid: 0, judges: 0 },
        Asked::Answered => Returns { fee_back: 0, fee_paid: fee, bond_back: bond, bond_paid: 0, judges: 0 },
        Asked::Challenged => match how {
            End::Stands => {
                let judges = least(judge, bond);
                Returns { fee_back: 0, fee_paid: fee, bond_back: 0, bond_paid: bond - judges, judges }
            }
            End::Silent => if over {
                Returns { fee_back: 0, fee_paid: fee, bond_back: bond, bond_paid: 0, judges: 0 }
            } else {
                Returns { fee_back: 0, fee_paid: fee, bond_back: 0, bond_paid: bond, judges: 0 }
            },
            End::Waits => Returns { fee_back: 0, fee_paid: fee, bond_back: bond, bond_paid: 0, judges: 0 },
            End::Struck => Returns { fee_back: 0, fee_paid: fee, bond_back: bond, bond_paid: 0, judges: 0 },
            End::Refuted => Returns { fee_back: 0, fee_paid: fee, bond_back: bond, bond_paid: 0, judges: 0 },
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const T: Times = Times { window_ms: 40, answer_ms: 30, verdict_ms: 50 };

    #[test]
    fn slots_and_beats() {
        let w = Every { first_ms: 1_000, every_ms: 250, until_ms: 1_999 };
        assert_eq!([0, 3, 4].map(|n| due(&w, n)), [Some(1_000), Some(1_750), None]);
        assert_eq!(due(&Every { every_ms: 0, ..w }, 0), None);
        assert_eq!(due(&Every { first_ms: 5, every_ms: 1, until_ms: u64::MAX }, u64::MAX - 5), Some(u64::MAX));
        assert_eq!(turn_from(1_000, 200, 3), Some(1_600));
        assert_eq!([turn_from(1, 1, 4), turn_from(MOST_MS + 1, 1, 0), turn_from(0, MOST_MS + 1, 0)], [None; 3]);
        assert_eq!([period(1_600, 100), period(1_600, 0)], [Some(16), None]);
        // The beat of a period is written in the one after it, closed in the next, and there for `keep` periods after its own
        for d in 0..40 {
            let now = d * 100 + 99;
            assert_eq!(in_beat(16, 100, now), d == 17);
            assert_eq!(closed(16, 100, now), d >= 18);
            assert_eq!(kept(16, 100, 8, now), d <= 24);
        }
    }

    #[test]
    fn one_seat_is_paid() {
        let of = |n: u32, j: u32| Seen { serves: n >> (2 * j) & 1 == 1, beat: n >> (2 * j + 1) & 1 == 1 };
        for n in 0..256 {
            let first = (0..4).find(|j| of(n, *j).serves && of(n, *j).beat);
            assert_eq!(payee(of(n, 0), of(n, 1), of(n, 2), of(n, 3)), first.map(u64::from));
        }
        assert!(serves(5, 9, 5) && serves(5, 9, 8) && !serves(5, 9, 4) && !serves(5, 9, 9));
    }

    #[test]
    fn numbers_only_rise() {
        assert!(bills(3, 3, 5, 2) && bills(3, 9, 10, 2));
        assert!(!bills(3, 2, 5, 9) && !bills(3, 5, 5, 9) && !bills(3, 5, 4, 9) && !bills(3, 3, 6, 2));
        assert!(may_act(3, 3, 100, 10, 100) && may_act(3, 7, 100, 10, 109));
        assert!(!may_act(4, 3, 100, 10, 100) && !may_act(3, 3, 100, 10, 110) && !may_act(3, 3, 100, 10, 99));
        assert_eq!([acted(0), acted(u64::MAX)], [Some(1), None]);
    }

    #[test]
    fn what_a_question_comes_to() {
        assert!(matches!(says(Asked::Open, 100, T, Found::Nothing, 129), End::Waits));
        assert!(matches!(says(Asked::Open, 100, T, Found::Same, 130), End::Struck));
        assert!(matches!(says(Asked::Answered, 100, T, Found::Nothing, 139), End::Waits));
        assert!(matches!(says(Asked::Answered, 100, T, Found::Nothing, 140), End::Stands));
        assert!(matches!(says(Asked::Challenged, 100, T, Found::Same, 100), End::Stands));
        assert!(matches!(says(Asked::Challenged, 100, T, Found::Other, 100), End::Refuted));
        assert!(matches!(says(Asked::Challenged, 100, T, Found::Nothing, 149), End::Waits));
        assert!(matches!(says(Asked::Challenged, 100, T, Found::Nothing, 150), End::Silent));
        // A time before that one, as where times may go back, lets nothing pass
        assert!(matches!(says(Asked::Open, 100, T, Found::Nothing, 0), End::Waits));
        assert!(matches!(unasked(100, T, 139), End::Waits) && matches!(unasked(100, T, 140), End::Stands));
    }

    const ENDS: [End; 5] = [End::Waits, End::Stands, End::Silent, End::Struck, End::Refuted];
    #[test]
    fn together_they_are_as_bad_as_the_worst() {
        // Lost, else it waits, else the judges were silent, else it stands
        let weight = |e: End| match e { End::Stands => 0, End::Silent => 1, End::Waits => 2, End::Struck | End::Refuted => 3 };
        for a in ENDS {
            for b in ENDS {
                assert_eq!(weight(join(a, b)), weight(a).max(weight(b)));
            }
        }
        assert!(matches!(join(End::Struck, End::Refuted), End::Struck) && matches!(join(End::Refuted, End::Struck), End::Refuted));
    }

    #[test]
    fn nothing_is_made_or_lost() {
        for end in ENDS {
            for (pay, locked, fee, reward) in [(100, 500, 20, 120), (0, 500, 600, 1), (100, 10, 4, 9), (7, 0, 1, 1)] {
                let Some(s) = share(end, pay, locked, fee, reward) else {
                    assert!(matches!(end, End::Waits));
                    continue;
                };
                assert_eq!((s.payee + s.back, s.freed + s.owner + s.finder + s.judges), (pay, locked));
            }
            for asked in [Asked::Open, Asked::Answered, Asked::Challenged] {
                for over in [false, true] {
                    let r = returns(asked, end, over, 9, 70, 20);
                    assert_eq!((r.fee_back + r.fee_paid, r.bond_back + r.bond_paid + r.judges), (9, 70));
                }
            }
        }
        let o = take(100, 50, 20, 60, 30).unwrap();
        assert_eq!((o.pot, o.locked), (40, 50));
        assert!(take(100, 50, 20, 60, 31).is_none() && take(59, 50, 20, 60, 30).is_none() && take(u128::MAX, 1, 0, MOST + 1, 0).is_none());
        let b = release(50, 40, 30, 5).unwrap();
        assert_eq!((b.bond, b.locked), (25, 10));
        assert!(release(50, 40, 41, 0).is_none() && release(50, 40, 30, 31).is_none() && release(39, 40, 1, 1).is_none());
    }
}
