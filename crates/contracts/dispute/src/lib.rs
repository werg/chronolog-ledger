//! The base of every watch: when a post stands, and who gets what is put up. Times are in ms. `proof/DisputeProof.lean` proves its laws about this very source.
#![no_std]

pub struct Times {
    /// How long a post may be asked about.
    pub ask: u64,
    /// How long there is to answer.
    pub answer: u64,
}
pub struct Post {
    /// When its time began to run.
    pub at: u64,
    /// How many questions about it are open.
    pub open: u64,
    /// Whether all its steps were shown.
    pub shown: bool,
}
/// Whether `ms` have gone by since `at`.
pub fn passed(at: u64, ms: u64, now: u64) -> bool {
    at <= now && ms <= now - at
}
/// Somebody asks. None: too late.
pub fn ask(p: Post, t: &Times, now: u64) -> Option<Post> {
    if passed(p.at, t.ask, now) || p.open == u64::MAX {
        return None;
    }
    Some(Post { open: p.open + 1, ..p })
}
/// A question asked at `asked` is answered. If all steps are shown by that, everybody has another whole round to look at them.
pub fn answer(p: Post, t: &Times, asked: u64, now: u64, shows_all: bool) -> Option<Post> {
    if passed(asked, t.answer, now) || p.open == 0 {
        return None;
    }
    let open = p.open - 1;
    Some(if shows_all { Post { at: now, open, shown: true } } else { Post { open, ..p } })
}
/// Nobody has a question any more, and none can come.
pub fn stands(p: &Post, t: &Times, now: u64) -> bool {
    p.open == 0 && passed(p.at, t.ask, now)
}

/// Who gets what was put up: twice `bond` for a post, twice `fee` for a question.
pub struct Shares {
    pub poster: u128,
    pub asker: u128,
    /// Nobody. So whoever plays both sides pays for it.
    pub gone: u128,
}
pub enum End {
    /// A post stood, or was taken back.
    Kept,
    /// A question was answered.
    Answered,
    /// One wasn't, and its post falls with it.
    Struck,
    /// The post of a question is gone by another.
    Over,
}
pub fn shares(end: End, bond: u128, fee: u128) -> Shares {
    match end {
        End::Kept => Shares { poster: 2 * bond, asker: 0, gone: 0 },
        End::Answered => Shares { poster: fee, asker: 0, gone: fee },
        End::Struck => Shares { poster: 0, asker: bond + 2 * fee, gone: bond },
        End::Over => Shares { poster: 0, asker: 2 * fee, gone: 0 },
    }
}
