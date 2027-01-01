//! Lets anybody check what another ledger's money book did, step by step, via Chronolog's `verdict` word (Spec 07 §3).
mod judge;

use bridge::{row_of, shown, Shown, CAN_BE_FROZEN, NOT_KNOWN, NOT_OPEN, NOT_YOURS, OTHER_ROW, STANDS};
use contract::{can_freeze, choice, decode, record, yes, Amount, To, Id, Look, Mine, Needs, No, Question, Word, WordExt, ShownFrom, State, MALFORMED};
use dispute::{answer as answered, ask, passed, shares, stands, End, Post as Course, Times};
pub use judge::{carried_hash, is_step, step_input_hash, step_keys_hash, steps_root, Above, Before, BookOf, Claim, Evidence, ShownStep, StepInput, StepLeaf, TopicRoot};
use std::rc::Rc;

record! { Terms {
    fee: Amount = "fee",
    bond: Amount = "bond",
    book: Id = "book",
    gate: Option<Id> = "gate",
    ask_ms: u64 = "askMs",
    asset: Id = "asset",
    source: Rc<str> = "source",
    answer_ms: u64 = "answerMs",
    include_ms: u64 = "includeMs",
    home_source: Option<Rc<str>> = "homeSource",
} }
record! { Tip { post: Id = "post", root: Id = "root", through_ms: u64 = "throughMs", } }
record! { Watch { tip: Tip = "tip", terms: Terms = "terms", } }
record! { Post {
    by: Id = "by",
    tx: Id = "tx",
    at_ms: u64 = "atMs",
    base: Id = "base",
    open: u64 = "open",
    claim: Claim = "claim",
    shown: bool = "shown",
    made_ms: u64 = "madeMs",
} }
choice! { Asks {
    Data = "data" {},
    Step = "step" { index: u64 = "index" },
    Omitted = "omitted" { input: Id = "input" },
} }
record! { Asked { by: Id = "by", asks: Asks = "asks", at_ms: u64 = "atMs", name: Id = "name", post: Id = "post", } }

record! {
    /// What one begins with, and so what its id stands for.
    Opening { start: Tip = "start", terms: Terms = "terms", }
}
choice! { Wish {
    Post = "post" { name: Id = "name", after: Option<Id> = "after", claim: Claim = "claim", poster: Id = "poster" },
    Ask = "ask" { name: Id = "name", asker: Id = "asker", wants: Asks = "wants", question: Id = "question" },
    Answer = "answer" { name: Id = "name", signers: Vec<Id> = "signers", question: Id = "question" },
    Strike = "strike" { name: Id = "name", question: Id = "question" },
    Over = "over" { name: Id = "name", question: Id = "question" },
    Stand = "stand" { name: Id = "name" },
    Withdraw = "withdraw" { name: Id = "name" },
    /// `programs`: how many it names, since each is looked for (`judge::is_carried`). With fewer it comes to no end.
    Request = "request" { input: Id = "input", signers: Vec<Id> = "signers", programs: u32 = "programs" },
} }

const BAD_POST: No = No(9);
const TOO_LATE: No = No(10);
const TOO_EARLY: No = No(11);
const NOT_FOUND: No = No(12);

const MOST: u128 = 1 << 120;

impl Post {
    fn course(&self) -> Course {
        Course { at: self.at_ms, open: self.open, shown: self.shown }
    }
    fn goes_on(self, c: Course) -> Self {
        Self { at_ms: c.at, open: c.open, shown: c.shown, ..self }
    }
}
impl Terms {
    fn times(&self) -> Times {
        Times { ask: self.ask_ms, answer: self.answer_ms }
    }
    fn pay(&self, q: &Question, me: &Id, said: &mut Word, end: End, poster: &Id, asker: &Id) -> Result<(), No> {
        let s = shares(end, self.bond.low(), self.fee.low());
        for (n, to) in [
            (s.poster, To::Account { owner: *poster }),
            (s.asker, To::Account { owner: *asker }),
            (s.gone, To::Supply { unit: None, resource_id: self.asset }),
        ] {
            if n > 0 {
                said.pays_out(q.mine(me, &self.asset)?, n, to);
            }
        }
        Ok(())
    }
}

contract::program!(needs, begin, run);
/// What a verdict costs: `judgeFuel` of Chronolog's `BATCH_LIMITS`.
const VERDICT: u64 = 200_000;
fn needs(first: Option<&[u8]>, input: Option<&[u8]>) -> Needs {
    match input.map_or(Err(contract::Malformed), decode::<Wish>) {
        Ok(Wish::Answer { signers, .. }) => Needs::of(VERDICT + 50_000, first, input).signed_by(signers),
        // This log has their keys from then on, so that whoever has to can show why it was refused
        Ok(Wish::Request { signers, programs, .. }) => Needs::of(1_300 + VERDICT * u64::from(programs), first, input).signed_by(signers),
        _ => Needs::of(1_300, first, input),
    }
}

fn begin(first: &[u8], q: &Question, _: &Mine, state: &mut State) -> Result<Word, No> {
    let Opening { terms, start } = decode(first).map_err(|_| MALFORMED)?;
    let sound = terms.bond <= Amount::from_u128(MOST) && terms.fee <= Amount::from_u128(MOST) && terms.ask_ms > 0 && terms.answer_ms > 0 && terms.include_ms > 0;
    if !sound || start.through_ms > q.at_ms {
        return Err(MALFORMED);
    }
    if can_freeze(&terms.asset) {
        return Err(CAN_BE_FROZEN);
    }
    state.set(STANDS, &Shown { root: start.root, through_ms: start.through_ms })?;
    state.set(b"watch", &Watch { tip: start, terms })?;
    Ok(yes())
}
fn run(input: &[u8], q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let wish: Wish = decode(input).map_err(|_| MALFORMED)?;
    let mut said = yes();
    if let Wish::Request { input, signers, .. } = wish {
        let wk = row_of(b"want/", &input);
        if state.has(&wk) {
            return Err(MALFORMED);
        }
        let brings = mine.brings.as_deref().ok_or(NOT_FOUND)?;
        judge::is_carried(q, state, &input, brings, &signers)?;
        state.set(&wk, &q.at_ms)?;
        return Ok(said);
    }
    let mut w = state.get::<Watch>(b"watch")?.ok_or(MALFORMED)?;
    match wish {
        Wish::Post { name, after, claim: c, poster } => {
            let pk = row_of(b"post/", &name);
            if state.has(&pk) { return Err(MALFORMED); }
            let from = match after {
                None => w.tip.clone(),
                Some(after_name) => {
                    let p = state.get::<Post>(&row_of(b"post/", &after_name))?.ok_or(NOT_OPEN)?;
                    Tip { post: p.tx, root: p.claim.to, through_ms: p.claim.through_ms }
                }
            };
            let follows = c.book == w.terms.book && c.from == from.root && c.from_ms == from.through_ms && c.through_ms >= from.through_ms;
            let formed = (c.count > 0 || c.from == c.to) && c.through_ms <= q.at_ms && !passed(c.through_ms, w.terms.include_ms, q.at_ms);
            if !follows || !formed { return Err(BAD_POST); }
            let x = shown(q).map_err(|_| NOT_FOUND)?;
            let vouched = matches!(&x.of, ShownFrom::Source { name } if *name == w.terms.source) && x.root == c.to && x.through_ms == Some(c.through_ms);
            if !vouched { return Err(NOT_FOUND); }
            said.want(mine.me, w.terms.asset, 2 * w.terms.bond.low());
            state.set(&pk, &Post { tx: q.tx, by: poster, at_ms: q.at_ms, base: from.post, open: 0, claim: c, shown: false, made_ms: q.at_ms })?;
        }
        Wish::Ask { name, asker, wants, question: number } => {
            let pk = row_of(b"post/", &name);
            let p = state.get::<Post>(&pk)?.ok_or(NOT_OPEN)?;
            let ak = row_of(b"ask/", &number);
            if state.has(&ak) { return Err(MALFORMED); }
            if w.terms.gate.is_some_and(|gate| !q.speaks(&gate, mine, &mut said)) { return Err(NOT_YOURS); }
            let sensible = match &wants {
                Asks::Data {} => !p.shown,
                Asks::Step { index } => *index < p.claim.count,
                Asks::Omitted { input } => state.get::<u64>(&row_of(b"want/", input))?.is_some_and(|at| passed(at, w.terms.include_ms, p.made_ms)),
            };
            if !sensible { return Err(MALFORMED); }
            let course = ask(p.course(), &w.terms.times(), q.at_ms).ok_or(TOO_LATE)?;
            said.want(mine.me, w.terms.asset, 2 * w.terms.fee.low());
            state.set(&ak, &Asked { by: asker, asks: wants, at_ms: q.at_ms, name, post: p.tx })?;
            state.set(&pk, &p.goes_on(course))?;
        }
        Wish::Answer { name, question: number, .. } => {
            let pk = row_of(b"post/", &name);
            let p = state.get::<Post>(&pk)?.ok_or(NOT_OPEN)?;
            let ak = row_of(b"ask/", &number);
            let a = state.get::<Asked>(&ak)?.ok_or(NOT_OPEN)?;
            if a.post != p.tx { return Err(NOT_OPEN); }
            let mut shows_all = false;
            match a.asks {
                Asks::Data {} if p.shown => (),
                Asks::Data {} => {
                    let brings = mine.brings.as_deref().ok_or(NOT_FOUND)?;
                    if !judge::check_data(&p.claim, brings) { return Err(NOT_FOUND); }
                    shows_all = true;
                }
                Asks::Step { index } => {
                    let brings = mine.brings.as_deref().ok_or(NOT_FOUND)?;
                    if !judge::check_step(q, mine, state, w.terms.home_source.as_deref(), &p.claim, index, brings) {
                        return Err(NOT_FOUND);
                    }
                }
                Asks::Omitted { input } => {
                    let brings = mine.brings.as_deref().ok_or(NOT_FOUND)?;
                    if !judge::check_refused(state, &p.claim, &input, brings) {
                        return Err(NOT_FOUND);
                    }
                }
            }
            let course = answered(p.course(), &w.terms.times(), a.at_ms, q.at_ms, shows_all).ok_or(TOO_LATE)?;
            w.terms.pay(q, &mine.me, &mut said, End::Answered, &p.by, &a.by)?;
            state.drop(&ak);
            state.set(&pk, &p.goes_on(course))?;
        }
        Wish::Strike { name, question: number } => {
            let pk = row_of(b"post/", &name);
            let p = state.get::<Post>(&pk)?.ok_or(NOT_OPEN)?;
            let ak = row_of(b"ask/", &number);
            let a = state.get::<Asked>(&ak)?.ok_or(NOT_OPEN)?;
            if a.post != p.tx { return Err(NOT_OPEN); }
            if !passed(a.at_ms, w.terms.answer_ms, q.at_ms) { return Err(TOO_EARLY); }
            w.terms.pay(q, &mine.me, &mut said, End::Struck, &p.by, &a.by)?;
            state.drop(&ak);
            state.drop(&pk);
        }
        Wish::Over { name, question: number } => {
            let ak = row_of(b"ask/", &number);
            let a = state.get::<Asked>(&ak)?.ok_or(NOT_OPEN)?;
            if a.name != name { return Err(OTHER_ROW); }
            if state.get::<Post>(&row_of(b"post/", &name))?.is_some_and(|p| p.tx == a.post) { return Err(TOO_EARLY); }
            w.terms.pay(q, &mine.me, &mut said, End::Over, &a.by, &a.by)?;
            state.drop(&ak);
        }
        Wish::Stand { name } => {
            let pk = row_of(b"post/", &name);
            let p = state.get::<Post>(&pk)?.ok_or(NOT_OPEN)?;
            if !stands(&p.course(), &w.terms.times(), q.at_ms) { return Err(TOO_EARLY); }
            if p.base != w.tip.post { return Err(NOT_KNOWN); }
            w.terms.pay(q, &mine.me, &mut said, End::Kept, &p.by, &p.by)?;
            w.tip = Tip { post: p.tx, root: p.claim.to, through_ms: p.claim.through_ms };
            state.set(STANDS, &Shown { root: w.tip.root, through_ms: w.tip.through_ms })?;
            state.drop(&pk);
            state.set(b"watch", &w)?;
        }
        Wish::Withdraw { name } => {
            let pk = row_of(b"post/", &name);
            let p = state.get::<Post>(&pk)?.ok_or(NOT_OPEN)?;
            if !q.speaks(&p.by, mine, &mut said) { return Err(NOT_YOURS); }
            if p.open > 0 { return Err(TOO_EARLY); }
            w.terms.pay(q, &mine.me, &mut said, End::Kept, &p.by, &p.by)?;
            state.drop(&pk);
        }
        Wish::Request { .. } => return Err(MALFORMED),
    }
    Ok(said)
}
