//! Lets anybody check what another ledger's money book did, step by step, via Chronolog's `verdict` word (Spec 07 §3).
mod judge;

use bridge::{shown, Shown, CAN_BE_FROZEN, NOT_KNOWN, NOT_OPEN, NOT_YOURS, OTHER_ROW, STANDS};
use contract::{can_freeze, choice, decode, record, yes, Amount, To, Id, Look, Mine, Needs, No, Question, Word, WordExt, ShownFrom, State, MALFORMED};
use dispute::{answer as answered, ask, passed, shares, stands, End, Post as Course, Times};
pub use judge::{carried_hash, is_step, step_input_hash, step_keys_hash, steps_root, Above, Before, BookOf, Claim, Evidence, ShownStep, StepInput, StepLeaf, TopicRoot};
use std::rc::Rc;

record! { Terms {
    fee: Amount = "fee" as "The fee for a question" (sum "asset"),
    bond: Amount = "bond" as "The bond for a claim" (sum "asset"),
    book: Id = "book" as "The money book that is watched",
    gate: Option<Id> = "gate" as "Who lets questions through",
    ask_ms: u64 = "askMs" as "How long one can ask" (span),
    asset: Id = "asset" as "Bonds and fees are paid in" (asset),
    source: Rc<str> = "source" as "Where its states come from",
    answer_ms: u64 = "answerMs" as "How long an answer may take" (span),
    include_ms: u64 = "includeMs" as "How long a transaction may be left out" (span),
    home_source: Option<Rc<str>> = "homeSource",
} }
record! { Tip { post: Id = "post" as "The claim that it comes from", root: Id = "root" as "The state", through_ms: u64 = "throughMs" as "Has everything up to" (time), } }
record! { Watch { tip: Tip = "tip" as "The latest state that stands", terms: Terms = "terms", } }
record! { Post {
    by: Id = "by" as "Who claims it",
    tx: Id = "tx" as "The entry that claimed it",
    at_ms: u64 = "atMs" (time),
    base: Id = "base",
    open: u64 = "open" as "Questions that wait for an answer",
    claim: Claim = "claim",
    shown: bool = "shown" as "Its steps have been shown",
    made_ms: u64 = "madeMs" (time),
} }
choice! { Asks {
    Data = "data" as "To see all steps" {},
    Step = "step" as "To see one step" { index: u64 = "index" as "The step" },
    Omitted = "omitted" as "Why this was left out" { input: Id = "input" as "The transaction" (row "want/") },
} }
record! { Asked { by: Id = "by" as "Who asks", asks: Asks = "asks", at_ms: u64 = "atMs" (time), name: Id = "name", post: Id = "post", } }

record! {
    /// What one begins with, and so what its id stands for.
    Opening { start: Tip = "start" as "The state it starts from", terms: Terms = "terms", }
}
choice! { Wish {
    Post = "post" as "Claim a later state of the watched ledger, with a bond" { name: Id = "name" as "The name of the claim", after: Option<Id> = "after" as "The claim it follows" (row "post/"), claim: Claim = "claim", poster: Id = "poster" as "Who gets the bond back" },
    Ask = "ask" as "Question a claim, for a fee" { name: Id = "name" as "The claim" (row "post/"), asker: Id = "asker" as "Who asks", wants: Asks = "wants" as "What they ask", question: Id = "question" as "The name of the question" },
    Answer = "answer" as "Answer a question" { name: Id = "name" as "The claim" (row "post/"), signers: Vec<Id> = "signers" as "Whose signatures are checked", question: Id = "question" as "The question" (row "ask/") },
    Strike = "strike" as "Strike a claim whose question was not answered" { name: Id = "name" as "The claim" (row "post/"), question: Id = "question" as "The question" (row "ask/") },
    Over = "over" as "Give back a fee for a claim that is gone" { name: Id = "name" as "The claim", question: Id = "question" as "The question" (row "ask/") },
    Stand = "stand" as "Let a claim stand that nobody can question any more" { name: Id = "name" as "The claim" (row "post/") },
    Withdraw = "withdraw" as "Take a claim back" { name: Id = "name" as "The claim" (row "post/") },
    /// `programs`: how many it names, since each is looked for (`judge::is_carried`). With fewer it comes to no end.
    Request = "request" as "Ask that a transaction be carried out over there" { input: Id = "input" as "The name of the transaction", signers: Vec<Id> = "signers" as "Who signed it", programs: u32 = "programs" as "How many programs it names" },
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

contract::rows! { ROWS;
    WATCH = "watch": Watch,
    _ = "stands": Shown as "The state that stands",
    post_key(id) = "post/": Post as "A claim",
    ask_key(id) = "ask/": Asked as "A question",
    want_key(id) = "want/": u64 as "A transaction that was asked for",
}
contract::program! { needs, begin, run, first: Opening, input: Wish, rows: ROWS, brings: [Evidence, judge::Carried] }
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

fn begin(Opening { terms, start }: Opening, q: &Question, _: &Mine, state: &mut State) -> Result<Word, No> {
    let sound = terms.bond <= Amount::from_u128(MOST) && terms.fee <= Amount::from_u128(MOST) && terms.ask_ms > 0 && terms.answer_ms > 0 && terms.include_ms > 0;
    if !sound || start.through_ms > q.at_ms {
        return Err(MALFORMED);
    }
    if can_freeze(&terms.asset) {
        return Err(CAN_BE_FROZEN);
    }
    state.set(STANDS, &Shown { root: start.root, through_ms: start.through_ms })?;
    state.set(WATCH, &Watch { tip: start, terms })?;
    Ok(yes())
}
fn run(wish: Wish, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let mut said = yes();
    if let Wish::Request { input, signers, .. } = wish {
        let wk = want_key(&input);
        if state.has(&wk) {
            return Err(MALFORMED);
        }
        let brings = mine.brings.as_deref().ok_or(NOT_FOUND)?;
        judge::is_carried(q, state, &input, brings, &signers)?;
        state.set(&wk, &q.at_ms)?;
        return Ok(said);
    }
    let mut w = state.get::<Watch>(WATCH)?.ok_or(MALFORMED)?;
    match wish {
        Wish::Post { name, after, claim: c, poster } => {
            let pk = post_key(&name);
            if state.has(&pk) { return Err(MALFORMED); }
            let from = match after {
                None => w.tip.clone(),
                Some(after_name) => {
                    let p = state.get::<Post>(&post_key(&after_name))?.ok_or(NOT_OPEN)?;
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
            let pk = post_key(&name);
            let p = state.get::<Post>(&pk)?.ok_or(NOT_OPEN)?;
            let ak = ask_key(&number);
            if state.has(&ak) { return Err(MALFORMED); }
            if w.terms.gate.is_some_and(|gate| !q.speaks(&gate, mine, &mut said)) { return Err(NOT_YOURS); }
            let sensible = match &wants {
                Asks::Data {} => !p.shown,
                Asks::Step { index } => *index < p.claim.count,
                Asks::Omitted { input } => state.get::<u64>(&want_key(input))?.is_some_and(|at| passed(at, w.terms.include_ms, p.made_ms)),
            };
            if !sensible { return Err(MALFORMED); }
            let course = ask(p.course(), &w.terms.times(), q.at_ms).ok_or(TOO_LATE)?;
            said.want(mine.me, w.terms.asset, 2 * w.terms.fee.low());
            state.set(&ak, &Asked { by: asker, asks: wants, at_ms: q.at_ms, name, post: p.tx })?;
            state.set(&pk, &p.goes_on(course))?;
        }
        Wish::Answer { name, question: number, .. } => {
            let pk = post_key(&name);
            let p = state.get::<Post>(&pk)?.ok_or(NOT_OPEN)?;
            let ak = ask_key(&number);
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
            let pk = post_key(&name);
            let p = state.get::<Post>(&pk)?.ok_or(NOT_OPEN)?;
            let ak = ask_key(&number);
            let a = state.get::<Asked>(&ak)?.ok_or(NOT_OPEN)?;
            if a.post != p.tx { return Err(NOT_OPEN); }
            if !passed(a.at_ms, w.terms.answer_ms, q.at_ms) { return Err(TOO_EARLY); }
            w.terms.pay(q, &mine.me, &mut said, End::Struck, &p.by, &a.by)?;
            state.drop(&ak);
            state.drop(&pk);
        }
        Wish::Over { name, question: number } => {
            let ak = ask_key(&number);
            let a = state.get::<Asked>(&ak)?.ok_or(NOT_OPEN)?;
            if a.name != name { return Err(OTHER_ROW); }
            if state.get::<Post>(&post_key(&name))?.is_some_and(|p| p.tx == a.post) { return Err(TOO_EARLY); }
            w.terms.pay(q, &mine.me, &mut said, End::Over, &a.by, &a.by)?;
            state.drop(&ak);
        }
        Wish::Stand { name } => {
            let pk = post_key(&name);
            let p = state.get::<Post>(&pk)?.ok_or(NOT_OPEN)?;
            if !stands(&p.course(), &w.terms.times(), q.at_ms) { return Err(TOO_EARLY); }
            if p.base != w.tip.post { return Err(NOT_KNOWN); }
            w.terms.pay(q, &mine.me, &mut said, End::Kept, &p.by, &p.by)?;
            w.tip = Tip { post: p.tx, root: p.claim.to, through_ms: p.claim.through_ms };
            state.set(STANDS, &Shown { root: w.tip.root, through_ms: w.tip.through_ms })?;
            state.drop(&pk);
            state.set(WATCH, &w)?;
        }
        Wish::Withdraw { name } => {
            let pk = post_key(&name);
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
