//! Lets anybody check what another ledger did, so that a vault here needn't take its committee's word for it (Spec 07). Whoever *posts* a state claims that steps
//! by that ledger's rules lead there from the last one that stands, and puts something up. Others *ask* for one step, for all, or what became of a transaction
//! that was asked for here. This ledger runs what is shown for an answer itself (`Finding`). A question that nobody answers in time strikes the post. One that
//! has no open question once its time is up stands, and vaults go by it (`stands`).
use bridge::{said, shown, Next, Shown, COMMITTEE, NOT_KNOWN, NOT_OPEN, NOT_YOURS, OTHER_ROW, STANDS};
use contract::account::says;
use contract::{choice, decode, record, Amount, Claim, DomainId, Finding, Goes, Id, Look, No, Question, Yes, FINDING, MALFORMED};
use dispute::{answer as answered, ask, passed, shares, stands, End, Post as Course, Times};

record! { Terms {
    /// Half of what a question puts up.
    fee: Amount = "fee",
    log: Id = "log",
    /// Half of what a post puts up.
    bond: Amount = "bond",
    /// Who has to agree to every question; None: anybody may ask.
    gate: Option<Id> = "gate",
    ask_ms: u64 = "askMs",
    asset: Id = "asset",
    /// The hash of the other ledger's `LedgerRules`.
    rules: Id = "rules",
    domain: DomainId = "domain",
    /// The account over there that says who signs next.
    keeper: Option<Id> = "keeper",
    answer_ms: u64 = "answerMs",
    /// How soon a transaction that was asked for here has to be dealt with, and how old a state may be when it is posted.
    include_ms: u64 = "includeMs",
} }
record! {
    /// A state that stands: by which post, and the latest time of any step by then.
    Tip { post: Id = "post", root: Id = "root", clock_ms: u64 = "clockMs", through_ms: u64 = "throughMs", }
}
record! { Watch { tip: Tip = "tip", terms: Terms = "terms", trust: Id = "trust", } }
record! { Post {
    /// The transaction that made it, which is what others call it by.
    by: Id = "by",
    tx: Id = "tx",
    at_ms: u64 = "atMs",
    /// What it goes on from: the post of the last state that stood, or one that is still to stand.
    base: Id = "base",
    open: u64 = "open",
    claim: Claim = "claim",
    shown: bool = "shown",
    trust: Id = "trust",
    made_ms: u64 = "madeMs",
} }
choice! { Asks {
    /// All steps.
    Data = "data" {},
    Step = "step" { index: u64 = "index" },
    /// What became of a transaction that was asked for.
    Omitted = "omitted" { input: Id = "input" },
} }
record! {
    /// `post`: the transaction that made it, since its `name` can be used again.
    Asked { by: Id = "by", asks: Asks = "asks", at_ms: u64 = "atMs", name: Id = "name", post: Id = "post", } }
// `name`, `question`: any that isn't in use.
choice! { Wish {
    Begin = "begin" { start: Tip = "start", terms: Terms = "terms", trust: Id = "trust" },
    /// `after`: the name of the post it goes on from, if that hasn't stood yet.
    Post = "post" { name: Id = "name", after: Option<Id> = "after", claim: Claim = "claim", poster: Id = "poster" },
    Ask = "ask" { name: Id = "name", asker: Id = "asker", wants: Asks = "wants", question: Id = "question" },
    Answer = "answer" { name: Id = "name", question: Id = "question" },
    Strike = "strike" { name: Id = "name", question: Id = "question" },
    /// The post of this question is gone.
    Over = "over" { name: Id = "name", question: Id = "question" },
    Stand = "stand" { name: Id = "name" },
    /// By whoever made it.
    Withdraw = "withdraw" { name: Id = "name" },
    /// A transaction that the other ledger should carry out, which this entry brings. No later post can say that nobody saw it.
    Request = "request" { input: Id = "input" },
    /// The other ledger's keeper says in the state that stands who signs next.
    Follow = "follow" {},
} }
/// Not what its terms ask for.
const BAD_POST: No = No(9);
const TOO_LATE: No = No(10);
const TOO_EARLY: No = No(11);
/// Nothing here shows it.
const NOT_FOUND: No = No(12);

const MOST: u128 = 1 << 120;
fn key(kind: &[u8], name: &Id) -> Vec<u8> {
    [kind, name].concat()
}
/// What this ledger found itself with what the entry brings.
fn found(q: &Question, is: impl Fn(&Finding) -> bool) -> Result<(), No> {
    let mut findings = q.statements.iter().filter(|s| s.core.type_id == FINDING && s.core.signers.is_empty());
    findings.any(|s| decode::<Finding>(&s.core.payload).is_ok_and(|f| is(&f))).then_some(()).ok_or(NOT_FOUND)
}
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
    /// Pays what was put up to whom it goes.
    fn pay(&self, q: &Question, yes: &mut Yes, end: End, poster: &Id, asker: &Id) -> Result<(), No> {
        let s = shares(end, self.bond.low(), self.fee.low());
        for (n, to) in [(s.poster, Goes::One { id: *poster }), (s.asker, Goes::One { id: *asker }), (s.gone, Goes::Supply { unit: None, resource_id: self.asset })] {
            if n > 0 {
                yes.give(q.mine(&self.asset)?, n, to);
            }
        }
        Ok(())
    }
}

contract::program!(answer);
fn answer(q: &Question) -> Result<Yes, No> {
    let wish: Wish = decode(q.input()).map_err(|_| MALFORMED)?;
    let mut yes = Yes::default();
    if let Wish::Request { input } = wish {
        let (at, None) = q.own::<u64>(&key(b"want/", &input))? else { return Err(MALFORMED) };
        found(q, |f| *f == Finding::Carried { input })?;
        yes.put(at, &q.at_ms);
        return Ok(yes);
    }
    let (at, watch) = q.own::<Watch>(b"watch")?;
    let (wish, mut w) = match (wish, watch) {
        (Wish::Begin { terms, trust, start }, None) => {
            let sound = terms.bond <= Amount::from_u128(MOST) && terms.fee <= Amount::from_u128(MOST) && terms.ask_ms > 0 && terms.answer_ms > 0;
            if !sound || start.through_ms > q.at_ms || start.clock_ms > start.through_ms {
                return Err(MALFORMED);
            }
            yes.put(q.place(STANDS)?, &Shown { root: start.root, through_ms: start.through_ms });
            yes.put(at, &Watch { tip: start, terms, trust });
            return Ok(yes);
        }
        (Wish::Begin { .. }, _) | (_, None) => return Err(MALFORMED),
        (wish, Some(w)) => (wish, w),
    };
    let post = |name: &Id| q.own::<Post>(&key(b"post/", name));
    let question = |name: &Id| q.own::<Asked>(&key(b"ask/", name));
    match wish {
        Wish::Post { name, after, claim: c, poster } => {
            let (row, None) = post(&name)? else { return Err(MALFORMED) };
            // From the last state that stood, or from a post that is there to be looked at
            let from = match after {
                None => w.tip.clone(),
                Some(name) => {
                    let p = post(&name)?.1.ok_or(NOT_OPEN)?;
                    Tip { post: p.tx, root: p.claim.to, clock_ms: p.claim.to_ms, through_ms: p.claim.through_ms }
                }
            };
            let follows = c.rules == w.terms.rules && c.from == from.root && c.from_ms == from.clock_ms && c.through_ms >= from.through_ms;
            // One without steps says that nothing happened. A state is of not long ago: what is asked about a request is asked of that time
            let formed = (c.count > 0 || c.from == c.to && c.from_ms == c.to_ms) && c.through_ms <= q.at_ms && !passed(c.through_ms, w.terms.include_ms, q.at_ms);
            if !follows || !formed {
                return Err(BAD_POST);
            }
            let signed = Finding::Signed { root: c.to, log_id: w.terms.log, domain_id: w.terms.domain.clone(), committee: w.trust, through_ms: c.through_ms };
            found(q, |f| *f == signed)?;
            yes.want(w.terms.asset, 2 * w.terms.bond.low());
            yes.put(row, &Post { tx: q.tx, by: poster, at_ms: q.at_ms, base: from.post, open: 0, claim: c, shown: false, trust: w.trust, made_ms: q.at_ms });
        }
        Wish::Ask { name, asker, wants, question: number } => {
            let (at_post, Some(p)) = post(&name)? else { return Err(NOT_OPEN) };
            let (row, None) = question(&number)? else { return Err(MALFORMED) };
            if w.terms.gate.is_some_and(|gate| !says(q, &gate)) {
                return Err(NOT_YOURS);
            }
            let sensible = match &wants {
                Asks::Data {} => !p.shown,
                Asks::Step { index } => *index < p.claim.count,
                // Due by when the post was made here, not by the time a committee wrote on its state
                Asks::Omitted { input } => q.own::<u64>(&key(b"want/", input))?.1.is_some_and(|at| passed(at, w.terms.include_ms, p.made_ms)),
            };
            if !sensible {
                return Err(MALFORMED);
            }
            let course = ask(p.course(), &w.terms.times(), q.at_ms).ok_or(TOO_LATE)?;
            yes.want(w.terms.asset, 2 * w.terms.fee.low());
            yes.put(row, &Asked { by: asker, asks: wants, at_ms: q.at_ms, name, post: p.tx });
            yes.put(at_post, &p.goes_on(course));
        }
        Wish::Answer { name, question: number } => {
            let (at_post, Some(p)) = post(&name)? else { return Err(NOT_OPEN) };
            let (row, Some(a)) = question(&number)? else { return Err(NOT_OPEN) };
            let c = &p.claim;
            let mut shows_all = false;
            match a.asks {
                // Somebody else asked for them too, and they were shown
                Asks::Data {} if p.shown => (),
                Asks::Data {} => {
                    found(q, |f| *f == Finding::Data { claim: c.clone() })?;
                    shows_all = true;
                }
                Asks::Step { index } => found(q, |f| *f == Finding::Step { claim: c.clone(), index })?,
                Asks::Omitted { input } => found(q, |f| *f == Finding::Refused { root: c.to, input, rules: c.rules, clock_ms: c.through_ms })?,
            }
            if a.post != p.tx {
                return Err(NOT_OPEN);
            }
            let course = answered(p.course(), &w.terms.times(), a.at_ms, q.at_ms, shows_all).ok_or(TOO_LATE)?;
            w.terms.pay(q, &mut yes, End::Answered, &p.by, &a.by)?;
            yes.drop(row);
            yes.put(at_post, &p.goes_on(course));
        }
        Wish::Strike { name, question: number } => {
            let (at_post, Some(p)) = post(&name)? else { return Err(NOT_OPEN) };
            let (row, Some(a)) = question(&number)? else { return Err(NOT_OPEN) };
            if a.post != p.tx {
                return Err(NOT_OPEN);
            }
            if !passed(a.at_ms, w.terms.answer_ms, q.at_ms) {
                return Err(TOO_EARLY);
            }
            w.terms.pay(q, &mut yes, End::Struck, &p.by, &a.by)?;
            yes.drop(row);
            yes.drop(at_post);
        }
        Wish::Over { name, question: number } => {
            let (row, Some(a)) = question(&number)? else { return Err(NOT_OPEN) };
            // Whoever asks could name another post here than the one it is about
            if a.name != name {
                return Err(OTHER_ROW);
            }
            if post(&name)?.1.is_some_and(|p| p.tx == a.post) {
                return Err(TOO_EARLY);
            }
            w.terms.pay(q, &mut yes, End::Over, &a.by, &a.by)?;
            yes.drop(row);
        }
        Wish::Stand { name } => {
            let (row, Some(p)) = post(&name)? else { return Err(NOT_OPEN) };
            if !stands(&p.course(), &w.terms.times(), q.at_ms) {
                return Err(TOO_EARLY);
            }
            // Only from the last one that stood, and only on the word of the committee that signs now
            if p.base != w.tip.post || p.trust != w.trust {
                return Err(NOT_KNOWN);
            }
            w.terms.pay(q, &mut yes, End::Kept, &p.by, &p.by)?;
            w.tip = Tip { post: p.tx, root: p.claim.to, clock_ms: p.claim.to_ms, through_ms: p.claim.through_ms };
            yes.put(q.place(STANDS)?, &Shown { root: w.tip.root, through_ms: w.tip.through_ms });
            yes.drop(row);
            yes.put(at, &w);
        }
        Wish::Withdraw { name } => {
            let (row, Some(p)) = post(&name)? else { return Err(NOT_OPEN) };
            if !says(q, &p.by) {
                return Err(NOT_YOURS);
            }
            if p.open > 0 {
                return Err(TOO_EARLY);
            }
            w.terms.pay(q, &mut yes, End::Kept, &p.by, &p.by)?;
            yes.drop(row);
        }
        Wish::Follow {} => {
            let x = shown(q)?;
            // Its root says all that is in it, so who signed the proof is no matter
            let there = x.log_id == w.terms.log && x.domain_id == w.terms.domain && x.root == w.tip.root && x.through_ms == w.tip.through_ms;
            if !there {
                return Err(NOT_KNOWN);
            }
            let next: Next = decode(said(x, &w.terms.keeper.ok_or(OTHER_ROW)?, COMMITTEE)?).map_err(|_| MALFORMED)?;
            w.trust = next.committee;
            yes.put(at, &w);
        }
        Wish::Begin { .. } | Wish::Request { .. } => return Err(MALFORMED),
    }
    Ok(yes)
}
