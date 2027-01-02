//! An account about which several decide: a joint account, a board, an office, or one person with several devices.
//! Who has decided, and how much a right still allows, is counted by `rights`, about which the laws are proved.
use contract::account::{From, Group, Holds, Note, OpenBody, OpenWord, Opening, Pending, Right, Rules, Taken, Terms, Wish};
use contract::terms::{Kind, Terms as Reserved};
use contract::{decode, record, statement_type, yes, Agrees, Amount, Give, Id, Mine, Needs, No, Question, Source, State, To, Word, MALFORMED};
use rights::{
    decide_group, decided, direct_voice, dispatch_wish, may_give, pass_allowed, reserves_window_ok, right_window_active, take, word_holds, DispatchDecision, Limit, Used, WishKind,
};
use std::cell::RefCell;

const NOT_DECIDED: No = No(3);
const NOT_YET: No = No(4);
const TOO_MUCH: No = No(5);
const NO_RIGHT: No = No(6);
const THERE_ALREADY: No = No(7);

pub const MAX_MEMBERS: usize = 32;
/// Maximum encoded `OpenBody` size (bytes) accepted by `Wish::Say`.
///
/// Chosen so that:
/// - `Wish::Say` (`OpenBody` + 74 B CBOR framing) fits within `book`'s `MAX_INPUT_BYTES` (16,384 B);
/// - `OpenWord { body, said, untilMs }` fits within `book`'s `MAX_VALUE_BYTES` (18,432 B) even when
///   every possible voter in `everybody(&rules)` (up to `MAX_MEMBERS` own + `MAX_MEMBERS` helpers = 64
///   members, 2,209 B CBOR overhead) adds their voice;
/// - 16-give payouts, 32-member two-key operator notes, and 2,000-character UTF-8 notes all fit while
///   bounding per-call Wasm memory, fuel, and state-row size.
pub const MAX_PLAN: usize = 16_000;
const _: () = assert!(MAX_PLAN + 33 + 2 * MAX_MEMBERS * 34 <= contract::MAX_VALUE_BYTES);
pub const MAX_LINE: usize = 8;


/// Who speaks in this entry.
struct Voices<'a> {
    q: &'a Question,
    mine: &'a Mine,
    approval: Id,
    /// Those asked before this account on whose agreement it went by.
    relied: RefCell<Vec<Id>>,
    /// What some of them left here for this plan, and where.
    word: Option<(Vec<u8>, OpenWord)>,
}
const APPROVAL: &str = "chronolog-ledger/account/approval/v1";
record! { Approval { plan: Id = "plan" as "The plan that they agree to", } }

impl<'a> Voices<'a> {
    /// Whoever asks says where the word lies. To look through all that lie there would let one member keep the others from everything.
    fn new(q: &'a Question, mine: &'a Mine, state: &State, word: Option<Id>) -> Self {
        // After its time nobody's word holds any more, whatever time the plan itself names
        let holds = |w: &OpenWord| word_holds(q.at_ms, w.until_ms, decode::<OpenBody>(&w.body).is_ok_and(|b| b.id() == q.plan));
        let word = word.map(|id| word_key(&id)).and_then(|key| Some((state.get::<OpenWord>(&key).ok()??, key))).filter(|(w, _)| holds(w)).map(|(w, key)| (key, w));
        Self { q, mine, approval: statement_type(APPROVAL), relied: RefCell::new(Vec::new()), word }
    }
    fn direct(&self, who: &Id) -> bool {
        let q = self.q;
        let approves = |payload: &[u8]| decode::<Approval>(payload).is_ok_and(|a| a.plan == q.plan);
        direct_voice(
            self.mine.signers.contains(who),
            q.statements.iter().any(|s| s.core.type_id == self.approval && s.core.signers.contains(who) && approves(&s.core.payload)),
            self.word.iter().any(|(_, w)| w.said.contains(who)),
            q.gives.iter().any(|g| matches!(q.from.get(g.from as usize), Some(Source::Account { owner, resource_id }) if resource_id == who && self.mine.signers.contains(owner))),
        )
    }
    fn asked(&self, who: &Id) -> bool {
        self.q.asked_before(&self.mine.me, who)
    }
    fn rely(&self, who: &Id) {
        let mut relied = self.relied.borrow_mut();
        if let Err(at) = relied.binary_search(who) {
            relied.insert(at, *who);
        }
    }
    fn by(&self, who: &Id) -> bool {
        self.direct(who) || self.asked(who) && {
            self.rely(who);
            true
        }
    }
    fn group_direct(&self, g: &Group) -> bool {
        let weights: Vec<u64> = g.members.iter().map(|m| m.weight).collect();
        let direct: Vec<bool> = g.members.iter().map(|m| self.direct(&m.who)).collect();
        decided(&weights, &direct, g.threshold)
    }
    fn helpers_direct(&self, r: &Rules) -> bool {
        r.helpers.as_ref().is_some_and(|g| self.group_direct(g))
    }
    fn group(&self, g: &Group) -> bool {
        let weights: Vec<u64> = g.members.iter().map(|m| m.weight).collect();
        let direct: Vec<bool> = g.members.iter().map(|m| self.direct(&m.who)).collect();
        let said: Vec<bool> = g.members.iter().zip(&direct).map(|(m, &d)| d || self.asked(&m.who)).collect();
        match decide_group(&weights, &direct, &said, g.threshold) {
            1 => true,
            2 => {
                for (m, (&d, &s)) in g.members.iter().zip(direct.iter().zip(&said)) {
                    if !d && s {
                        self.rely(&m.who);
                    }
                }
                true
            }
            _ => false,
        }
    }
    fn helpers(&self, r: &Rules) -> bool {
        r.helpers.as_ref().is_some_and(|g| self.group(g))
    }
}

fn sane(g: &Group) -> bool {
    let weights: Vec<u64> = g.members.iter().map(|m| m.weight).collect();
    (1..=MAX_MEMBERS).contains(&g.members.len())
        && weights.iter().all(|w| *w > 0)
        && g.members.iter().enumerate().all(|(i, m)| !g.members[..i].iter().any(|n| n.who == m.who))
        && decided(&weights, &vec![true; weights.len()], g.threshold)
}
fn checked(r: Rules) -> Result<Rules, No> {
    if sane(&r.own) && r.helpers.as_ref().is_none_or(sane) { Ok(r) } else { Err(MALFORMED) }
}
fn low(n: &Option<Amount>) -> Result<u128, No> {
    n.map_or(Ok(u128::MAX), |n| if n.is_u128() { Ok(n.low()) } else { Err(MALFORMED) })
}
fn limit(t: &Terms) -> Result<Limit, No> {
    let (each, period_ms) = t.period.as_ref().map_or((None, 0), |p| (Some(p.amount), p.ms));
    Ok(Limit { total: low(&t.total)?, once: low(&t.once)?, each: low(&each)?, period_ms })
}

struct Account<'a> {
    q: &'a Question,
    said: Voices<'a>,
    state: &'a mut State,
    out: Word,
}
impl Account<'_> {
    fn need(&self, ok: bool) -> Result<(), No> {
        if ok { Ok(()) } else { Err(NOT_DECIDED) }
    }
    fn give(&mut self, id: &Id, terms: Terms, from: Option<From>) -> Result<(), No> {
        let key = right_key(id);
        if self.state.has(&key) {
            return Err(THERE_ALREADY);
        }
        limit(&terms)?;
        if terms.depth as usize >= MAX_LINE || terms.period.as_ref().is_some_and(|p| p.ms == 0) {
            return Err(MALFORMED);
        }
        let taken = Taken { all: Amount::ZERO, latest: Amount::ZERO, period: 0 };
        self.state.set(&key, &Right { tx: self.q.tx, from, taken, terms })
    }
    fn end(&mut self, id: &Id) -> Result<(), No> {
        let key = right_key(id);
        if !self.state.has(&key) {
            return Err(NO_RIGHT);
        }
        self.state.drop(&key);
        Ok(())
    }
    fn keep(&mut self, notes: Vec<Note>) -> Result<(), No> {
        for n in notes {
            if !n.key.starts_with(b"note/") {
                return Err(MALFORMED);
            }
            match n.value {
                Some(value) => self.state.set_bytes(&n.key, &value)?,
                None => self.state.drop(&n.key),
            }
        }
        Ok(())
    }
    fn line(&self, id: &Id) -> Result<Vec<(Vec<u8>, Id, Right)>, No> {
        let (mut line, mut next): (Vec<(Vec<u8>, Id, Right)>, _) = (Vec::new(), Some((*id, None)));
        while let Some((id, tx)) = next {
            let key = right_key(&id);
            let right = self.state.get::<Right>(&key)?.filter(|r| tx.is_none_or(|tx| r.tx == tx)).ok_or(NO_RIGHT)?;
            if line.len() == MAX_LINE {
                return Err(MALFORMED);
            }
            next = right.from.as_ref().map(|f| (f.id, Some(f.tx)));
            line.push((key, id, right));
        }
        Ok(line)
    }
    /// Whether a give reserves what it gives, as `h` allows: it goes into an account of its program that begins in this entry, ours, which only the payee takes
    /// from and nothing goes from but to them or back, at once, for no price and no longer than `h` says. So whoever lays it there chooses nothing that could
    /// keep it from them or get it anywhere else.
    fn reserves(&self, h: &Holds, payee: Option<Id>, of: &Id, g: &Give) -> bool {
        let now = self.q.at_ms;
        let ours = |t: Reserved| {
            let one = t.takers.as_deref().is_some_and(|list| list.len() == 1 && t.to == Some(list[0]));
            let window = t.until.as_ref().is_some_and(|u| reserves_window_ok(now, h.ms, matches!(u.kind, Kind::At), u.ms, t.from_ms));
            one && window && payee.is_none_or(|p| t.to == Some(p)) && t.owner == self.said.mine.me && t.of == *of && t.amount == g.amount && t.price.is_none() && t.period.is_none()
        };
        self.q.asks.iter().any(|a| {
            g.to == To::Account { owner: a.at } && a.program == h.program && a.first.as_ref().is_some_and(|f| decode::<Reserved>(&f.input).is_ok_and(ours))
        })
    }
    fn drop_words(&mut self) {
        for key in self.state.list(b"word/") {
            self.state.drop(&key);
        }
    }
    fn apply_decision(&mut self, d: DispatchDecision) -> Result<DispatchDecision, No> {
        self.need(d.allowed)?;
        if d.agrees_deal {
            self.out.agrees = Agrees::Deal {};
        }
        if d.drops_word {
            if let Some((key, _)) = &self.said.word {
                self.state.drop(key);
            }
        }
        Ok(d)
    }
    fn take(&mut self, of: &Id, id: &Id, uses: Amount, gives: Vec<Give>) -> Result<(), No> {
        let line = self.line(id)?;
        let holder_ok = line[0].2.terms.holder.is_none_or(|who| self.said.by(&who));
        let d = self.apply_decision(dispatch_wish(WishKind::Take, false, false, false, false, 0, false, holder_ok, false))?;
        let n = gives.iter().try_fold(uses, |sum, g| sum.plus(g.amount)).filter(Amount::is_u128).ok_or(TOO_MUCH)?.low();
        for (key, _, mut right) in line {
            let t = &right.terms;
            let fits = |g: &Give| {
                let is_it = self.q.from.get(g.from as usize).is_some_and(|s| match s {
                    Source::Supply { resource_id, .. } => t.mints && resource_id == of,
                    Source::Account { resource_id, .. } => !t.mints && resource_id == of,
                });
                // Just the one give goes there: a second one of the same sum would lie there for good
                let aside = t.holds.as_ref().is_some_and(|h| self.reserves(h, t.to, of, g)) && gives.iter().filter(|x| x.to == g.to).count() == 1;
                // Without `buys`, what is taken pays for nothing. What is reserved is taken in for the payee, and buys nothing by that
                let counts = may_give(t.buys, g.owed, aside, matches!(g.to, To::Supply { .. }));
                is_it && counts && (aside || t.to.is_none_or(|to| g.to == To::Account { owner: to }))
            };
            if t.of != *of || !gives.iter().all(fits) {
                return Err(NO_RIGHT);
            }
            if !right_window_active(t.from_ms, t.until_ms.is_some(), t.until_ms.unwrap_or(0), self.q.at_ms) {
                return Err(NOT_YET);
            }
            let used = Used { all: right.taken.all.low(), period: right.taken.period, latest: right.taken.latest.low() };
            let used = take(&limit(t)?, &used, self.q.at_ms, n).ok_or(TOO_MUCH)?;
            right.taken = Taken { all: Amount::from_u128(used.all), latest: Amount::from_u128(used.latest), period: used.period };
            self.state.set(&key, &right)?;
        }
        if d.emits_wish_gives {
            self.out.gives.extend(gives);
        }
        Ok(())
    }
}

contract::rows! { ROWS;
    RULES = "rules": Rules as "Who decides",
    CHANGE = "change": Pending as "Rules that are to come",
    right_key(id) = "right/": Right as "A right that somebody has",
    word_key(id) = "word/": OpenWord as "A plan that waits for its members",
    _(rest) = "note/": contract::Raw as "Something that the account keeps",
}
contract::program! { needs, begin, run, first: Opening, input: Wish, rows: ROWS, statements: { APPROVAL => Approval } }
fn needs(first: Option<&[u8]>, input: Option<&[u8]>) -> Needs {
    // Default base covers empty-input probes (`workOf` for the Lean apps) as well as worst-case
    // single-operation wishes: an 18 KiB `OpenWord` read/rewrite (`Unsay`, `Act { word: Some(_) }`
    // with 1 end/note), an 8-deep right chain (`Take`/`Pass`/`End`), and any number of `rights`
    // (each `NewRight` is >= 165 B in `input`, already self-funding its `has`+`set` cost).
    const BASE: u64 = 1_400;
    let open = first
        .and_then(|b| decode::<Opening>(b).ok())
        .map_or(0, |o| 140 * o.notes.len().saturating_sub(1) as u64);
    let wish = match input.map(decode::<Wish>) {
        Some(Ok(Wish::Change { ends, .. })) => 3_500 + 140 * ends.len() as u64,
        Some(Ok(Wish::Finish {})) => 3_500,
        Some(Ok(Wish::Act { ends, notes, .. })) => {
            BASE + 140 * (ends.len() + notes.len()).saturating_sub(1) as u64
        }
        _ => BASE,
    };
    Needs::of(open + wish, first, input)
}
fn begin(Opening { notes, rules, rights }: Opening, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let mut a = Account { q, said: Voices::new(q, mine, state, None), state, out: yes() };
    a.state.set(RULES, &checked(rules)?)?;
    for r in rights {
        a.give(&r.id, r.terms, None)?;
    }
    a.keep(notes)?;
    Ok(a.out)
}
pub fn run(wish: Wish, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let word = match &wish {
        Wish::Act { word, .. } | Wish::Change { word, .. } => *word,
        _ => None,
    };
    let said = Voices::new(q, mine, state, word);
    let mut a = Account { q, said, state, out: yes() };
    match wish {
        Wish::Take { of, uses, gives, right } => a.take(&of, &right, uses, gives)?,
        Wish::Pass { of: from, right } => {
            let line = a.line(&from)?;
            let (_, id, parent) = &line[0];
            let holder_ok = parent.terms.holder.is_some_and(|who| a.said.by(&who));
            a.apply_decision(dispatch_wish(WishKind::Pass, false, false, false, false, 0, false, holder_ok, false))?;
            if line.iter().any(|(_, _, r)| !right_window_active(0, r.terms.until_ms.is_some(), r.terms.until_ms.unwrap_or(0), a.q.at_ms)) {
                return Err(NOT_YET);
            }
            let (t, p) = (&right.terms, &parent.terms);
            if t.of != p.of || t.mints != p.mints || !pass_allowed(p.buys, t.buys, p.depth, t.depth) || line.len() >= MAX_LINE {
                return Err(NO_RIGHT);
            }
            let from = Some(From { id: *id, tx: parent.tx });
            a.give(&right.id, right.terms, from)?;
        }
        Wish::End { by, id } => {
            let line = a.line(&id)?;
            let above = line.iter().skip(1).find(|(_, id, _)| *id == by).ok_or(NO_RIGHT)?;
            let holder_ok = above.2.terms.holder.is_some_and(|who| a.said.by(&who));
            a.apply_decision(dispatch_wish(WishKind::End, false, false, false, false, 0, false, holder_ok, false))?;
            a.end(&id)?;
        }
        wish => decide(&mut a, wish)?,
    }
    a.out.relies = a.said.relied.take();
    Ok(a.out)
}

fn everybody(r: &Rules) -> Vec<Id> {
    let mut all: Vec<Id> = r.own.members.iter().map(|m| m.who).collect();
    for m in r.helpers.iter().flat_map(|g| &g.members) {
        if !all.contains(&m.who) {
            all.push(m.who);
        }
    }
    all
}

/// Check whether `own` or `helpers` decided via the proved `dispatch_wish` gate, preferring direct signers
/// so an earlier-asked contract member returning `Agrees::No` cannot poison a directly-signed helper (or owner) call.
fn own_or_helpers(a: &mut Account, rules: &Rules, kind: WishKind) -> Result<(), No> {
    let own_direct = a.said.group_direct(&rules.own);
    let helpers_direct = a.said.helpers_direct(rules);
    let own_ok = own_direct || (!helpers_direct && a.said.group(&rules.own));
    let helpers_ok = helpers_direct || (!own_ok && a.said.helpers(rules));
    a.apply_decision(dispatch_wish(kind, own_direct, own_ok, helpers_direct, helpers_ok, rules.wait_ms, false, false, false))?;
    Ok(())
}

fn decide(a: &mut Account, wish: Wish) -> Result<(), No> {
    let rules = a.state.get::<Rules>(RULES)?.ok_or(MALFORMED)?;
    // Only the account's own members decide for it in the rest of the deal; recovery helpers can only propose/stop changes (and co-sign immediate changes).
    // Evaluate `own` lazily per wish so wishes that don't require `own` (Finish, Say, Unsay, helper Propose/Stop) are never poisoned by an earlier-asked contract member.
    match wish {
        Wish::Say { plan: body, word, until_ms } => {
            let own_direct = a.said.group_direct(&rules.own);
            let key = word_key(&word);
            let there = a.state.get::<OpenWord>(&key)?;
            if until_ms <= a.q.at_ms || body.len() > MAX_PLAN || decode::<OpenBody>(&body).is_err() {
                return Err(MALFORMED);
            }
            let mut w = there.unwrap_or(OpenWord { body: body.clone(), said: vec![], until_ms });
            if w.body != body || w.until_ms != until_ms {
                return Err(THERE_ALREADY);
            }
            let all = everybody(&rules);
            w.said.retain(|who| all.contains(who));
            let mut new: Vec<Id> = all.iter().filter(|who| !w.said.contains(who) && a.said.direct(who)).copied().collect();
            if new.is_empty() {
                new = all.iter().filter(|who| !w.said.contains(who) && a.said.asked(who)).copied().collect();
                for who in &new {
                    a.said.rely(who);
                }
            }
            a.apply_decision(dispatch_wish(WishKind::Say, own_direct, false, false, false, rules.wait_ms, false, false, !new.is_empty()))?;
            w.said.extend(new);
            a.state.set(&key, &w)
        }
        Wish::Unsay { word } => {
            let own_direct = a.said.group_direct(&rules.own);
            let key = word_key(&word);
            let mut w = a.state.get::<OpenWord>(&key)?.ok_or(MALFORMED)?;
            let all = everybody(&rules);
            let mut theirs: Vec<Id> = all.iter().filter(|who| a.said.direct(who)).copied().collect();
            let over = w.until_ms <= a.q.at_ms;
            let direct_works = w.said.iter().any(|who| theirs.contains(who)) || over && !theirs.is_empty();
            if !direct_works {
                let asked: Vec<Id> = all.iter().filter(|who| !theirs.contains(who) && a.said.asked(who)).copied().collect();
                for who in &asked {
                    if w.said.contains(who) || over {
                        a.said.rely(who);
                    }
                }
                theirs.extend(asked);
            }
            let before = w.said.len();
            w.said.retain(|who| !theirs.contains(who));
            let ok = w.said.len() < before || over && !theirs.is_empty();
            a.apply_decision(dispatch_wish(WishKind::Unsay, own_direct, false, false, false, rules.wait_ms, false, false, ok))?;
            if over || w.said.is_empty() {
                a.state.drop(&key);
            } else {
                a.state.set(&key, &w)?;
            }
            Ok(())
        }
        Wish::Act { ends, gives, notes, wants, rights, .. } => {
            let own_ok = a.said.group(&rules.own);
            let d = a.apply_decision(dispatch_wish(WishKind::Act, own_ok, own_ok, false, false, rules.wait_ms, false, false, false))?;
            for id in ends {
                a.end(&id)?;
            }
            for r in rights {
                a.give(&r.id, r.terms, None)?;
            }
            if d.emits_wish_gives {
                a.out.gives = gives;
            }
            a.out.wants = wants;
            a.keep(notes)
        }
        Wish::Join { members } => {
            let own_ok = a.said.group(&rules.own);
            a.apply_decision(dispatch_wish(WishKind::Join, own_ok, own_ok, false, false, rules.wait_ms, false, false, false))?;
            let mut rules = rules;
            rules.own.members.extend(members);
            a.state.set(RULES, &checked(rules)?)
        }
        Wish::Change { ends, rules: next, .. } => {
            let own_ok = a.said.group(&rules.own);
            let helpers_ok = own_ok && rules.wait_ms > 0 && a.said.helpers(&rules);
            let d = a.apply_decision(dispatch_wish(WishKind::Change, own_ok, own_ok, false, helpers_ok, rules.wait_ms, false, false, false))?;
            for id in ends {
                a.end(&id)?;
            }
            a.state.set(RULES, &checked(next)?)?;
            a.state.drop(CHANGE);
            if d.drops_all_words {
                a.drop_words();
            }
            Ok(())
        }
        Wish::Propose { rules: next } => {
            own_or_helpers(a, &rules, WishKind::Propose)?;
            let ready_at_ms = a.q.at_ms.checked_add(rules.wait_ms).ok_or(MALFORMED)?;
            a.state.set(CHANGE, &Pending { rules: checked(next)?, ready_at_ms })
        }
        Wish::Stop {} => {
            own_or_helpers(a, &rules, WishKind::Stop)?;
            a.state.drop(CHANGE);
            Ok(())
        }
        Wish::Finish {} => {
            let own_direct = a.said.group_direct(&rules.own);
            let pending = a.state.get::<Pending>(CHANGE)?;
            let next = pending.filter(|p| p.ready_at_ms <= a.q.at_ms);
            let ready = next.is_some();
            if !ready {
                return Err(NOT_YET);
            }
            let d = a.apply_decision(dispatch_wish(WishKind::Finish, own_direct, false, false, false, rules.wait_ms, ready, false, false))?;
            a.state.set(RULES, &next.unwrap().rules)?;
            a.state.drop(CHANGE);
            if d.drops_all_words {
                a.drop_words();
            }
            Ok(())
        }
        _ => Err(MALFORMED),
    }
}
