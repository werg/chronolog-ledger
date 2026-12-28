//! An account about which several decide: a joint account, a board, an office, or one person with several devices.
//! Who has decided, and how much a right still allows, is counted by `rights`, about which the laws are proved.
use contract::account::{From, Group, Note, OpenBody, OpenWord, Pending, Right, Rules, Taken, Terms, Wish};
use contract::{asset_principal, decode, record, statement_type, yes, Agrees, Amount, Gives, Goes, Id, Mine, Needs, No, Question, State, Word, MALFORMED};
use rights::{decided, take, Limit, Used};
use std::cell::RefCell;

const NOT_DECIDED: No = No(3);
const NOT_YET: No = No(4);
const TOO_MUCH: No = No(5);
const NO_RIGHT: No = No(6);
const THERE_ALREADY: No = No(7);

pub const MAX_MEMBERS: usize = 32;
pub const MAX_PLAN: usize = 1_536;
pub const MAX_LINE: usize = 8;

fn right_key(id: &Id) -> Vec<u8> {
    [b"right/", &id[..]].concat()
}
fn word_key(id: &Id) -> Vec<u8> {
    [b"word/", &id[..]].concat()
}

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
record! { Approval { plan: Id = "plan", } }

impl<'a> Voices<'a> {
    /// Whoever asks says where the word lies. To look through all that lie there would let one member keep the others from everything.
    fn new(q: &'a Question, mine: &'a Mine, state: &State, word: Option<Id>) -> Self {
        // After its time nobody's word holds any more, whatever time the plan itself names
        let holds = |w: &OpenWord| q.at_ms < w.until_ms && decode::<OpenBody>(&w.body).is_ok_and(|b| b.id() == q.plan);
        let word = word.map(|id| word_key(&id)).and_then(|key| Some((state.get::<OpenWord>(&key).ok()??, key))).filter(|(w, _)| holds(w)).map(|(w, key)| (key, w));
        Self { q, mine, approval: statement_type("chronolog-ledger/account/approval/v1"), relied: RefCell::new(Vec::new()), word }
    }
    fn by(&self, who: &Id) -> bool {
        let q = self.q;
        let approves = |payload: &[u8]| decode::<Approval>(payload).is_ok_and(|a| a.plan == q.plan);
        self.mine.signers.contains(who)
            || q.statements.iter().any(|s| s.core.type_id == self.approval && s.core.signers.contains(who) && approves(&s.core.payload))
            || self.word.iter().any(|(_, w)| w.said.contains(who))
            || q.takes.iter().any(|t| q.rows.get(t.row as usize).is_some_and(|r| r.resource_id == *who && r.owner == t.by && r.laid.is_none()))
            || q.asked_before(&self.mine.me, who) && {
                let mut relied = self.relied.borrow_mut();
                if let Err(at) = relied.binary_search(who) {
                    relied.insert(at, *who);
                }
                true
            }
    }
    fn group(&self, g: &Group) -> bool {
        let (weights, said): (Vec<u64>, Vec<bool>) = g.members.iter().map(|m| (m.weight, self.by(&m.who))).unzip();
        decided(&weights, &said, g.threshold)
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
    fn give(&mut self, id: &Id, terms: Terms, from: Option<From>, agreed: bool) -> Result<(), No> {
        let key = right_key(id);
        if self.state.has(&key) {
            return Err(THERE_ALREADY);
        }
        limit(&terms)?;
        if terms.depth as usize >= MAX_LINE || terms.period.as_ref().is_some_and(|p| p.ms == 0) {
            return Err(MALFORMED);
        }
        let taken = Taken { all: Amount::ZERO, latest: Amount::ZERO, period: 0 };
        self.state.set(&key, &Right { tx: self.q.tx, from, taken, terms, agreed })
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
    fn take(&mut self, of: &Id, id: &Id, uses: Amount, gives: Vec<Gives>) -> Result<(), No> {
        let line = self.line(id)?;
        self.need(line[0].2.terms.holder.is_none_or(|who| self.said.by(&who)))?;
        let n = gives.iter().try_fold(uses, |sum, g| sum.plus(g.amount)).filter(Amount::is_u128).ok_or(TOO_MUCH)?.low();
        for (key, _, mut right) in line {
            let t = &right.terms;
            let fits = |g: &Gives| {
                let row = self.q.rows.get(g.row as usize);
                let is_it = row.is_some_and(|r| if t.mints { r.owner == asset_principal(of) } else { r.resource_id == *of && r.owner != asset_principal(of) });
                // Without `buys`, what is taken pays for nothing
                let counts = t.buys || g.owed || matches!(g.to, Goes::Supply { .. });
                is_it && counts && g.laid.is_none() && t.to.is_none_or(|to| g.to == Goes::One { id: to })
            };
            if t.of != *of || !gives.iter().all(fits) {
                return Err(NO_RIGHT);
            }
            if self.q.at_ms < t.from_ms || t.until_ms.is_some_and(|end| end <= self.q.at_ms) {
                return Err(NOT_YET);
            }
            let used = Used { all: right.taken.all.low(), period: right.taken.period, latest: right.taken.latest.low() };
            let used = take(&limit(t)?, &used, self.q.at_ms, n).ok_or(TOO_MUCH)?;
            right.taken = Taken { all: Amount::from_u128(used.all), latest: Amount::from_u128(used.latest), period: used.period };
            self.state.set(&key, &right)?;
        }
        self.out.gives.extend(gives);
        Ok(())
    }
}

contract::program!(needs, run);
fn needs(input: &[u8]) -> Needs {
    Needs::of(700, input)
}
pub fn run(q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let wish: Wish = decode(q.input(&mine.me)).map_err(|_| MALFORMED)?;
    let said = Voices::new(q, mine, state, if let Wish::Act { word, .. } = &wish { *word } else { None });
    let mut a = Account { q, said, state, out: yes() };
    match wish {
        Wish::Take { of, uses, gives, right } => a.take(&of, &right, uses, gives)?,
        Wish::Pass { of: from, right } => {
            let line = a.line(&from)?;
            let (_, id, parent) = &line[0];
            a.need(parent.terms.holder.is_some_and(|who| a.said.by(&who)))?;
            let (t, p) = (&right.terms, &parent.terms);
            if t.of != p.of || t.mints != p.mints || t.buys && !p.buys || t.depth >= p.depth || line.len() >= MAX_LINE {
                return Err(NO_RIGHT);
            }
            let (from, agreed) = (Some(From { id: *id, tx: parent.tx }), parent.agreed);
            a.give(&right.id, right.terms, from, agreed)?;
        }
        Wish::End { by, id } => {
            let line = a.line(&id)?;
            let above = line.iter().skip(1).find(|(_, id, _)| *id == by).ok_or(NO_RIGHT)?;
            a.need(above.2.terms.holder.is_some_and(|who| a.said.by(&who)))?;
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

fn decide(a: &mut Account, wish: Wish) -> Result<(), No> {
    let there = a.state.get::<Rules>(b"rules")?;
    let (wish, rules) = match (wish, there) {
        (Wish::Begin { notes, rules, rights }, None) => {
            let rules = checked(rules)?;
            let agreed = a.said.group(&rules.own);
            a.state.set(b"rules", &rules)?;
            for r in rights {
                a.give(&r.id, r.terms, None, agreed)?;
            }
            return a.keep(notes);
        }
        (Wish::Begin { .. }, Some(_)) => return Err(THERE_ALREADY),
        (_, None) => return Err(MALFORMED),
        (wish, Some(rules)) => (wish, rules),
    };
    let (own, helpers) = (a.said.group(&rules.own), a.said.helpers(&rules));
    a.out.agrees = if own || helpers { Agrees::Deal {} } else { Agrees::No {} };
    if own || helpers {
        if let Some((key, _)) = &a.said.word {
            a.state.drop(key);
        }
    }
    match wish {
        Wish::Say { plan: body, word, until_ms } => {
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
            let new: Vec<Id> = all.iter().filter(|who| a.said.by(who) && !w.said.contains(who)).copied().collect();
            a.need(!new.is_empty())?;
            w.said.extend(new);
            a.state.set(&key, &w)
        }
        Wish::Unsay { word } => {
            let key = word_key(&word);
            let mut w = a.state.get::<OpenWord>(&key)?.ok_or(MALFORMED)?;
            let theirs: Vec<Id> = everybody(&rules).into_iter().filter(|who| a.said.by(who)).collect();
            let (before, over) = (w.said.len(), w.until_ms <= a.q.at_ms);
            w.said.retain(|who| !theirs.contains(who));
            a.need(w.said.len() < before || over && !theirs.is_empty())?;
            if over || w.said.is_empty() {
                a.state.drop(&key);
            } else {
                a.state.set(&key, &w)?;
            }
            Ok(())
        }
        Wish::Act { ends, gives, notes, wants, rights, .. } => {
            a.need(own)?;
            for id in ends {
                a.end(&id)?;
            }
            for r in rights {
                a.give(&r.id, r.terms, None, true)?;
            }
            a.out.gives = gives;
            a.out.wants = wants;
            a.keep(notes)
        }
        Wish::Join { members } => {
            a.need(own)?;
            let mut rules = rules;
            rules.own.members.extend(members);
            a.state.set(b"rules", &checked(rules)?)
        }
        Wish::Change { ends, rules: next } => {
            a.need(own && (rules.wait_ms == 0 || helpers))?;
            for id in ends {
                a.end(&id)?;
            }
            a.state.set(b"rules", &checked(next)?)?;
            a.state.drop(b"change");
            Ok(())
        }
        Wish::Propose { rules: next } => {
            a.need(own || helpers)?;
            let ready_at_ms = a.q.at_ms.checked_add(rules.wait_ms).ok_or(MALFORMED)?;
            a.state.set(b"change", &Pending { rules: checked(next)?, ready_at_ms })
        }
        Wish::Stop {} => {
            a.need(own || helpers)?;
            a.state.drop(b"change");
            Ok(())
        }
        Wish::Finish {} => {
            let pending = a.state.get::<Pending>(b"change")?;
            let next = pending.filter(|p| p.ready_at_ms <= a.q.at_ms).ok_or(NOT_YET)?;
            a.state.set(b"rules", &next.rules)?;
            a.state.drop(b"change");
            Ok(())
        }
        _ => Err(MALFORMED),
    }
}
