//! An account about which several decide: a joint account, a board, an office, or one person with several devices. Its members do anything in its name. They
//! give others rights to take from it within limits. And they change who they are, at once or only after a time in which it can be stopped.
//!
//! Who has decided, and how much a right still allows, is counted by `rights`, about which the laws are proved.
use contract::account::{agrees, From, Group, Note, OpenWord, Pending, Right, Rules, Taken, Terms, Wish};
use contract::{asset_principal, decode, prefixed, record, statement_type, Amount, Gives, Goes, Id, Look, No, Puts, Question, Yes, MALFORMED};
use rights::{decided, take, Limit, Used};

const NOT_DECIDED: No = No(3);
const NOT_YET: No = No(4);
const TOO_MUCH: No = No(5);
const NO_RIGHT: No = No(6);
const THERE_ALREADY: No = No(7);

pub const MAX_MEMBERS: usize = 32;
/// How long a plan can be that waits for others: a row of state holds 4,096 bytes, and what everybody said is in it too.
pub const MAX_PLAN: usize = 1_536;
/// How long a line of rights can be, from the first to the one that is used.
pub const MAX_LINE: usize = 8;

fn right_key(id: &Id) -> Vec<u8> {
    [b"right/", &id[..]].concat()
}

fn word_key(id: &Id) -> Vec<u8> {
    [b"word/", &id[..]].concat()
}

/// Whether somebody has a say in this entry: they signed it, or a statement that approves of just this plan, or they said so to the account before.
struct Said<'a> {
    q: &'a Question,
    approval: Id,
    /// The accounts of this program that are asked before this one, and whose members agree. Only those before, so that two can't each go by the other.
    accounts: Vec<Id>,
    /// The words that were left here for this plan, by their places.
    words: Vec<(u32, OpenWord)>,
}
record! { Approval { plan: Id = "plan", } }
impl<'a> Said<'a> {
    fn new(q: &'a Question) -> Self {
        let here = q.asks.iter().position(|a| a.thing == q.me).unwrap_or(0);
        let accounts = q.asks[..here].iter().filter(|a| a.program == q.asks[here].program && agrees(&a.input)).map(|a| a.thing).collect();
        let left = q.state.iter().enumerate().filter(|(_, s)| s.at.is_none() && s.key.starts_with(b"word/"));
        let words = left.filter_map(|(at, s)| Some((at as u32, decode::<OpenWord>(s.value.as_ref()?).ok()?)));
        // After its time nobody's word holds any more, whatever time the plan itself names
        let words = words.filter(|(_, w)| q.at_ms < w.until_ms && prefixed("chronolog-ledger/plan/v1", &w.body) == q.plan).collect();
        Self { q, approval: statement_type("chronolog-ledger/account/approval/v1"), accounts, words }
    }
    fn by(&self, who: &Id) -> bool {
        let q = self.q;
        let approves = |payload: &[u8]| decode::<Approval>(payload).is_ok_and(|a| a.plan == q.plan);
        q.signers.contains(who)
            || q.statements.iter().any(|s| s.core.type_id == self.approval && s.core.signers.contains(who) && approves(&s.core.payload))
            || self.accounts.contains(who)
            || self.words.iter().any(|(_, w)| w.said.contains(who))
            || q.takes.iter().any(|t| q.rows.get(t.row as usize).is_some_and(|r| r.resource_id == *who && r.owner == t.by && r.laid.is_none()))
    }
    fn group(&self, g: &Group) -> bool {
        let (weights, said): (Vec<u64>, Vec<bool>) = g.members.iter().map(|m| (m.weight, self.by(&m.who))).unzip();
        decided(&weights, &said, g.threshold)
    }
    fn helpers(&self, r: &Rules) -> bool {
        r.helpers.as_ref().is_some_and(|g| self.group(g))
    }
}

/// Nobody twice, everybody with a weight, and a threshold that they can reach.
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

/// The account in an entry, with what it says so far.
struct Account<'a> {
    q: &'a Question,
    said: Said<'a>,
    yes: Yes,
}
impl Account<'_> {
    fn need(&self, ok: bool) -> Result<(), No> {
        if ok { Ok(()) } else { Err(NOT_DECIDED) }
    }
    fn give(&mut self, id: &Id, terms: Terms, from: Option<From>, agreed: bool) -> Result<(), No> {
        let (at, there) = self.q.own::<Right>(&right_key(id))?;
        if there.is_some() {
            return Err(THERE_ALREADY);
        }
        limit(&terms)?;
        if terms.depth as usize >= MAX_LINE || terms.period.as_ref().is_some_and(|p| p.ms == 0) {
            return Err(MALFORMED);
        }
        let taken = Taken { all: Amount::ZERO, latest: Amount::ZERO, period: 0 };
        self.yes.put(at, &Right { tx: self.q.tx, from, taken, terms, agreed });
        Ok(())
    }
    fn end(&mut self, id: &Id) -> Result<(), No> {
        let (at, there) = self.q.own::<Right>(&right_key(id))?;
        there.ok_or(NO_RIGHT)?;
        self.yes.drop(at);
        Ok(())
    }
    fn keep(&mut self, notes: Vec<Note>) -> Result<(), No> {
        for n in notes {
            if !n.key.starts_with(b"note/") {
                return Err(MALFORMED);
            }
            let at = self.q.place(&n.key)?;
            match n.value {
                Some(value) => self.yes.put_bytes(at, value),
                None => self.yes.drop(at),
            }
        }
        Ok(())
    }
    /// A right with all that it comes from, the nearest first, each with its place. One that ended has ended all that came from it.
    fn line(&self, id: &Id) -> Result<Vec<(u32, Id, Right)>, No> {
        let (mut line, mut next): (Vec<(u32, Id, Right)>, _) = (Vec::new(), Some((*id, None)));
        while let Some((id, tx)) = next {
            let (at, right) = self.q.own::<Right>(&right_key(&id))?;
            let right = right.filter(|r| tx.is_none_or(|tx| r.tx == tx)).ok_or(NO_RIGHT)?;
            if line.len() == MAX_LINE {
                return Err(MALFORMED);
            }
            next = right.from.as_ref().map(|f| (f.id, Some(f.tx)));
            line.push((at, id, right));
        }
        Ok(line)
    }
    /// The holder takes. It has to be right by all that it comes from, and counts for them too.
    fn take(&mut self, of: &Id, id: &Id, uses: Amount, gives: Vec<Gives>) -> Result<(), No> {
        let line = self.line(id)?;
        self.need(line[0].2.terms.holder.is_none_or(|who| self.said.by(&who)))?;
        let n = gives.iter().try_fold(uses, |sum, g| sum.plus(g.amount)).filter(Amount::is_u128).ok_or(TOO_MUCH)?.low();
        for (at, _, mut right) in line {
            let t = &right.terms;
            let fits = |g: &Gives| {
                let row = self.q.rows.get(g.row as usize);
                let is_it = row.is_some_and(|r| if t.mints { r.owner == asset_principal(of) } else { r.resource_id == *of && r.owner != asset_principal(of) });
                is_it && g.laid.is_none() && t.to.is_none_or(|to| g.to == Goes::One { id: to })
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
            self.yes.put(at, &right);
        }
        self.yes.takes.extend(gives);
        Ok(())
    }
}

contract::program!(answer);
pub fn answer(q: &Question) -> Result<Yes, No> {
    let wish: Wish = decode(q.input()).map_err(|_| MALFORMED)?;
    let mut a = Account { q, said: Said::new(q), yes: Yes::default() };
    match wish {
        Wish::Take { of, uses, gives, right } => a.take(&of, &right, uses, gives)?,
        Wish::Pass { of: from, right } => {
            let line = a.line(&from)?;
            let (_, id, parent) = &line[0];
            a.need(parent.terms.holder.is_some_and(|who| a.said.by(&who)))?;
            let (t, p) = (&right.terms, &parent.terms);
            if t.of != p.of || t.mints != p.mints || t.depth >= p.depth || line.len() >= MAX_LINE {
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
    // In the order of their places, as an answer has to have them
    a.yes.state.sort_by_key(|p| p.at);
    Ok(a.yes)
}
/// Members and helpers, each once.
fn everybody(r: &Rules) -> Vec<Id> {
    let mut all: Vec<Id> = r.own.members.iter().map(|m| m.who).collect();
    for m in r.helpers.iter().flat_map(|g| &g.members) {
        if !all.contains(&m.who) {
            all.push(m.who);
        }
    }
    all
}
/// What takes the word of the members, or of the helpers.
fn decide(a: &mut Account, wish: Wish) -> Result<(), No> {
    let (at, there) = a.q.own::<Rules>(b"rules")?;
    let rules = match (wish, there) {
        (Wish::Begin { notes, rules, rights }, None) => {
            let rules = checked(rules)?;
            let agreed = a.said.group(&rules.own);
            a.yes.put(at, &rules);
            for r in rights {
                a.give(&r.id, r.terms, None, agreed)?;
            }
            return a.keep(notes);
        }
        (Wish::Begin { .. }, Some(_)) => return Err(THERE_ALREADY),
        (_, None) => return Err(MALFORMED),
        (wish, Some(rules)) => (wish, rules),
    };
    let (wish, rules) = rules;
    let (own, helpers) = (a.said.group(&rules.own), a.said.helpers(&rules));
    // What they decide happens once, whoever of them enters it
    a.yes.once = own || helpers;
    // The plan goes in, so nothing is left to agree to
    if own || helpers {
        a.yes.state.extend(a.said.words.iter().map(|(at, _)| Puts { at: *at, value: None }));
    }
    match wish {
        Wish::Say { plan: body, word, until_ms } => {
            let (at, there) = a.q.own::<OpenWord>(&word_key(&word))?;
            if until_ms <= a.q.at_ms || body.len() > MAX_PLAN {
                return Err(MALFORMED);
            }
            let mut w = there.unwrap_or(OpenWord { body: body.clone(), said: vec![], until_ms });
            // Under the same name there can't be another plan than the one they looked at
            if w.body != body || w.until_ms != until_ms {
                return Err(THERE_ALREADY);
            }
            let all = everybody(&rules);
            // Of those who left since nothing is kept
            w.said.retain(|who| all.contains(who));
            let new: Vec<Id> = all.iter().filter(|who| a.said.by(who) && !w.said.contains(who)).copied().collect();
            a.need(!new.is_empty())?;
            w.said.extend(new);
            a.yes.put(at, &w);
            Ok(())
        }
        Wish::Unsay { word } => {
            let (at, there) = a.q.own::<OpenWord>(&word_key(&word))?;
            let mut w = there.ok_or(MALFORMED)?;
            let theirs: Vec<Id> = everybody(&rules).into_iter().filter(|who| a.said.by(who)).collect();
            let (before, over) = (w.said.len(), w.until_ms <= a.q.at_ms);
            w.said.retain(|who| !theirs.contains(who));
            a.need(w.said.len() < before || over && !theirs.is_empty())?;
            if over || w.said.is_empty() {
                a.yes.drop(at);
            } else {
                a.yes.put(at, &w);
            }
            Ok(())
        }
        Wish::Act { ends, gives, notes, wants, rights } => {
            a.need(own)?;
            for id in ends {
                a.end(&id)?;
            }
            for r in rights {
                a.give(&r.id, r.terms, None, true)?;
            }
            a.yes.takes = gives;
            a.yes.wants = wants;
            a.keep(notes)
        }
        Wish::Join { members } => {
            a.need(own)?;
            let mut rules = rules;
            rules.own.members.extend(members);
            a.yes.put(at, &checked(rules)?);
            Ok(())
        }
        Wish::Change { ends, rules: next, becomes } => {
            a.need(own && (rules.wait_ms == 0 || helpers))?;
            for id in ends {
                a.end(&id)?;
            }
            a.yes.put(at, &checked(next)?);
            a.yes.becomes = becomes;
            // What was under way was a change of other rules
            let change = a.q.place(b"change")?;
            a.yes.drop(change);
            Ok(())
        }
        Wish::Propose { rules: next } => {
            a.need(own || helpers)?;
            let ready_at_ms = a.q.at_ms.checked_add(rules.wait_ms).ok_or(MALFORMED)?;
            let change = a.q.place(b"change")?;
            a.yes.put(change, &Pending { rules: checked(next)?, ready_at_ms });
            Ok(())
        }
        Wish::Stop {} => {
            a.need(own || helpers)?;
            let change = a.q.place(b"change")?;
            a.yes.drop(change);
            Ok(())
        }
        Wish::Finish {} => {
            let (change, pending) = a.q.own::<Pending>(b"change")?;
            let next = pending.filter(|p| p.ready_at_ms <= a.q.at_ms).ok_or(NOT_YET)?;
            a.yes.put(at, &next.rules);
            a.yes.drop(change);
            Ok(())
        }
        _ => Err(MALFORMED),
    }
}
