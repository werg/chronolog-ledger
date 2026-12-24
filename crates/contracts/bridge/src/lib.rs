//! An asset of one ledger used on another. At home a `vault` keeps what people deposit; away a `claims` lets as much of a claim go, and takes it back when
//! somebody leaves. Each writes what happened into a row of its state, and the other goes by that row once it is shown with a proof. Anybody may carry it:
//! it pays only whom it names, once.
use contract::{choice, decode, record, Amount, DomainId, Id, ImportedRow, No, Question, ShownImport, MALFORMED, NOT_NAMED};
use std::rc::Rc;

/// No state that counts here.
pub const NOT_KNOWN: No = No(3);
pub const NOT_OPEN: No = No(4);
pub const NOT_CLOSED: No = No(5);
pub const TOO_MUCH: No = No(6);
pub const NOT_YOURS: No = No(7);
/// Another row than the one it takes.
pub const OTHER_ROW: No = No(8);

record! { #[derive(Copy)] Shown { root: Id = "root", through_ms: u64 = "throughMs", } }
choice! {
    /// Whose word for the state of another ledger is taken.
    Word {
        /// A committee's. `since`: the last state of the one before. `keeper`: the account over there that says who signs next, under `COMMITTEE`.
        Signed = "signed" { since: Option<Shown> = "since", trust: Id = "trust", keeper: Option<Id> = "keeper" },
        /// That of a thing on this ledger, which says under `STANDS` which state stands.
        Thing = "thing" { thing: Id = "thing" },
    }
}
record! { Peer { by: Word = "by", log: Id = "log", domain: DomainId = "domain", } }
pub const COMMITTEE: &[u8] = b"note/committee";
pub const STANDS: &[u8] = b"stands";
record! {
    /// Who signs from now on. The number makes each say something new, so that one can come back.
    Next { number: u64 = "number", committee: Id = "committee", }
}

/// The two rows that go across: what was brought into a vault, and what is to be paid out of it.
pub const IN: &[u8] = b"in/";
pub const OUT: &[u8] = b"out/";
record! { Deposit { to: Id = "to", back: Id = "back", amount: Amount = "amount", } }
record! { Exit { to: Id = "to", amount: Amount = "amount", } }
pub fn row_of(kind: &[u8], name: &Id) -> Vec<u8> {
    [kind, name].concat()
}

/// The one import that is for this thing.
pub fn shown(q: &Question) -> Result<&ShownImport, No> {
    let mut mine = q.imports.iter().filter(|x| x.by == q.me);
    mine.next().filter(|_| mine.next().is_none()).ok_or(NOT_NAMED)
}
/// What stands in a row of this kind of that thing.
pub fn said<'a>(x: &'a ShownImport, by: &Id, kind: &[u8]) -> Result<&'a Rc<[u8]>, No> {
    match &x.row {
        ImportedRow::State { thing, value, key } if thing == by && key.starts_with(kind) => Ok(value),
        _ => Err(OTHER_ROW),
    }
}
impl Peer {
    /// The state it is from, if it is from that ledger. Its root says all that is in it.
    pub fn from(&self, x: &ShownImport) -> Result<Shown, No> {
        let there = x.log_id == self.log && x.domain_id == self.domain;
        there.then_some(Shown { root: x.root, through_ms: x.through_ms }).ok_or(NOT_KNOWN)
    }
    /// The same, if that state counts.
    pub fn sees(&self, q: &Question, x: &ShownImport) -> Result<Shown, No> {
        let s = self.from(x)?;
        let counts = match &self.by {
            Word::Signed { since, trust, .. } => passage::counts(since.map(|b| b.through_ms), s.through_ms, *since == Some(s), x.committee == *trust),
            Word::Thing { thing } => {
                let row = q.state.iter().find(|r| r.at == Some(*thing) && *r.key == *STANDS).ok_or(NOT_NAMED)?;
                row.value.as_ref().is_some_and(|v| decode::<Shown>(v).ok() == Some(s))
            }
        };
        counts.then_some(s).ok_or(NOT_KNOWN)
    }
    /// The committee it believes says who signs next. From then on that one counts, and of its own word this state alone.
    pub fn follow(&mut self, q: &Question, x: &ShownImport) -> Result<Shown, No> {
        let s = self.sees(q, x)?;
        let Word::Signed { since, trust, keeper: Some(keeper) } = &mut self.by else { return Err(OTHER_ROW) };
        let next: Next = decode(said(x, keeper, COMMITTEE)?).map_err(|_| MALFORMED)?;
        if next.committee == *trust {
            return Err(OTHER_ROW);
        }
        (*since, *trust) = (Some(s), next.committee);
        Ok(s)
    }
}
