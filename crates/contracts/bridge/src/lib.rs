//! An asset of one ledger used on another. At home a `vault` keeps what people deposit; away a `claims` lets as much of a claim go, and takes it back when
//! somebody leaves. Each writes what happened into a row of its state, and the other goes by that row once Chronolog shows it (`docs/SHOWN.md`). Anybody may carry it:
//! it pays only whom it names, once.
use contract::{choice, decode, is_state_row, parse_balance_row, record, Amount, DomainId, Id, No, Question, ShownFrom, ShownPart, NOT_NAMED};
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
        /// A Chronolog source configured on this domain (`setSource`, docs/SHOWN.md).
        /// For a vault its default rule sets `stronger: "stop"`.
        Source = "source" { name: Rc<str> = "name" },
        /// That of a thing on this ledger (such as `watch`), which says under `STANDS` which state stands.
        Thing = "thing" { thing: Id = "thing" },
    }
}
record! { Peer { by: Word = "by", log: Id = "log", domain: DomainId = "domain", } }
pub const STANDS: &[u8] = b"stands";

/// The rows that go across: what was brought into a vault (`in/`), what is to be paid out of it (`out/`),
/// and on a closed vault who already took their claim balance (`left/`).
///
/// Whoever takes such a row leaves a mark under the same name, which stays for good. So it is taken once, and once the mark is shown to whoever wrote the row, they drop it.
pub const IN: &[u8] = b"in/";
pub const OUT: &[u8] = b"out/";
pub const LEFT: &[u8] = b"left/";
record! { Deposit { to: Id = "to", back: Id = "back", amount: Amount = "amount", } }
record! { Exit { to: Id = "to", amount: Amount = "amount", } }
pub fn row_of(kind: &[u8], name: &Id) -> Vec<u8> {
    [kind, name].concat()
}

/// The single shown part that the entry brought.
pub fn shown(q: &Question) -> Result<&ShownPart, No> {
    if q.shown.len() == 1 { Ok(&q.shown[0]) } else { Err(NOT_NAMED) }
}

impl Peer {
    /// What stands in `thing`'s state row under `key` there, by what `x` shows, or `None` when it shows that nothing does.
    pub fn state_row<'a>(&self, x: &'a ShownPart, thing: &Id, key: &[u8]) -> Result<&'a Option<Rc<[u8]>>, No> {
        x.rows.iter().find(|r| is_state_row(&self.domain, &r.path, thing, key)).map(|r| &r.value).ok_or(OTHER_ROW)
    }
    /// The bytes standing in `thing`'s state row under `key` there.
    pub fn said<'a>(&self, x: &'a ShownPart, thing: &Id, key: &[u8]) -> Result<&'a Rc<[u8]>, No> {
        self.state_row(x, thing, key)?.as_ref().ok_or(OTHER_ROW)
    }
    /// What `principal` holds of `asset` there.
    pub fn balance_of(&self, x: &ShownPart, principal: &Id, asset: &Id) -> Result<Amount, No> {
        x.rows.iter().find_map(|r| parse_balance_row(&self.domain, r, principal, asset)).ok_or(OTHER_ROW)
    }
    /// The state `x` shows, if Chronolog's source (or the thing `Word::Thing` names) vouches for it.
    pub fn sees(&self, q: &Question, x: &ShownPart) -> Result<Shown, No> {
        match &self.by {
            Word::Source { name } => match (&x.of, x.through_ms) {
                (ShownFrom::Source { name: of }, Some(through_ms)) if of == name => Ok(Shown { root: x.root, through_ms }),
                _ => Err(NOT_KNOWN),
            },
            Word::Thing { thing } => {
                let row = q.state.iter().find(|r| r.at == Some(*thing) && *r.key == *STANDS).ok_or(NOT_NAMED)?;
                let stood = row.value.as_ref().and_then(|v| decode::<Shown>(v).ok()).ok_or(NOT_KNOWN)?;
                (stood.root == x.root).then_some(stood).ok_or(NOT_KNOWN)
            }
        }
    }
    /// On a closed vault, `root` alone identifies the last state — even with `of: None` (nobody's word) when the source stopped.
    pub fn matches_root(&self, x: &ShownPart, root: &Id) -> Result<(), No> {
        (x.root == *root).then_some(()).ok_or(NOT_KNOWN)
    }
}
