//! For whoever writes a contract (Spec 04). A program is one function from a question to an answer, and `program!` makes a module of it. The words are those of the
//! money book, which asks it, so the two can't come apart.
//!
//! ```text
//! contract::program!(answer);
//! fn answer(q: &Question) -> Result<Yes, No> { … }
//! ```
pub use book::ask::{Answer, Gets, Gives, Pays, Puts, Question, ShownAsk, ShownDefinition, ShownRow, ShownState, ShownStatement, ShownTake, StateKey};
pub use book::cbor::{decode, encode, Cbor, Malformed, Read, Reader};
pub use book::finding::{Claim, Finding, FINDING};
pub use book::ids::{asset_principal, can_freeze, prefixed, sha256, statement_type, Amount, DomainId, Id};
pub use book::imports::{is_state_row, parse_balance_row, parse_tree_row, PathStep, ShownEntryRow, ShownFrom, ShownPart};
pub use book::rows::{Goes, Laid, Terms, Want};
pub use book::types::MintedBy;
pub use book::{choice, names, record};
use std::rc::Rc;

pub mod account;

/// Why not, in a number of the program's own.
pub struct No(pub u32);
/// All that a program can say but no. What it doesn't mention stays as it is.
#[derive(Default)]
pub struct Yes {
    /// The mark of what the entry carries out may lie here. Only for what those decided who may decide everything: the id is used up by it.
    pub once: bool,
    pub over: bool,
    pub state: Vec<Puts>,
    pub takes: Vec<Gives>,
    pub wants: Vec<Gets>,
    pub becomes: Option<Id>,
    /// Other laws from now on, which whoever asks has to name (Spec 17 §8).
    pub laws: Option<Id>,
}
impl Yes {
    /// Pays so much out of a row, and nothing at all if that is 0.
    pub fn give(&mut self, row: u32, amount: u128, to: Goes) {
        if amount > 0 {
            self.takes.push(Gives { to, row, laid: None, amount: Amount::from_u128(amount) });
        }
    }
    pub fn want(&mut self, of: Id, amount: u128) {
        if amount > 0 {
            self.wants.push(Gets { of, form: None, amount: Amount::from_u128(amount) });
        }
    }
    pub fn put(&mut self, at: u32, value: &impl Cbor) {
        self.put_bytes(at, encode(value).into());
    }
    pub fn put_bytes(&mut self, at: u32, value: Rc<[u8]>) {
        self.state.push(Puts { at, value: Some(value) });
    }
    pub fn drop(&mut self, at: u32) {
        self.state.push(Puts { at, value: None });
    }
}

/// The entry did not name something that the program has to see.
pub const NOT_NAMED: No = No(1);
/// What was asked can't be read, or makes no sense.
pub const MALFORMED: No = No(2);
/// Looking things up in a question, always by name: the order is whoever asks' own.
pub trait Look {
    /// A row of the thing's own state: its place, for `put`, and what stands there.
    fn own<T: Cbor>(&self, key: &[u8]) -> Result<(u32, Option<T>), No>;
    /// The place of such a row.
    fn place(&self, key: &[u8]) -> Result<u32, No>;
    /// The thing's own, free of terms, in this asset.
    fn mine(&self, what: &Id) -> Result<u32, No>;
    /// What there isn't yet of an asset.
    fn unmade(&self, what: &Id) -> Result<u32, No>;
}
impl Look for Question {
    fn own<T: Cbor>(&self, key: &[u8]) -> Result<(u32, Option<T>), No> {
        let at = self.place(key)?;
        let value = self.state[at as usize].value.as_ref().map(|b| decode(b)).transpose().map_err(|_| MALFORMED)?;
        Ok((at, value))
    }
    fn place(&self, key: &[u8]) -> Result<u32, No> {
        self.state.iter().position(|s| s.at.is_none() && *s.key == *key).map(|i| i as u32).ok_or(NOT_NAMED)
    }
    fn mine(&self, what: &Id) -> Result<u32, No> {
        self.rows.iter().position(|r| r.owner == self.me && r.laid.is_none() && r.resource_id == *what).map(|i| i as u32).ok_or(NOT_NAMED)
    }
    fn unmade(&self, what: &Id) -> Result<u32, No> {
        let issuer = asset_principal(what);
        self.rows.iter().position(|r| r.owner == issuer && r.resource_id == *what).map(|i| i as u32).ok_or(NOT_NAMED)
    }
}

/// What a module does with a message. A question that can't be read is a mistake of whoever runs it, and has no answer.
pub fn respond(message: &[u8], program: fn(&Question) -> Result<Yes, No>) -> Vec<u8> {
    let Ok(question) = decode::<Question>(message) else { return Vec::new() };
    encode(&match program(&question) {
        Err(No(number)) => Answer::No { number },
        Ok(Yes { once, over, mut state, takes, wants, becomes, laws }) => {
            // The kernel takes them in this order; a program says them in any
            state.sort_by_key(|p| p.at);
            Answer::Yes { laws, once, over, state, takes, wants, becomes }
        }
    })
}
/// Makes a function the program of a module.
#[macro_export]
macro_rules! program {
    ($answer:path) => {
        #[no_mangle]
        pub extern "C" fn alloc(len: u32) -> *mut u8 {
            Box::leak(vec![0u8; len as usize].into_boxed_slice()).as_mut_ptr()
        }
        /// # Safety
        /// The two are what `alloc` was asked for and gave.
        #[no_mangle]
        pub unsafe extern "C" fn call(at: *const u8, len: u32) -> u64 {
            let answer = $crate::respond(core::slice::from_raw_parts(at, len as usize), $answer).leak();
            (answer.as_ptr() as u64) << 32 | answer.len() as u64
        }
    };
}
