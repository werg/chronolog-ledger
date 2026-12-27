//! The oracle as a module, for suites in JavaScript. They say whose signature holds and what other programs answer, and can keep a ledger open to make up each step from
//! what the last one left.
use ledger::ids::Id;
use ledger_oracle::{Session, Suite};
use std::cell::RefCell;

#[derive(Default)]
struct Held {
    input: Vec<u8>,
    output: Vec<u8>,
    ledgers: Vec<Option<Session>>,
}
thread_local! {
    static HELD: RefCell<Held> = RefCell::default();
}
impl Held {
    fn give(&mut self, output: Option<Vec<u8>>) -> u64 {
        self.output = output.unwrap_or_default();
        (self.output.as_ptr() as u64) << 32 | self.output.len() as u64
    }
}

mod asked {
    #[link(wasm_import_module = "host")]
    extern "C" {
        pub fn verify(by: *const u8, message: *const u8, message_len: usize, signature: *const u8, signature_len: usize) -> i32;
        /// The length of what the module with this id says to a message, which `answer` then puts there; less than 0 if it says nothing.
        pub fn verdict(module: *const u8, message: *const u8, message_len: usize) -> i32;
        pub fn answer(to: *mut u8);
        /// Never comes back. A trap alone would not say what went wrong, or where.
        pub fn failed(why: *const u8, len: usize);
    }
}
fn verify(by: &Id, message: &[u8], signature: &[u8]) -> bool {
    unsafe { asked::verify(by.as_ptr(), message.as_ptr(), message.len(), signature.as_ptr(), signature.len()) != 0 }
}
fn verdict(module: &Id, message: &[u8]) -> Option<Vec<u8>> {
    let size = unsafe { asked::verdict(module.as_ptr(), message.as_ptr(), message.len()) };
    let mut out = vec![0; usize::try_from(size).ok()?];
    unsafe { asked::answer(out.as_mut_ptr()) };
    Some(out)
}
const SUITE: Suite = Suite { verify, verdict };

/// Before anything else.
#[no_mangle]
pub extern "C" fn begin() {
    std::panic::set_hook(Box::new(|why| {
        let why = why.to_string();
        unsafe { asked::failed(why.as_ptr(), why.len()) }
    }));
}
#[no_mangle]
pub extern "C" fn alloc(len: u32) -> *mut u8 {
    HELD.with_borrow_mut(|h| {
        h.input = vec![0; len as usize];
        h.input.as_mut_ptr()
    })
}
/// The answer to a command and a request (`ledger_oracle::answer`): `alloc` holds both, with a space between. Nothing for what is no request.
#[no_mangle]
pub extern "C" fn answer() -> u64 {
    HELD.with_borrow_mut(|h| {
        let input = std::mem::take(&mut h.input);
        let cut = input.iter().position(|b| *b == b' ').unwrap_or(input.len());
        let command = std::str::from_utf8(&input[..cut]).unwrap_or_default();
        let answer = ledger_oracle::answer(command, input.get(cut + 1..).unwrap_or_default(), &SUITE);
        h.give(answer)
    })
}
/// The number of a ledger that starts as the request in `alloc` says, or -1.
#[no_mangle]
pub extern "C" fn open() -> i32 {
    HELD.with_borrow_mut(|h| {
        let Some(session) = Session::open(&std::mem::take(&mut h.input)) else { return -1 };
        h.ledgers.push(Some(session));
        h.ledgers.len() as i32 - 1
    })
}
#[no_mangle]
pub extern "C" fn close(ledger: u32) {
    HELD.with_borrow_mut(|h| h.ledgers[ledger as usize] = None);
}
/// Runs the step in `alloc`. Nothing for what is no step.
#[no_mangle]
pub extern "C" fn step(ledger: u32) -> u64 {
    HELD.with_borrow_mut(|h| {
        let input = std::mem::take(&mut h.input);
        let row = h.ledgers[ledger as usize].as_mut().and_then(|s| s.step(&input, &SUITE));
        h.give(row.map(String::into_bytes))
    })
}
/// The row at `[topic, table, key]` in `alloc`. Nothing if there is none.
#[no_mangle]
pub extern "C" fn row(ledger: u32) -> u64 {
    HELD.with_borrow_mut(|h| {
        let input = std::mem::take(&mut h.input);
        let row = h.ledgers[ledger as usize].as_ref().and_then(|s| s.row(&input));
        h.give(row)
    })
}
