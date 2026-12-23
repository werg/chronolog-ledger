//! The same as a module, for suites that make up each step from what the last one left: a ledger that is kept open between two calls.
use crate::Session;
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

#[no_mangle]
pub extern "C" fn alloc(len: u32) -> *mut u8 {
    HELD.with_borrow_mut(|h| {
        h.input = vec![0; len as usize];
        h.input.as_mut_ptr()
    })
}
/// The line that `ledger-oracle` answers to a command and a request: `alloc` holds both, with a space between, the request in hex.
#[no_mangle]
pub extern "C" fn answer() -> u64 {
    HELD.with_borrow_mut(|h| {
        let input = std::mem::take(&mut h.input);
        let cut = input.iter().position(|b| *b == b' ').unwrap_or(input.len());
        let command = std::str::from_utf8(&input[..cut]).unwrap_or_default();
        let line = crate::answer(command, input.get(cut + 1..).unwrap_or_default());
        h.give(line.map(String::into_bytes))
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
        let row = h.ledgers[ledger as usize].as_mut().and_then(|s| s.step(&input));
        h.give(row.map(String::into_bytes))
    })
}
/// The row that `table/key` in `alloc` names, the key in plain bytes. Nothing if there is none.
#[no_mangle]
pub extern "C" fn row(ledger: u32) -> u64 {
    HELD.with_borrow_mut(|h| {
        let input = std::mem::take(&mut h.input);
        let cut = input.iter().position(|b| *b == b'/').unwrap_or(input.len());
        let table = std::str::from_utf8(&input[..cut]).unwrap_or_default();
        let row = h.ledgers[ledger as usize].as_ref().and_then(|s| s.row(table, input.get(cut + 1..)?));
        h.give(row)
    })
}
