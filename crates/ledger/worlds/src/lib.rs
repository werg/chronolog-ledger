//! The same as a module, for suites that make up each step from what the last one left: a ledger that is kept open between two calls.
use ledger_oracle::world::World;
use ledger_oracle::Session;
use std::cell::RefCell;

#[derive(Default)]
struct Held {
    input: Vec<u8>,
    output: Vec<u8>,
    ledgers: Vec<Option<Session>>,
    worlds: Vec<World>,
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
        let line = ledger_oracle::answer(command, input.get(cut + 1..).unwrap_or_default());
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
/// The row that `topic table key` in `alloc` names, the key in plain bytes. Nothing if there is none.
#[no_mangle]
pub extern "C" fn row(ledger: u32) -> u64 {
    HELD.with_borrow_mut(|h| {
        let input = std::mem::take(&mut h.input);
        let mut parts = input.splitn(3, |b| *b == b' ');
        let mut text = || parts.next().and_then(|part| std::str::from_utf8(part).ok()).unwrap_or_default();
        let (topic, table) = (text(), text());
        let key = parts.next().unwrap_or_default();
        let row = h.ledgers[ledger as usize].as_mut().and_then(|s| s.row(topic, table, key));
        h.give(row)
    })
}

mod asked {
    #[link(wasm_import_module = "host")]
    extern "C" {
        pub fn verify(key: *const u8, key_len: usize, message: *const u8, message_len: usize, signature: *const u8, signature_len: usize) -> i32;
        /// Never comes back. A trap alone would not say what went wrong, or where.
        pub fn failed(why: *const u8, len: usize);
    }
}
/// The suites that sign for real have the keys and the check on their side.
fn verify(key: &[u8], message: &[u8], signature: &[u8]) -> bool {
    unsafe { asked::verify(key.as_ptr(), key.len(), message.as_ptr(), message.len(), signature.as_ptr(), signature.len()) != 0 }
}
/// The number of a new world.
#[no_mangle]
pub extern "C" fn world() -> u32 {
    std::panic::set_hook(Box::new(|why| {
        let why = why.to_string();
        unsafe { asked::failed(why.as_ptr(), why.len()) }
    }));
    HELD.with_borrow_mut(|h| {
        h.worlds.push(World::new(verify));
        h.worlds.len() as u32 - 1
    })
}
/// Answers the request in `alloc` (`World::answer`). Nothing for what is none.
#[no_mangle]
pub extern "C" fn ask(world: u32) -> u64 {
    HELD.with_borrow_mut(|h| {
        let input = std::mem::take(&mut h.input);
        let answer = h.worlds[world as usize].answer(&input).ok();
        h.give(answer)
    })
}
