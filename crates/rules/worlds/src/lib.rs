//! `rules-oracle` as a module, for the suites in TypeScript.
use book::ids::Id;
use rules_oracle::{Modules, Session, Suite};
use std::cell::RefCell;

#[derive(Default)]
struct Held {
    input: Vec<u8>,
    output: Vec<u8>,
    ledgers: Vec<Option<Session>>,
    modules: Modules,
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
        pub fn verdict(module: *const u8, message: *const u8, message_len: usize) -> i32;
        pub fn answer(to: *mut u8);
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
/// A program that entries can ask from now on: how it is called, and its bytes behind that.
#[no_mangle]
pub extern "C" fn declare() {
    HELD.with_borrow_mut(|h| {
        let input = std::mem::take(&mut h.input);
        let (id, bytes) = input.split_first_chunk().expect("its name first");
        h.modules.insert(*id, bytes.into());
    })
}
#[no_mangle]
pub extern "C" fn answer() -> u64 {
    HELD.with_borrow_mut(|h| {
        let input = std::mem::take(&mut h.input);
        let cut = input.iter().position(|b| *b == b' ').unwrap_or(input.len());
        let command = std::str::from_utf8(&input[..cut]).unwrap_or_default();
        let answer = rules_oracle::answer(command, input.get(cut + 1..).unwrap_or_default(), &h.modules, &SUITE);
        h.give(answer)
    })
}
#[no_mangle]
pub extern "C" fn open() -> i32 {
    HELD.with_borrow_mut(|h| {
        let Some(session) = Session::open(&std::mem::take(&mut h.input), &h.modules) else { return -1 };
        h.ledgers.push(Some(session));
        h.ledgers.len() as i32 - 1
    })
}
#[no_mangle]
pub extern "C" fn close(ledger: u32) {
    HELD.with_borrow_mut(|h| {
        if let Some(slot) = h.ledgers.get_mut(ledger as usize) {
            *slot = None;
        }
    });
}
#[no_mangle]
pub extern "C" fn step(ledger: u32) -> u64 {
    HELD.with_borrow_mut(|h| {
        let input = std::mem::take(&mut h.input);
        let row = h.ledgers.get_mut(ledger as usize).and_then(|s| s.as_mut()).and_then(|s| s.step(&input, &SUITE));
        h.give(row.map(String::into_bytes))
    })
}
#[no_mangle]
pub extern "C" fn row(ledger: u32) -> u64 {
    HELD.with_borrow_mut(|h| {
        let input = std::mem::take(&mut h.input);
        let row = h.ledgers.get(ledger as usize).and_then(|s| s.as_ref()).and_then(|s| s.row(&input));
        h.give(row)
    })
}
