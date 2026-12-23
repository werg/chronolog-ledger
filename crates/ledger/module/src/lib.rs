//! The ledger as a WASM module (Spec 11 §2): the host writes a message where `alloc` says, and `call` gives the place and the length of the answer.
//! Nothing is imported. An answer stays where it is until the next call.
use ledger::program::Program;
use std::cell::RefCell;

#[derive(Default)]
struct Module {
    program: Program,
    message: Vec<u8>,
    answer: Vec<u8>,
}
thread_local! {
    static MODULE: RefCell<Module> = RefCell::default();
}

/// Room for a message of `len` bytes.
#[no_mangle]
pub extern "C" fn alloc(len: u32) -> *mut u8 {
    MODULE.with_borrow_mut(|m| {
        m.answer = Vec::new();
        m.message = vec![0; len as usize];
        m.message.as_mut_ptr()
    })
}
/// Answers the message that was written there. Its place says nothing new.
#[no_mangle]
pub extern "C" fn call(_: *const u8, _: u32) -> u64 {
    MODULE.with_borrow_mut(|m| {
        let message = std::mem::take(&mut m.message);
        m.answer = m.program.call(&message);
        (m.answer.as_ptr() as u64) << 32 | m.answer.len() as u64
    })
}
