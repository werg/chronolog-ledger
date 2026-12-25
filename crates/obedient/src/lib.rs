//! Answers whatever the question's input is. No ledger may lose anything by it but what the thing itself has.
use contract::{decode, Question};

#[no_mangle]
pub extern "C" fn alloc(len: u32) -> *mut u8 {
    Box::leak(vec![0u8; len as usize].into_boxed_slice()).as_mut_ptr()
}
/// # Safety
/// The two are what `alloc` was asked for and gave.
#[no_mangle]
pub unsafe extern "C" fn call(at: *const u8, len: u32) -> u64 {
    let question = decode::<Question>(core::slice::from_raw_parts(at, len as usize)).expect("a question");
    let answer = question.input().to_vec().leak();
    (answer.as_ptr() as u64) << 32 | answer.len() as u64
}
