//! The same as a module for Chronolog's sandbox (`WasmSandbox.invokeJson`): `"<command> <hex line>"` in, the
//! answer out, or null for what is no request.
use std::cell::RefCell;

thread_local! {
    // The host writes the request into it, between two calls
    static INPUT: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

#[no_mangle]
pub extern "C" fn alloc(len: u32) -> *mut u8 {
    INPUT.with_borrow_mut(|input| {
        *input = vec![0; len as usize];
        input.as_mut_ptr()
    })
}
#[no_mangle]
pub extern "C" fn answer(_: u32, _: u32) -> u64 {
    let input = INPUT.take();
    let request = std::str::from_utf8(&input).ok().and_then(|text| text.trim_matches('"').split_once(' '));
    let out = request.and_then(|(command, line)| crate::answer(command, line.as_bytes())).unwrap_or("null".into());
    let out = out.into_bytes().leak();
    (out.as_ptr() as u64) << 32 | out.len() as u64
}

thread_local! {
    static WORK: RefCell<Option<crate::meter::Work>> = const { RefCell::new(None) };
}
/// Take the `run` request in hex that was written to `alloc`. 1 when it is one.
#[no_mangle]
pub extern "C" fn work_open() -> u32 {
    let work = INPUT.with_borrow(|line| crate::meter::Work::open(line));
    let good = work.is_some();
    WORK.set(work);
    good as u32
}
#[no_mangle]
pub extern "C" fn work_ready() -> u32 {
    WORK.with_borrow_mut(|w| w.as_mut().is_some_and(|w| w.ready()) as u32)
}
/// What is metered, as is the next.
#[no_mangle]
pub extern "C" fn work_bound() -> u64 {
    WORK.with_borrow(|w| w.as_ref().unwrap().bound())
}
#[no_mangle]
pub extern "C" fn work_judge() {
    WORK.with_borrow_mut(|w| w.as_mut().unwrap().judge())
}
/// The fuel its rules counted.
#[no_mangle]
pub extern "C" fn work_fuel() -> u64 {
    WORK.with_borrow(|w| w.as_ref().unwrap().last.as_ref().unwrap().fuel)
}
/// `code@stage`
#[no_mangle]
pub extern "C" fn work_code() -> u64 {
    let code = WORK.with_borrow(|w| w.as_ref().unwrap().last.as_ref().map(|a| format!("{}@{}", a.code, a.stage))).unwrap().into_bytes().leak();
    (code.as_ptr() as u64) << 32 | code.len() as u64
}
