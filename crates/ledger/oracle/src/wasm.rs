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
