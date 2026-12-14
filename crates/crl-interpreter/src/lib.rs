#![no_std]

extern crate alloc;

mod ast;
mod cbor;
mod eval;
mod sha256;
mod u256;

use alloc::{string::String, vec};
use cbor::V;
use core::{
    alloc::{GlobalAlloc, Layout},
    ptr, slice,
};

const INVALID: &str = "cbor:invalid";
const TYPE: &str = "type:mismatch";
type Result<T> = core::result::Result<T, &'static str>;
fn ensure(condition: bool) -> Result<()> {
    if condition {
        Ok(())
    } else {
        Err(TYPE)
    }
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    core::arch::wasm32::unreachable()
}

// Single-threaded, import-free module. Nothing in the arena survives reset.
// Recycle power-of-two blocks within one call so loops do not accumulate
// allocations proportional to their iteration count.
//
// Exhaustion is deterministic: the allocator is a pure function of the request bytes, so every
// host running this pinned module exhausts at the same allocation. A refused allocation sets
// EXHAUSTED before Rust's allocation-error path traps, and `arena_status` reports it, so the host
// turns the trap into a charged refusal instead of a host fault. HIGH records the high-water mark
// for the bound tests.
const CAPACITY: usize = 2816 * 1024;
#[repr(align(16))]
struct Arena([u8; CAPACITY]);
static mut MEMORY: Arena = Arena([0; CAPACITY]);
static mut TOP: usize = 0;
static mut FREE: [*mut u8; 32] = [ptr::null_mut(); 32];
static mut EXHAUSTED: bool = false;
static mut HIGH: usize = 0;

unsafe fn base() -> *mut u8 {
    ptr::addr_of_mut!(MEMORY.0).cast()
}
unsafe fn bump(n: usize) -> *mut u8 {
    // TOP and CAPACITY are multiples of 16, so n fits exactly when its rounded size fits.
    if n > CAPACITY - TOP {
        EXHAUSTED = true;
        return ptr::null_mut();
    }
    let p = base().add(TOP);
    TOP += (n + 15) & !15;
    if TOP > HIGH {
        HIGH = TOP;
    }
    p
}

struct Bump;
#[global_allocator]
static HEAP: Bump = Bump;

unsafe impl GlobalAlloc for Bump {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if layout.align() > 16 || layout.size() > CAPACITY {
            EXHAUSTED = true;
            return ptr::null_mut();
        }
        let size = layout.size().max(16).next_power_of_two();
        let slot = size.trailing_zeros() as usize;
        let p = FREE[slot];
        if p.is_null() {
            return bump(size);
        }
        FREE[slot] = p.cast::<*mut u8>().read();
        p
    }
    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        let slot = layout.size().max(16).next_power_of_two().trailing_zeros() as usize;
        p.cast::<*mut u8>().write(FREE[slot]);
        FREE[slot] = p;
    }
}

#[no_mangle]
pub extern "C" fn reset() {
    unsafe {
        ptr::write_bytes(base(), 0, TOP);
        TOP = 0;
        FREE = [ptr::null_mut(); 32];
        INPUT = (0, 0);
        EXHAUSTED = false;
        HIGH = 0;
    }
}

/// Bit 32: an allocation was refused since the last reset. Low 32 bits: the arena high-water mark.
#[no_mangle]
pub extern "C" fn arena_status() -> u64 {
    unsafe { ((EXHAUSTED as u64) << 32) | HIGH as u64 }
}

static mut INPUT: (u32, u32) = (0, 0);

/// Reserve the request buffer. A refused reservation traps (with EXHAUSTED set) instead of
/// returning 0, so no host ever writes a request over address 0.
#[no_mangle]
pub extern "C" fn alloc(len: u32) -> u32 {
    unsafe {
        let p = bump(len as usize);
        if p.is_null() {
            core::arch::wasm32::unreachable()
        }
        INPUT = (p as u32, len);
        p as u32
    }
}

fn invoke(input: &[u8], used: &mut u64) -> Result<V> {
    let req = cbor::decode(input)?;
    ensure(req.fields()?.len() == 4)?;
    let ctx = req.field("context")?;
    let program = ast::check_program(req.field("program")?, ctx)?;
    let redeemer = req.field("redeemer")?.raw()?;
    if redeemer.len() > 4096 {
        return Err(INVALID);
    }
    let values = ctx.items()?;
    ensure(cbor::decode(redeemer)? == values[1])?;
    eval::evaluate(&program, values, req.field("fuelLimit")?.num()?, used)
}

fn rejection(mut n: u64) -> V {
    let mut s = String::from("predicate:rejected(");
    let mut digits = [0; 10];
    let mut i = digits.len();
    loop {
        i -= 1;
        digits[i] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    for d in &digits[i..] {
        s.push(*d as char);
    }
    s.push(')');
    V::text(&s)
}

fn request(req_ptr: u32, req_len: u32) -> Option<&'static [u8]> {
    unsafe {
        if req_ptr == 0 || INPUT != (req_ptr, req_len) {
            None
        } else {
            Some(slice::from_raw_parts(req_ptr as *const u8, req_len as usize))
        }
    }
}

fn respond(input: Option<&[u8]>) -> alloc::vec::Vec<u8> {
    let mut used = 0;
    let outcome = match input {
        None => Err(INVALID),
        Some(bytes) => invoke(bytes, &mut used),
    };
    let (result, code) = match outcome {
        Ok(V::Null) => (V::map(vec![(V::text("tag"), V::text("accept"))]), V::Null),
        Ok(V::Uint(n)) => (V::Null, rejection(n)),
        Ok(_) => (V::Null, V::text(TYPE)),
        Err(code) => (V::Null, V::text(code)),
    };
    V::map(vec![
        (V::text("ok"), V::Bool(code == V::Null)),
        (V::text("result"), result),
        (V::text("code"), code),
        (V::text("fuelUsed"), V::Uint(used)),
    ])
    .encode()
}

fn pack(out: alloc::vec::Vec<u8>) -> u64 {
    let packed = ((out.as_ptr() as u64) << 32) | out.len() as u64;
    core::mem::forget(out);
    packed
}

/// The canonical ABI: a CBOR `eval_crl` request in, a CBOR response out.
#[no_mangle]
pub extern "C" fn eval_crl(req_ptr: u32, req_len: u32) -> u64 {
    pack(respond(request(req_ptr, req_len)))
}

const HEX: &[u8; 16] = b"0123456789abcdef";
fn nibble(c: u8) -> Option<u8> {
    match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        _ => None,
    }
}

/// The same request and response as `eval_crl`, each a JSON string of lowercase hex CBOR, for
/// hosts whose wasm call carries only JSON (Chronolog's `chronolog:wasm` `invokeJson`).
/// TODO(upstream: a byte-ABI `chronolog:wasm` invoke; then drop this export and call `eval_crl`).
#[no_mangle]
pub extern "C" fn eval_crl_json(req_ptr: u32, req_len: u32) -> u64 {
    let decoded = request(req_ptr, req_len).and_then(|text| {
        let n = text.len();
        if n < 2 || text[0] != b'"' || text[n - 1] != b'"' || n % 2 != 0 {
            return None;
        }
        let mut bytes = vec![0u8; (n - 2) / 2];
        for (i, pair) in text[1..n - 1].chunks_exact(2).enumerate() {
            bytes[i] = (nibble(pair[0])? << 4) | nibble(pair[1])?;
        }
        Some(bytes)
    });
    let out = respond(decoded.as_deref());
    let mut text = vec![0u8; out.len() * 2 + 2];
    text[0] = b'"';
    for (i, b) in out.iter().enumerate() {
        text[1 + 2 * i] = HEX[(b >> 4) as usize];
        text[2 + 2 * i] = HEX[(b & 15) as usize];
    }
    let last = text.len() - 1;
    text[last] = b'"';
    pack(text)
}
