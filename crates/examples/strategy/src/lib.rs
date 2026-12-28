//! What stands around a fund's strategy, so that Chronolog runs it below the fund (`crates/examples/fund`). It is no program by itself but the shell of one
//! (`docs/RATTLE.md`): the strategy is a module that is proved to keep the fund's law, and `link` of Chronolog Rattle puts the two together.
//!
//! The strategy is given 40 bytes and answers 16, both those of the law. It has no state, and is asked by the fund alone.
use book::cbor::{Malformed, Read};
use book::maps::{Fields, Map};

#[link(wasm_import_module = "proved")]
extern "C" {
    /// The strategy: from the bytes at the first place to those at the second, and how many these are. Without an answer the whole program has none.
    #[link_name = "answer"]
    fn proved(at: *const u8, length: usize, to: *mut u8, room: usize) -> usize;
}
/// In units of 10,000 instructions.
const FUEL: u64 = 300;

fn answer(message: &[u8]) -> Read<Map> {
    let mut f = Fields::open(message)?;
    Ok(match f.text("kind")? {
        "about" => Map::of("about").list("interfaces", &[(); 0], |_, _| {}).list("adopts", &[(); 0], |_, _| {}).list("functions", &["run"], |t, out| book::cbor::write_text(out, t)),
        "bound" => Map::of("bound").number("fuel", FUEL).list("uses", &[(); 0], |_, _| {}).list("signers", &[(); 0], |_, _| {}),
        "start" => Map::of("done"),
        "run" => {
            let mut given = f.raw("given").map(Fields::open).ok_or(Malformed)??;
            let asked = given.maybe_bytes("each")?.unwrap_or(&[]);
            let mut said = [0; 16];
            // SAFETY: it reads and writes just these, for as long as the call takes. Whoever only begins it asks it nothing
            let length = if asked.is_empty() { 0 } else { unsafe { proved(asked.as_ptr(), asked.len(), said.as_mut_ptr(), said.len()) } };
            Map::of("judged").text("code", "accepted").text("stage", "done").bytes("answer", said.get(..length).ok_or(Malformed)?)
        }
        _ => return Err(Malformed),
    })
}

static mut MESSAGE: Vec<u8> = Vec::new();
static mut ANSWER: Vec<u8> = Vec::new();
/// Room for a message of this length.
#[no_mangle]
pub extern "C" fn alloc(length: u32) -> *mut u8 {
    // SAFETY: there is one thread, and nobody holds what lay here before
    unsafe {
        MESSAGE = vec![0; length as usize];
        (*&raw mut MESSAGE).as_mut_ptr()
    }
}
/// The answer to the message that lies there: where it is, and how long.
#[no_mangle]
pub extern "C" fn call(_: *const u8, _: u32) -> u64 {
    // SAFETY: as above
    unsafe {
        ANSWER = answer(&*&raw const MESSAGE).unwrap_or_else(|_| Map::of("fault").text("code", "message")).encode();
        let answer = &*&raw const ANSWER;
        (answer.as_ptr() as u64) << 32 | answer.len() as u64
    }
}
