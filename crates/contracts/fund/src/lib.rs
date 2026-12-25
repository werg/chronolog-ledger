//! A fund's money, for which somebody's strategy trades. It is no contract by itself but the shell of one (`docs/RATTLE.md`): the strategy is a module that is
//! proved to keep the fund's law, and `link` of Chronolog Rattle puts the two together.
//!
//! The strategy is told what is brought, what the fund holds and a number of whoever brings it, and says two amounts. All else is done here (`rules.rs`), so by the
//! fund. The law speaks of the two amounts alone.
mod rules;
use contract::No;
use rules::NO_DEAL;

#[link(wasm_import_module = "proved")]
extern "C" {
    /// The strategy: from the bytes at the first place to those at the second, and how many these are. Without an answer the whole contract has none.
    #[link_name = "answer"]
    fn proved(at: *const u8, length: usize, to: *mut u8, room: usize) -> usize;
}
/// What whoever brings `ku` and `corn` gets of each. The bytes are those of the law (`specs/Promise.antt` of the strategy).
fn strategy(given: [u64; 5]) -> Result<[u64; 2], No> {
    let mut asked = [0; 40];
    for (at, n) in asked.chunks_exact_mut(8).zip(given) {
        at.copy_from_slice(&n.to_le_bytes());
    }
    let mut said = [0; 16];
    // SAFETY: it reads and writes just these, for as long as the call takes
    let length = unsafe { proved(asked.as_ptr(), asked.len(), said.as_mut_ptr(), said.len()) };
    let (ku, corn) = said.split_at(8);
    let word = |b: &[u8]| u64::from_le_bytes(b.try_into().expect("8 bytes"));
    if length == 16 { Ok([word(ku), word(corn)]) } else { Err(NO_DEAL) }
}

contract::program!(answer);
fn answer(q: &contract::Question) -> Result<contract::Yes, No> {
    rules::answer(q, strategy)
}
