//! For the suites alone: a contract that says and writes whatever it is told to, so that a scenario writes the answers itself.
//! No money book may lose anything by it but what the contract itself holds.
use contract::{record, whole, Cbor, Mine, Needs, No, Question, Read, Reader, Said, State};
use std::rc::Rc;

contract::program!(needs, run);

record! { Kept { key: Rc<[u8]> = "key", value: Option<Rc<[u8]>> = "value", } }
enum Says {
    Yes(Said),
    No(u32),
    /// Nothing, however long it is waited for.
    Nothing,
}
impl Says {
    fn read(r: &mut Reader) -> Read<Self> {
        match r.kind() {
            Some(0) => Cbor::read(r).map(Self::No),
            Some(5) => Cbor::read(r).map(Self::Yes),
            _ => Option::<u32>::read(r).map(|_| Self::Nothing),
        }
    }
}

fn needs(input: &[u8]) -> Needs {
    Needs::of(1_500, input)
}

/// `[what it says, what it keeps from then on]`
fn run(q: &Question, mine: &Mine, state: &mut State) -> Result<Said, No> {
    let (says, kept) = whole(q.input(&mine.me), |r| {
        r.tuple(2)?;
        Ok((Says::read(r)?, Vec::<Kept>::read(r)?))
    })
    .map_err(|_| No(1))?;
    for Kept { key, value } in &kept {
        match value {
            Some(value) => state.set_bytes(key, value)?,
            None => state.drop(key),
        }
    }
    match says {
        Says::Yes(said) => Ok(said),
        Says::No(n) => Err(No(n)),
        Says::Nothing => loop {
            std::hint::black_box(());
        },
    }
}
