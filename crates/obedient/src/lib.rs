//! For the suites alone: a contract that says and writes whatever it is told to, so that a scenario writes the answers itself.
//! No money book may lose anything by it but what the contract itself holds.
use contract::{described::Shape, record, Cbor, Mine, Needs, No, Question, Read, Reader, State, Word};
use std::rc::Rc;

contract::program! { needs, run, run, first: Told, input: Told }

record! { Kept { key: Rc<[u8]> = "key", value: Option<Rc<[u8]>> = "value", } }
enum Says {
    Yes(Word),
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

fn needs(first: Option<&[u8]>, input: Option<&[u8]>) -> Needs {
    Needs::of(1_500, first, input)
}

/// `[what it says, what it keeps from then on]`, at its beginning and whenever it is asked
struct Told(Says, Vec<Kept>);
impl Cbor for Told {
    const SHAPE: Shape = Shape::Any;
    fn read(r: &mut Reader) -> Read<Self> {
        r.tuple(2)?;
        Ok(Self(Says::read(r)?, Vec::read(r)?))
    }
    /// It is only ever told
    fn write(&self, _: &mut Vec<u8>) {}
}

fn run(Told(says, kept): Told, _: &Question, _: &Mine, state: &mut State) -> Result<Word, No> {
    for Kept { key, value } in &kept {
        match value {
            Some(value) => state.set_bytes(key, value)?,
            None => state.drop(key),
        }
    }
    match says {
        Says::Yes(word) => Ok(word),
        Says::No(n) => Err(No(n)),
        Says::Nothing => loop {
            std::hint::black_box(());
        },
    }
}
