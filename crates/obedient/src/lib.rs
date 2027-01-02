//! For the suites alone: a contract that says and writes whatever it is told to, so that a scenario writes the answers itself.
//! No money book may lose anything by it but what the contract itself holds.
use contract::{described::Shape, ensure, record, write_bytes, Cbor, Malformed, Mine, Needs, No, Question, Read, Reader, State, Word};
use std::rc::Rc;

contract::program! { needs, run, run, first: Told, input: Told }

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Drop,
    Bytes(Rc<[u8]>),
    /// `n` zero bytes (up to 64 KiB), so suites can exercise `MAX_VALUE_BYTES` above `MAX_INPUT_BYTES`.
    Zeros(usize),
}
impl Cbor for Value {
    const SHAPE: Shape = Shape::Any;
    fn read(r: &mut Reader) -> Read<Self> {
        match r.kind() {
            Some(0) => {
                let n = usize::try_from(r.uint()?).map_err(|_| Malformed)?;
                ensure(n <= 64 * 1024)?;
                Ok(Self::Zeros(n))
            }
            Some(2) => Ok(Self::Bytes(r.bytes()?.into())),
            _ => {
                ensure(!r.some())?;
                Ok(Self::Drop)
            }
        }
    }
    fn write(&self, out: &mut Vec<u8>) {
        match self {
            Self::Drop => out.push(0xf6),
            Self::Bytes(b) => write_bytes(out, b),
            Self::Zeros(n) => (*n as u64).write(out),
        }
    }
}
record! { Kept { key: Rc<[u8]> = "key", value: Value = "value", } }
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
            Value::Bytes(value) => state.set_bytes(key, value)?,
            Value::Zeros(n) => {
                let zeros = vec![0u8; *n];
                state.set_bytes(key, &zeros)?;
            }
            Value::Drop => state.drop(key),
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
