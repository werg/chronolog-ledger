//! What somebody is to do outside the ledger: each job stands in `job/<name>` until its keeper marks it done.
use contract::{choice, decode, record, yes, Id, Mine, Needs, No, Question, State, Word, MALFORMED};
use std::rc::Rc;

pub const NOT_YOURS: No = No(3);
const MAX_WHAT: usize = 1024;

record! { Desk { keeper: Id = "keeper", } }
record! { Job { tx: Id = "tx", from: Id = "from", what: Rc<[u8]> = "what", } }
choice! { Wish {
    Begin = "begin" { keeper: Id = "keeper" },
    Order = "order" { name: Id = "name", what: Rc<[u8]> = "what", asker: Id = "asker" },
    Done = "done" { names: Vec<Id> = "names" },
} }

contract::program!(needs, run);
fn needs(input: &[u8]) -> Needs {
    Needs::of(800, input)
}
fn run(q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let wish: Wish = decode(q.input(&mine.me)).map_err(|_| MALFORMED)?;
    let desk = state.get::<Desk>(b"desk")?;
    let mut said = yes();
    match (wish, desk) {
        (Wish::Begin { keeper }, None) => state.set(b"desk", &Desk { keeper })?,
        (Wish::Order { name, what, asker: from }, Some(_)) => {
            let key = job_key(&name);
            if state.has(&key) || what.is_empty() || what.len() > MAX_WHAT {
                return Err(MALFORMED);
            }
            if !q.speaks(&from, mine, &mut said) {
                return Err(NOT_YOURS);
            }
            state.set(&key, &Job { tx: q.tx, from, what })?;
        }
        (Wish::Done { names }, Some(d)) => {
            if names.is_empty() {
                return Err(MALFORMED);
            }
            if !q.speaks(&d.keeper, mine, &mut said) {
                return Err(NOT_YOURS);
            }
            for name in names {
                let key = job_key(&name);
                if !state.has(&key) {
                    return Err(MALFORMED);
                }
                state.drop(&key);
            }
        }
        _ => return Err(MALFORMED),
    }
    Ok(said)
}
fn job_key(name: &Id) -> Vec<u8> {
    [b"job/", name.as_slice()].concat()
}
