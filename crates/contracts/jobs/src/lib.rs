//! What somebody is to do outside the ledger: each job stands in `job/<name>` until its keeper marks it done.
use contract::{choice, record, yes, Id, Mine, Needs, No, Question, State, Word, MALFORMED};
use std::rc::Rc;

pub const NOT_YOURS: No = No(3);
const MAX_WHAT: usize = 1024;

record! { Desk { keeper: Id = "keeper" as "Who does the jobs", } }
record! { Job { tx: Id = "tx" as "The entry that ordered it", from: Id = "from" as "Who ordered it", what: Rc<[u8]> = "what" as "What is to be done" (text), } }
contract::rows! { ROWS;
    DESK = "desk": Desk,
    job_key(id) = "job/": Job as "A job that is still to be done",
}
record! {
    /// What one begins with, and so what its id stands for.
    Opening { keeper: Id = "keeper" as "Who does the jobs", }
}
choice! { Wish {
    Order = "order" as "Order a job" { name: Id = "name" as "The name of the new job", what: Rc<[u8]> = "what" as "What is to be done" (text), asker: Id = "asker" as "Who orders it" },
    Done = "done" as "Say that jobs are done" { names: Vec<Id> = "names" as "Jobs that are done" (row "job/") },
} }

contract::program! { needs, begin, run, first: Opening, input: Wish, rows: ROWS }
fn needs(first: Option<&[u8]>, input: Option<&[u8]>) -> Needs {
    Needs::of(800, first, input)
}
fn begin(Opening { keeper }: Opening, _: &Question, _: &Mine, state: &mut State) -> Result<Word, No> {
    state.set(DESK, &Desk { keeper })?;
    Ok(yes())
}
fn run(wish: Wish, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let desk = state.get::<Desk>(DESK)?;
    let mut said = yes();
    match (wish, desk) {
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
