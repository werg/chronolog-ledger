//! What somebody is to do outside the ledger, such as pay out money in the bank or send a parcel. Each job is a row that stands until its keeper says "done", however long
//! that takes, so whoever was away for a week finds it. If they stay away for good, it stands there for all to see and holds up nobody.
//!
//! - It says who asked, and they did: on their signature, or as an account whose members agree.
//! - No money lies here. What is paid for a job is a row that the same entry lays for the keeper, who can have it until a day (`hold` in the kit).
//! - "Done" is the keeper's word and nothing more.
use contract::account::says;
use contract::{choice, decode, record, Id, Look, No, Question, Yes, MALFORMED};
use std::rc::Rc;

pub const NOT_YOURS: No = No(3);
/// So a page of them is never too large to read.
const MAX_WHAT: usize = 1024;

record! { Desk { keeper: Id = "keeper", } }
record! {
    Job {
        /// The entry that asked for it. No other has the same, so with its name the job is called by something that never comes back.
        tx: Id = "tx",
        from: Id = "from",
        what: Rc<[u8]> = "what",
    }
}
choice! { Wish {
    Begin = "begin" { keeper: Id = "keeper" },
    /// `name`: 32 random bytes not in use here.
    Order = "order" { name: Id = "name", what: Rc<[u8]> = "what", asker: Id = "asker" },
    /// All of these are done, or won't be: the keeper has no more to do with them.
    Done = "done" { names: Vec<Id> = "names" },
} }

contract::program!(answer);
fn answer(q: &Question) -> Result<Yes, No> {
    let wish: Wish = decode(q.input()).map_err(|_| MALFORMED)?;
    let (at, desk) = q.own::<Desk>(b"desk")?;
    let mut yes = Yes::default();
    match (wish, desk) {
        (Wish::Begin { keeper }, None) => yes.put(at, &Desk { keeper }),
        (Wish::Order { name, what, asker: from }, Some(_)) => {
            let (row, None) = q.own::<Job>(&job_key(&name))? else { return Err(MALFORMED) };
            if what.is_empty() || what.len() > MAX_WHAT {
                return Err(MALFORMED);
            }
            if !says(q, &from) {
                return Err(NOT_YOURS);
            }
            yes.put(row, &Job { tx: q.tx, from, what });
        }
        (Wish::Done { names }, Some(d)) => {
            if names.is_empty() {
                return Err(MALFORMED);
            }
            if !says(q, &d.keeper) {
                return Err(NOT_YOURS);
            }
            for name in names {
                let (row, Some(_)) = q.own::<Job>(&job_key(&name))? else { return Err(MALFORMED) };
                yes.drop(row);
            }
        }
        _ => return Err(MALFORMED),
    }
    Ok(yes)
}
fn job_key(name: &Id) -> Vec<u8> {
    [b"job/", name.as_slice()].concat()
}
