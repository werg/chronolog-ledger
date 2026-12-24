//! Something that becomes somebody's over time: nothing before a first day, then evenly from the start on, and all of it at the end. With all three the same it is
//! locked until then. Somebody else may be able to stop it, and then has back what nobody could have yet.
//!
//! How much that is `rights` works out, about which the laws are proved.
use contract::account::says;
use contract::{choice, decode, record, Amount, Goes, Id, Look, No, Question, Yes, MALFORMED};
use rights::unvested;

record! { Terms {
    end_ms: u64 = "endMs",
    /// What of it lies here beyond this is the beneficiary's at any time.
    total: Amount = "total",
    cliff_ms: u64 = "cliffMs",
    start_ms: u64 = "startMs",
    /// Who may stop it: a person, or an account that several decide about.
    canceller: Option<Id> = "canceller",
    asset: Id = "resourceId",
    beneficiary: Id = "beneficiary",
} }
choice! { Wish {
    Begin = "begin" { terms: Terms = "terms" },
    /// All that has vested, for its beneficiary, whoever asks.
    Claim = "claim" {},
    Cancel = "cancel" {},
} }

const NOTHING: No = No(3);
const NOT_YOURS: No = No(4);

contract::program!(answer);
fn answer(q: &Question) -> Result<Yes, No> {
    let wish: Wish = decode(q.input()).map_err(|_| MALFORMED)?;
    let (at, there) = q.own::<Terms>(b"terms")?;
    let mut yes = Yes::default();
    let (mut t, cancels) = match (wish, there) {
        (Wish::Begin { terms: t }, None) => {
            if t.start_ms > t.cliff_ms || t.cliff_ms > t.end_ms || !t.total.is_u128() {
                return Err(MALFORMED);
            }
            yes.put(at, &t);
            return Ok(yes);
        }
        (Wish::Begin { .. }, Some(_)) | (_, None) => return Err(MALFORMED),
        (Wish::Claim {}, Some(t)) => (t, false),
        (Wish::Cancel {}, Some(t)) => (t, true),
    };
    let row = q.mine(&t.asset)?;
    let has = q.rows[row as usize].amount.low();
    let rest = unvested(t.total.low(), t.start_ms, t.cliff_ms, t.end_ms, q.at_ms).min(has);
    let (n, to) = if cancels {
        let canceller = t.canceller.filter(|who| says(q, who)).ok_or(NOT_YOURS)?;
        // What stays has vested
        t.total = Amount::ZERO;
        t.canceller = None;
        yes.put(at, &t);
        (rest, canceller)
    } else {
        (has - rest, t.beneficiary)
    };
    if n == 0 {
        return Err(NOTHING);
    }
    yes.give(row, n, Goes::One { id: to });
    Ok(yes)
}
