//! Something that becomes somebody's over time (`rights::unvested` has the proved arithmetic).
use contract::account::says;
use contract::{choice, decode, record, yes, Amount, Goes, Id, Look, Mine, Needs, No, Question, Said, SaidExt, State, MALFORMED};
use rights::unvested;

record! { Terms {
    end_ms: u64 = "endMs",
    total: Amount = "total",
    cliff_ms: u64 = "cliffMs",
    start_ms: u64 = "startMs",
    canceller: Option<Id> = "canceller",
    asset: Id = "resourceId",
    beneficiary: Id = "beneficiary",
} }
choice! { Wish {
    Begin = "begin" { terms: Terms = "terms" },
    Claim = "claim" {},
    Cancel = "cancel" {},
} }

const NOTHING: No = No(3);
const NOT_YOURS: No = No(4);

contract::program!(needs, run);
fn needs(input: &[u8]) -> Needs {
    Needs::of(350, input)
}
fn run(q: &Question, mine: &Mine, state: &mut State) -> Result<Said, No> {
    let wish: Wish = decode(q.input(&mine.me)).map_err(|_| MALFORMED)?;
    let there = state.get::<Terms>(b"terms")?;
    let mut said = yes();
    let (mut t, cancels) = match (wish, there) {
        (Wish::Begin { terms: t }, None) => {
            if t.start_ms > t.cliff_ms || t.cliff_ms > t.end_ms || !t.total.is_u128() {
                return Err(MALFORMED);
            }
            state.set(b"terms", &t)?;
            return Ok(said);
        }
        (Wish::Begin { .. }, Some(_)) | (_, None) => return Err(MALFORMED),
        (Wish::Claim {}, Some(t)) => (t, false),
        (Wish::Cancel {}, Some(t)) => (t, true),
    };
    let row = q.mine(&mine.me, &t.asset)?;
    let has = q.rows[row as usize].amount.low();
    let rest = unvested(t.total.low(), t.start_ms, t.cliff_ms, t.end_ms, q.at_ms).min(has);
    let (n, to) = if cancels {
        let canceller = t.canceller.filter(|who| says(q, mine, who)).ok_or(NOT_YOURS)?;
        t.total = Amount::ZERO;
        t.canceller = None;
        state.set(b"terms", &t)?;
        (rest, canceller)
    } else {
        (has - rest, t.beneficiary)
    };
    if n == 0 {
        return Err(NOTHING);
    }
    said.give(row, n, Goes::One { id: to });
    Ok(said)
}
