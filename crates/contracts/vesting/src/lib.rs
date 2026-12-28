//! Something that becomes somebody's over time (`rights::unvested` has the proved arithmetic). It takes all of it in when it begins, and counts what it has paid.
//! What anybody sends it beside that is the beneficiary's at once: whoever claims says how much (`more`), and what isn't paid out yet has to stay.
use contract::{choice, decode, record, yes, Amount, Goes, Id, Look, Mine, Needs, No, Question, State, Word, WordExt, MALFORMED};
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
record! { Vesting { paid: Amount = "paid", terms: Terms = "terms", } }
choice! { Wish {
    Begin = "begin" { terms: Terms = "terms" },
    Claim = "claim" { more: Amount = "more" },
    Cancel = "cancel" {},
} }

const NOTHING: No = No(3);
const NOT_YOURS: No = No(4);

contract::program!(needs, run);
fn needs(input: &[u8]) -> Needs {
    Needs::of(350, input)
}
fn run(q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let wish: Wish = decode(q.input(&mine.me)).map_err(|_| MALFORMED)?;
    let there = state.get::<Vesting>(b"vesting")?;
    let mut word = yes();
    let (mut v, more) = match (wish, there) {
        (Wish::Begin { terms: t }, None) => {
            if t.start_ms > t.cliff_ms || t.cliff_ms > t.end_ms || !t.total.is_u128() {
                return Err(MALFORMED);
            }
            word.want(mine.me, t.asset, t.total.low());
            state.set(b"vesting", &Vesting { paid: Amount::ZERO, terms: t })?;
            return Ok(word);
        }
        (Wish::Begin { .. }, Some(_)) | (_, None) => return Err(MALFORMED),
        (Wish::Claim { more }, Some(v)) if more.is_u128() => (v, Some(more.low())),
        (Wish::Claim { .. }, Some(_)) => return Err(MALFORMED),
        (Wish::Cancel {}, Some(v)) => (v, None),
    };
    let t = &mut v.terms;
    let rest = unvested(t.total.low(), t.start_ms, t.cliff_ms, t.end_ms, q.at_ms);
    let (n, to) = if let Some(more) = more {
        let due = (t.total.low() - rest).saturating_sub(v.paid.low());
        v.paid = Amount::from_u128(v.paid.low() + due);
        if more > 0 {
            word.keep(t.asset, t.total.low() - v.paid.low());
        }
        (due.checked_add(more).ok_or(MALFORMED)?, t.beneficiary)
    } else {
        let canceller = t.canceller.filter(|who| q.speaks(who, mine, &mut word)).ok_or(NOT_YOURS)?;
        // What has vested stays the beneficiary's, all of it from now on
        t.total = Amount::from_u128(t.total.low() - rest);
        (t.start_ms, t.cliff_ms, t.end_ms, t.canceller) = (q.at_ms.min(t.start_ms), q.at_ms.min(t.cliff_ms), q.at_ms.min(t.end_ms), None);
        (rest, canceller)
    };
    if n == 0 {
        return Err(NOTHING);
    }
    word.pays_out(q.mine(&mine.me, &v.terms.asset)?, n, Goes::One { id: to });
    state.set(b"vesting", &v)?;
    Ok(word)
}
