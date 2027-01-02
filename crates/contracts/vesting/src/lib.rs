//! Something that becomes somebody's over time (`rights::unvested` has the proved arithmetic). It takes all of it in when it begins, and counts what it has paid.
//! What anybody sends it beside that is the beneficiary's at once: whoever claims says how much (`more`), and what isn't paid out yet has to stay.
use contract::{choice, record, yes, Amount, To, Id, Look, Mine, Needs, No, Question, State, Word, WordExt, MALFORMED};
use rights::{cancel_rest, unvested};

record! { Terms {
    end_ms: u64 = "endMs" as "All of it is theirs from" (time),
    total: Amount = "total" as "How much in all" (sum "resourceId"),
    cliff_ms: u64 = "cliffMs" as "Nothing of it before" (time),
    start_ms: u64 = "startMs" as "Counted from" (time),
    canceller: Option<Id> = "canceller" as "Who may call off the rest",
    asset: Id = "resourceId" as "The asset" (asset),
    beneficiary: Id = "beneficiary" as "Whose it becomes",
} }
record! { Vesting { paid: Amount = "paid" as "Paid out already" (sum "vesting:terms.resourceId"), terms: Terms = "terms", } }
record! {
    /// What one begins with, and so what its id stands for.
    Opening { terms: Terms = "terms", }
}
choice! { Wish {
    Claim = "claim" as "Pay out what has become theirs" { more: Amount = "more" as "And so much that was sent beside it" (sum "vesting:terms.resourceId") },
    Cancel = "cancel" as "Call off what has not become theirs yet" {},
} }

const NOTHING: No = No(3);
const NOT_YOURS: No = No(4);

contract::rows! { ROWS;
    VESTING = "vesting": Vesting,
}
contract::program! { needs, begin, run, first: Opening, input: Wish, rows: ROWS }
fn needs(first: Option<&[u8]>, input: Option<&[u8]>) -> Needs {
    Needs::of(350, first, input)
}
fn begin(Opening { terms: t }: Opening, _: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    if t.start_ms > t.cliff_ms || t.cliff_ms > t.end_ms || !t.total.is_u128() {
        return Err(MALFORMED);
    }
    let mut word = yes();
    word.want(mine.me, t.asset, t.total.low());
    state.set(VESTING, &Vesting { paid: Amount::ZERO, terms: t })?;
    Ok(word)
}
fn run(wish: Wish, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let mut v = state.get::<Vesting>(VESTING)?.ok_or(MALFORMED)?;
    let mut word = yes();
    let more = match wish {
        Wish::Claim { more } if more.is_u128() => Some(more.low()),
        Wish::Claim { .. } => return Err(MALFORMED),
        Wish::Cancel {} => None,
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
        // Never take back what was already paid out (even under a slower clock)
        let rest = cancel_rest(t.total.low(), v.paid.low(), rest);
        // What has vested stays the beneficiary's, all of it from now on
        t.total = Amount::from_u128(t.total.low() - rest);
        (t.start_ms, t.cliff_ms, t.end_ms, t.canceller) = (q.at_ms.min(t.start_ms), q.at_ms.min(t.cliff_ms), q.at_ms.min(t.end_ms), None);
        (rest, canceller)
    };
    if n == 0 {
        return Err(NOTHING);
    }
    word.pays_out(q.mine(&mine.me, &v.terms.asset)?, n, To::Account { owner: to });
    state.set(VESTING, &v)?;
    Ok(word)
}
