//! What a fund does whoever trades for it: who is paid, out of what, and who may take money out or put in another strategy. The strategy says two amounts alone.
use contract::account::says;
use contract::{choice, decode, record, Goes, Id, Look, No, Question, Yes, MALFORMED};

record! { Fund {
    /// What the law calls ku, and corn.
    of: Vec<Id> = "of",
    /// Who may take money out and change the strategy: a person, or an account about which several decide.
    owner: Id = "owner",
} }
choice! { Wish {
    Begin = "begin" { terms: Fund = "terms" },
    /// So much of one for at least so much of the other. `side`: which one they bring. `note`: a number for the strategy.
    Deal = "deal" { note: u64 = "note", side: u32 = "side", least: u64 = "least", payee: Id = "payee", brings: u64 = "brings" },
    Withdraw = "withdraw" { side: u32 = "side", payee: Id = "payee", amount: u64 = "amount" },
    /// Another strategy from now on, and other laws if some are named. The ledger lets in only one that keeps the laws it is under then. It counts at once: the
    /// money is the owner's alone, and whoever trades names the least they want.
    Change = "change" { laws: Option<Id> = "laws", program: Id = "program" },
} }

pub const NO_DEAL: No = No(3);
const TOO_LITTLE: No = No(4);
const NOT_YOURS: No = No(5);
const NOT_THERE: No = No(6);

/// `strategy`: what whoever brings `ku` and `corn` gets of each, when the fund holds so much of them.
pub fn answer(q: &Question, strategy: impl Fn([u64; 5]) -> Result<[u64; 2], No>) -> Result<Yes, No> {
    let wish: Wish = decode(q.input()).map_err(|_| MALFORMED)?;
    let (at, there) = q.own::<Fund>(b"fund")?;
    let mut yes = Yes::default();
    let fund = match (&wish, there) {
        (Wish::Begin { terms: fund }, None) if fund.of.len() == 2 && fund.of[0] != fund.of[1] => {
            yes.put(at, fund);
            return Ok(yes);
        }
        (Wish::Begin { .. }, _) | (_, None) => return Err(MALFORMED),
        (_, Some(fund)) => fund,
    };
    let holds = |side: usize| -> Result<(u32, u64), No> {
        let row = q.mine(&fund.of[side])?;
        Ok((row, u64::try_from(q.rows[row as usize].amount.low()).unwrap_or(u64::MAX)))
    };
    match wish {
        Wish::Begin { .. } => return Err(MALFORMED),
        Wish::Deal { note, side, least, payee, brings } => {
            let i = usize::try_from(side).ok().filter(|i| *i < 2).ok_or(MALFORMED)?;
            let held = [holds(0)?, holds(1)?];
            let mut puts = [0; 2];
            puts[i] = brings;
            let gets = strategy([puts[0], puts[1], held[0].1, held[1].1, note])?;
            if gets == [0, 0] {
                return Err(NO_DEAL);
            }
            if gets[1 - i] < least {
                return Err(TOO_LITTLE);
            }
            yes.want(fund.of[i], brings.into());
            for ((row, has), gets) in held.into_iter().zip(gets) {
                if gets > has {
                    return Err(NOT_THERE);
                }
                yes.give(row, gets.into(), Goes::One { id: payee });
            }
        }
        Wish::Withdraw { side, payee, amount } => {
            if !says(q, &fund.owner) {
                return Err(NOT_YOURS);
            }
            let (row, has) = holds(usize::try_from(side).ok().filter(|i| *i < 2).ok_or(MALFORMED)?)?;
            if amount == 0 || amount > has {
                return Err(NOT_THERE);
            }
            yes.give(row, amount.into(), Goes::One { id: payee });
        }
        Wish::Change { laws, program } => {
            if !says(q, &fund.owner) {
                return Err(NOT_YOURS);
            }
            yes.becomes = Some(program);
            yes.laws = laws;
        }
    }
    Ok(yes)
}
