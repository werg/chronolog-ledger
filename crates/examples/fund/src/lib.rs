//! A fund's money, for which somebody's strategy trades. The strategy is a program of its own that stands below the fund, at `strategies/<its hash>`, and only the fund asks it.
//!
//! It is told what is brought, what the fund holds and a number of whoever brings it, and says two amounts. All else is done here, so by the fund: who is paid, out of
//! what, and who may take money out or have another strategy trade.
//!
//! **Its law.** A fund can name a law that each strategy has to keep, and who checks that. Then one trades only once more of them say so than may lie, and as many stop it
//! for good. Nobody needs a strategy to get the money out.
use contract::{
    choice, decode, record, sha256, statement_type, yes, AdmitParts, Cbor, ChildAsk, ChildBegins, Id, Look, Mine, NeedsWithParts, No, PartAnswer, Question, State, TestedLaw, To, Word, WordExt, MALFORMED,
};

record! {
    /// What a strategy has to keep (Chronolog's `lawId`), and who says whether it does.
    /// When `checkers` is empty and `liars == 0`, Chronolog's authority `shown` register (`state.law_shown`, C5) decides.
    Law { law: Id = "law" as "The law that a strategy has to keep", liars: u32 = "liars" as "So many of the checkers may lie", checkers: Vec<Id> = "checkers" as "Who checks proofs", }
}
record! {
    /// One runtime-tested `'answer'` law for `TradesUnder` (C5 part 3).
    TestedLawSpec { law: Option<Id> = "law", module: Id = "module", }
}
record! {
    /// `of`: what the law calls ku, and corn. `owner`: who may take money out and choose the strategy, a person or an account about which several decide.
    Fund { of: Vec<Id> = "of" as "The two assets" (asset), law: Option<Law> = "law" as "The law that a strategy has to keep", owner: Id = "owner" as "Who may take money out and choose the strategy", }
}
/// That a program keeps the law: which proof was checked, and the marks of that run, which nobody knows who hasn't run it.
const KEEPS: &str = "chronolog-ledger/example/keeps-law/v1";
record! { Keeps { law: Id = "law", marks: Id = "marks", proof: Id = "proof", program: Id = "program", } }
/// That it doesn't, whatever was said before.
const BREAKS: &str = "chronolog-ledger/example/breaks-law/v1";
record! { Breaks { law: Id = "law", program: Id = "program", } }

record! {
    /// What one begins with, and so what its id stands for.
    Opening { terms: Fund = "terms", }
}
choice! { Wish {
    /// Money for the fund to trade with, which comes with this entry or came before. What it wasn't asked to count, it doesn't trade with.
    Put = "put" as "Count money for the fund" { side: u32 = "side" as "Which of the two assets, counted from zero" (item "fund:of"), amount: u64 = "amount" as "How much, in its smallest units" },
    /// `units`: what the strategy may take of the entry's fuel.
    Deal = "deal" as "Trade with the fund" { note: u64 = "note" as "A number for the strategy", side: u32 = "side" as "Which of the two is given, counted from zero" (item "fund:of"), least: u64 = "least" as "At least so much of the other, in its smallest units", payee: Id = "payee" as "Who gets it", units: u32 = "units" as "What the strategy may use of the fuel", brings: u64 = "brings" as "So much is given, in its smallest units", program: Id = "program" as "The strategy" },
    Withdraw = "withdraw" as "Take money out of the fund" { side: u32 = "side" as "Which of the two assets, counted from zero" (item "fund:of"), payee: Id = "payee" as "Who gets it", amount: u64 = "amount" as "How much, in its smallest units" },
    /// `begins`: it never stood below this fund before.
    Trades = "trades" as "Choose the strategy that trades" { begins: bool = "begins" as "It is new here", program: Id = "program" as "The strategy" },
    /// Have a strategy trade under Chronolog C5 child-topic `laws` and/or runtime-`tested` `'answer'` laws.
    TradesUnder = "tradesUnder" as "Choose the strategy that trades, and its laws" { laws: Vec<Id> = "laws", begins: bool = "begins" as "It is new here", tested: Vec<TestedLawSpec> = "tested" as "Laws that are tested as it runs", program: Id = "program" as "The strategy" },
    /// Another law from now on, or none. No strategy trades until one is chosen again.
    Under = "under" as "Set the law that strategies have to keep" { under: Option<Law> = "under" as "The law, or none" },
    Stop = "stop" as "Stop a strategy that broke the law" { program: Id = "program" as "The strategy" },
} }
contract::rows! { ROWS;
    FUND = "fund": Fund as "The fund",
    HAS = "has": Vec<u64> as "What it holds of its two assets, as it counted it",
    STRATEGY = "strategy": Id as "The strategy that trades",
    stopped_key(id) = "stopped/": u64 as "A strategy that broke a law",
}
/// Where it stands that this program was found to break this law.
fn stopped(law: &Law, program: &Id) -> Vec<u8> {
    stopped_key(&sha256(&[law.law, *program].concat()))
}

const NO_DEAL: No = No(3);
const TOO_LITTLE: No = No(4);
const NOT_YOURS: No = No(5);
const NOT_THERE: No = No(6);
const NOT_CHECKED: No = No(7);

contract::program_with_parts! { &["strategies/*"], needs, begin, admit, settle, first: Opening, input: Wish, rows: ROWS, statements: { KEEPS => Keeps, BREAKS => Breaks } }

fn place(program: &Id) -> String {
    format!("strategies/{}", program.iter().map(|b| format!("{b:02x}")).collect::<String>())
}
/// How long a change of a strategy would stand announced. The fund never changes one: it takes another.
const NOTICE_MS: u64 = 600_000;
/// What one may take that begins and isn't asked anything yet: the 300 that it says (`crates/examples/strategy`), and some 50 for asking it that.
const BEGINS: u32 = 400;

fn needs(first: Option<&[u8]>, input: Option<&[u8]>) -> NeedsWithParts {
    let (begun, input) = (first.map_or(0, <[u8]>::len), input.unwrap_or(&[]));
    let ask = |program: Id, fuel: u32, begins| ChildAsk { topic: place(&program), program, fuel: fuel.into(), input: Vec::new(), begins };
    let asks = match decode(input) {
        Ok(Wish::Deal { program, units, .. }) => vec![ask(program, units, None)],
        Ok(Wish::Trades { program, begins: true }) => vec![ask(program, BEGINS, Some(ChildBegins::new(Vec::new(), NOTICE_MS)))],
        Ok(Wish::TradesUnder { program, begins: true, laws, tested }) => {
            let tested = tested.into_iter().map(|t| TestedLaw { law: t.law, module: t.module }).collect();
            vec![ask(program, BEGINS, Some(ChildBegins::new(Vec::new(), NOTICE_MS).with_laws(laws).with_tested(tested)))]
        }
        _ => Vec::new(),
    };
    NeedsWithParts { fuel: 900 + (begun + input.len()) as u64, signers: Vec::new(), asks }
}

fn has(state: &State) -> Result<[u64; 2], No> {
    let has = state.get::<Vec<u64>>(HAS)?.ok_or(MALFORMED)?;
    has.try_into().map_err(|_| MALFORMED)
}
fn side_of(side: u32) -> Result<usize, No> {
    usize::try_from(side).ok().filter(|i| *i < 2).ok_or(MALFORMED)
}

fn admit(wish: Wish, _: &Question, _: &Mine, state: &State) -> Result<AdmitParts, No> {
    let Wish::Deal { program, note, side, brings, .. } = wish else { return Ok(AdmitParts::default()) };
    if state.get::<Id>(STRATEGY)? != Some(program) {
        return Err(NO_DEAL);
    }
    let [ku, corn] = has(state)?;
    let mut puts = [0; 2];
    puts[side_of(side)?] = brings;
    // The bytes of the law (`specs/Promise.antt` of the strategy)
    let given = [puts[0], puts[1], ku, corn, note].iter().flat_map(|n| n.to_le_bytes()).collect();
    Ok(AdmitParts { each: vec![(place(&program), given)], ..AdmitParts::default() })
}

/// Whether more of the checkers than may lie have signed one such statement.
fn enough<T: Cbor>(q: &Question, law: &Law, kind: &str, about: impl Fn(T) -> bool) -> bool {
    let kind = statement_type(kind);
    q.statements.iter().any(|s| {
        s.core.type_id == kind && law.checkers.iter().filter(|c| s.core.signers.contains(c)).count() > law.liars as usize && decode(&s.core.payload).is_ok_and(&about)
    })
}
fn sound(law: &Law) -> bool {
    (law.checkers.is_empty() && law.liars == 0)
        || (law.checkers.len() <= 64 && law.checkers.windows(2).all(|two| two[0] < two[1]) && law.checkers.len() > law.liars as usize)
}

fn begin(Opening { terms }: Opening, _: &Question, _: &Mine, state: &mut State) -> Result<Word, No> {
    if terms.of.len() != 2 || terms.of[0] == terms.of[1] || !terms.law.as_ref().is_none_or(sound) {
        return Err(MALFORMED);
    }
    state.set(FUND, &terms)?;
    state.set(HAS, &vec![0u64, 0])?;
    Ok(yes())
}
fn settle(wish: Wish, q: &Question, mine: &Mine, _: &[u8], below: &[PartAnswer], state: &mut State) -> Result<Word, No> {
    let (mut said, mut fund) = (yes(), state.get::<Fund>(FUND)?.ok_or(MALFORMED)?);
    let owners = |fund: &Fund, said: &mut Word| if q.speaks(&fund.owner, mine, said) { Ok(()) } else { Err(NOT_YOURS) };
    match wish {
        Wish::Put { side, amount } => {
            let (i, mut holds) = (side_of(side)?, has(state)?);
            holds[i] = holds[i].checked_add(amount).filter(|_| amount > 0).ok_or(MALFORMED)?;
            state.set(HAS, &holds.to_vec())?;
            said.keep(fund.of[i], holds[i].into());
        }
        Wish::Deal { side, least, payee, brings, .. } => {
            let i = side_of(side)?;
            let word = |at: usize| below.first().and_then(|b| b.answer.get(at..at + 8)).map(|b| u64::from_le_bytes(b.try_into().expect("8 bytes"))).ok_or(NO_DEAL);
            let gets = [word(0)?, word(8)?];
            if gets == [0, 0] { return Err(NO_DEAL); }
            if gets[1 - i] < least { return Err(TOO_LITTLE); }
            said.want(mine.me, fund.of[i], brings.into());
            let mut holds = has(state)?;
            for (side, get) in gets.into_iter().enumerate() {
                if get > holds[side] { return Err(NOT_THERE); }
                holds[side] -= get;
                if get > 0 {
                    said.spends(q.mine(&mine.me, &fund.of[side])?, get.into(), To::Account { owner: payee });
                }
            }
            holds[i] = holds[i].checked_add(brings).ok_or(MALFORMED)?;
            state.set(HAS, &holds.to_vec())?;
        }
        Wish::Withdraw { side, payee, amount } => {
            owners(&fund, &mut said)?;
            let (i, mut holds) = (side_of(side)?, has(state)?);
            if amount == 0 || amount > holds[i] { return Err(NOT_THERE); }
            holds[i] -= amount;
            state.set(HAS, &holds.to_vec())?;
            said.spends(q.mine(&mine.me, &fund.of[i])?, amount.into(), To::Account { owner: payee });
        }
        Wish::Trades { program, .. } => {
            owners(&fund, &mut said)?;
            if let Some(law) = &fund.law {
                if state.has(&stopped(law, &program)) {
                    return Err(NOT_CHECKED);
                }
                let ok = if law.checkers.is_empty() {
                    state.law_shown(&program, &law.law)
                } else {
                    enough(q, law, KEEPS, |x: Keeps| x.law == law.law && x.program == program)
                };
                if !ok {
                    return Err(NOT_CHECKED);
                }
            }
            state.set(STRATEGY, &program)?;
        }
        Wish::TradesUnder { program, laws, tested, .. } => {
            owners(&fund, &mut said)?;
            if let Some(law) = &fund.law {
                if state.has(&stopped(law, &program)) {
                    return Err(NOT_CHECKED);
                }
                let ok = if law.checkers.is_empty() {
                    let is_tested = tested.iter().any(|t| t.law == Some(law.law));
                    let is_bound = laws.contains(&law.law);
                    if !is_tested && !is_bound {
                        false
                    } else {
                        is_tested || state.law_shown(&program, &law.law)
                    }
                } else {
                    enough(q, law, KEEPS, |x: Keeps| x.law == law.law && x.program == program)
                };
                if !ok {
                    return Err(NOT_CHECKED);
                }
            }
            state.set(STRATEGY, &program)?;
        }
        Wish::Under { under: law } => {
            owners(&fund, &mut said)?;
            if !law.as_ref().is_none_or(sound) { return Err(MALFORMED); }
            fund.law = law;
            state.set(FUND, &fund)?;
            state.drop(STRATEGY);
        }
        Wish::Stop { program } => {
            let law = fund.law.as_ref().filter(|law| enough(q, law, BREAKS, |x: Breaks| x.law == law.law && x.program == program)).ok_or(NOT_CHECKED)?;
            state.set(&stopped(law, &program), &q.at_ms)?;
            if state.get::<Id>(STRATEGY)? == Some(program) {
                state.drop(STRATEGY);
            }
        }
    }
    Ok(said)
}
