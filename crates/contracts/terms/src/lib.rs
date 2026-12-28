//! Something set aside (Spec 28 §13.8), one account for each. It takes all of it in when it begins, and lets it go only as its first words say: to whoever
//! they name, where they allow, for what they ask, no more in a period than they give, until when they hold. What an ask comes to is `conditions`' and how
//! much a period allows `rights`', both proved.
use conditions::{decide, pays_for, Who};
use contract::{choice, decode, names, record, yes, Amount, Cbor, To, Id, Look, Mine, Needs, No, Question, Read, Reader, ShownAsk, State, Word, WordExt, MALFORMED};
use rights::{take, Limit, Used};

/// How many may be named whose word takes it, and how many places one take goes to.
const MAX_TAKERS: usize = 16;
const MAX_PARTS: usize = 16;

names! { Kind { At = "at", For = "for", } }
record! {
    /// Until when others have it: a time, or so long from when it begins.
    Until { ms: u64 = "ms", kind: Kind = "kind", }
}
record! { Period { ms: u64 = "ms", amount: Amount = "amount", } }
record! {
    /// At least `least` of `of` for each begun `per` of what is taken, or for the whole. `form`: paid into an account of this program that begins so.
    Price { form: Option<Box<Form>> = "as", of: Id = "of", per: Option<Amount> = "per", least: Amount = "least", }
}
record! {
    /// The first words of the account that a price is paid into, but for what the offer fills in. `payer`: its taker, and where alone it goes, is whoever pays.
    Form {
        to: Option<Id> = "to",
        bound: bool = "bound",
        payer: bool = "payer",
        price: Option<Price> = "price",
        until: Option<Until> = "until",
        from_ms: u64 = "fromMs",
        period: Option<Period> = "period",
        takers: Option<Vec<Id>> = "takers",
    }
}
record! {
    /// What it begins with, and so what its id stands for.
    Terms {
        of: Id = "of",
        to: Option<Id> = "to",
        bound: bool = "bound",
        owner: Id = "owner",
        price: Option<Price> = "price",
        until: Option<Until> = "until",
        amount: Amount = "amount",
        from_ms: u64 = "fromMs",
        period: Option<Period> = "period",
        takers: Option<Vec<Id>> = "takers",
        reference: Option<Id> = "reference",
    }
}
record! { Taken { all: Amount = "all", latest: Amount = "latest", period: u64 = "period", } }
record! { Aside { used: Taken = "used", terms: Terms = "terms", until_ms: Option<u64> = "untilMs", } }
/// The form inside a price is read and written as it is.
impl Cbor for Box<Form> {
    fn read(r: &mut Reader) -> Read<Self> {
        Form::read(r).map(Box::new)
    }
    fn write(&self, out: &mut Vec<u8>) {
        (**self).write(out);
    }
}
record! { Part { to: Id = "to", amount: Amount = "amount", } }
choice! { Ask {
    Take = "take" { parts: Vec<Part> = "parts", taker: Option<Id> = "taker" },
    Back = "back" { taker: Id = "taker", amount: Amount = "amount" },
} }

/// The terms don't let it through.
const NOT_SO: No = No(3);
const NOT_YOURS: No = No(4);
/// Nothing was set aside here, or all of it is gone.
const NOTHING: No = No(5);
const KEY: &[u8] = b"terms";

contract::program!(needs, begin, run);
fn needs(first: Option<&[u8]>, input: Option<&[u8]>) -> Needs {
    Needs::of(350, first, input)
}

/// An amount that there can be, above nothing.
fn some(n: Amount) -> Result<u128, No> {
    if n.is_u128() && n > Amount::ZERO { Ok(n.low()) } else { Err(MALFORMED) }
}
fn sane_price(price: &Price) -> bool {
    some(price.least).is_ok() && price.per.is_none_or(|per| some(per).is_ok()) && price.form.as_deref().is_none_or(sane_form)
}
fn sane_takers(takers: &Option<Vec<Id>>) -> bool {
    takers.as_ref().is_none_or(|t| t.len() <= MAX_TAKERS)
}
/// What holds for an account and for the form of one.
fn sane_rest(bound: bool, until: &Option<Until>, period: &Option<Period>, price: &Option<Price>, takers: &Option<Vec<Id>>) -> bool {
    (!bound || until.is_some()) && period.as_ref().is_none_or(|p| p.ms > 0 && some(p.amount).is_ok()) && price.as_ref().is_none_or(sane_price) && sane_takers(takers)
}
fn sane_form(f: &Form) -> bool {
    (!f.payer || f.takers.is_none() && f.to.is_none()) && sane_rest(f.bound, &f.until, &f.period, &f.price, &f.takers)
}

fn begin(first: &[u8], q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let t: Terms = decode(first).map_err(|_| MALFORMED)?;
    let amount = some(t.amount)?;
    // What begins takes no ask in the same entry: who has it is said before anybody takes from it
    let asked = q.asks.iter().any(|a| a.at == mine.me && a.input.is_some());
    // The owner is no taker of their own: what a taker hands back comes to the owner, bound or not
    let own = t.takers.as_ref().is_some_and(|list| list.contains(&t.owner));
    if asked || own || !sane_rest(t.bound, &t.until, &t.period, &t.price, &t.takers) {
        return Err(MALFORMED);
    }
    let until_ms = t.until.as_ref().map(|u| match u.kind {
        Kind::At => u.ms,
        Kind::For => q.at_ms.saturating_add(u.ms),
    });
    let mut word = yes();
    word.want(mine.me, t.of, amount);
    state.set(KEY, &Aside { used: Taken { all: Amount::ZERO, latest: Amount::ZERO, period: 0 }, terms: t, until_ms })?;
    Ok(word)
}

fn run(input: &[u8], q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let ask: Ask = decode(input).map_err(|_| MALFORMED)?;
    let mut aside = state.get::<Aside>(KEY)?.ok_or(NOTHING)?;
    let t = &aside.terms;
    let mut word = yes();
    let (amount, all) = (t.amount.low(), aside.used.all.low());
    let base = conditions::Terms {
        bound: t.bound,
        from_ms: t.from_ms,
        until_ms: aside.until_ms,
        price: t.price.as_ref().map(|p| conditions::Price { least: p.least.low(), per: p.per.map_or(amount, |per| per.low()) }),
    };
    // Where it goes, and how much to each
    let (parts, by, who) = match ask {
        Ask::Back { taker: by, amount } => {
            let speaks = t.takers.as_ref().is_some_and(|list| list.contains(&by)) && q.speaks(&by, mine, &mut word);
            (vec![Part { to: t.owner, amount }], Some(by), Who::Back { speaks })
        }
        Ask::Take { parts, taker: by } if by == Some(t.owner) => {
            if !q.speaks(&t.owner, mine, &mut word) {
                return Err(NOT_YOURS);
            }
            (parts, by, Who::Owner)
        }
        Ask::Take { parts, taker: by } => {
            let named = t.takers.as_ref().is_none_or(|list| by.is_some_and(|by| list.contains(&by)));
            let speaks = named && by.is_none_or(|by| q.speaks(&by, mine, &mut word));
            // Where it says a place, others have it go there, or back
            let fits = t.to.is_none_or(|only| parts.iter().all(|p| p.to == only || p.to == t.owner));
            (parts, by, Who::Other { speaks, fits, fixed: t.to.is_some() })
        }
    };
    let other = matches!(who, Who::Other { .. });
    if parts.is_empty() || parts.len() > MAX_PARTS {
        return Err(MALFORMED);
    }
    // It is one take of all of them: one price, and one place in the period
    let mut n = 0u128;
    for part in &parts {
        n = n.checked_add(some(part.amount)?).ok_or(MALFORMED)?;
    }
    let goes = decide(&base, q.at_ms, who, amount - all, n).ok_or(NOT_SO)?;
    // What others take counts for the period
    let used = if other {
        let limit = Limit { total: amount, once: u128::MAX, each: t.period.as_ref().map_or(u128::MAX, |p| p.amount.low()), period_ms: t.period.as_ref().map_or(0, |p| p.ms) };
        let used = take(&limit, &Used { all, period: aside.used.period, latest: aside.used.latest.low() }, q.at_ms, n).ok_or(NOT_SO)?;
        Taken { all: Amount::from_u128(used.all), latest: Amount::from_u128(used.latest), period: used.period }
    } else {
        Taken { all: Amount::from_u128(all + n), latest: aside.used.latest, period: aside.used.period }
    };
    if let Some(price) = t.price.as_ref().filter(|_| goes.price > 0) {
        match price.form.as_deref() {
            None => word.want(t.owner, price.of, goes.price),
            Some(form) => paid_as(q, mine, t, price.of, form, goes.price, by, &parts)?,
        }
    }
    let row = q.mine(&mine.me, &t.of)?;
    for Part { to, amount } in parts {
        if goes.owed || to == t.owner {
            word.pays_out(row, amount.low(), To::Account { owner: to });
        } else {
            word.spends(row, amount.low(), To::Account { owner: to });
        }
    }
    word.keep(t.of, amount - used.all.low());
    aside.used = used;
    if aside.used.all.low() == amount {
        state.drop(KEY);
    } else {
        state.set(KEY, &aside)?;
    }
    Ok(word)
}

fn halves(id: &Id) -> (u128, u128) {
    let half = |from: usize| id[from..from + 16].iter().fold(0, |n, byte| n << 8 | u128::from(*byte));
    (half(0), half(16))
}
/// The price is paid into an account: the deal has to begin one of this very program for the owner, with exactly the price, for this account, and the rest as
/// the form says. Its own first words want the money, so the offer wants none. `by`: whoever pays, who has spoken.
#[allow(clippy::too_many_arguments)]
fn paid_as(q: &Question, mine: &Mine, t: &Terms, of: Id, form: &Form, price: u128, by: Option<Id>, parts: &[Part]) -> Result<(), No> {
    let program = q.asks.iter().find(|a| a.at == mine.me).ok_or(MALFORMED)?.program;
    let payer = if form.payer { Some(by.ok_or(NOT_YOURS)?) } else { None };
    let begins = |a: &ShownAsk| a.first.as_ref().filter(|_| a.program == program).and_then(|f| decode::<Terms>(&f.input).ok());
    // What goes from here counts for no account of the same owner that the deal begins: the owner's own money would pay the owner
    if q.asks.iter().any(|a| parts.iter().any(|p| p.to == a.at) && begins(a).is_some_and(|b| b.owner == t.owner)) {
        return Err(NOT_SO);
    }
    let paid = q.asks.iter().any(|a| {
        begins(a).is_some_and(|b| {
            let Some(reference) = b.reference else { return false };
            pays_for(halves(&reference), halves(&mine.me), b.amount.low(), price)
                && b == Terms {
                    of,
                    to: payer.or(form.to),
                    bound: form.bound,
                    owner: t.owner,
                    price: form.price.clone(),
                    until: form.until.clone(),
                    amount: Amount::from_u128(price),
                    from_ms: form.from_ms,
                    period: form.period.clone(),
                    takers: payer.map(|p| vec![p]).or_else(|| form.takers.clone()),
                    reference: b.reference,
                }
        })
    });
    if paid { Ok(()) } else { Err(NOT_SO) }
}
