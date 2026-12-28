//! Contracts below the money book (Spec 04 §2, Spec 07 §7.2).
//!
//! A contract is a Chronolog batch program at `book/state/<id>`. It reads and writes its own state
//! directly via Chronolog's host words, receives `Question` (`all`) and `Mine` (`each`) from the book, and
//! answers with a `Word` or refuses with `no:<number>`.
use crate::cbor::place;
use crate::ids::{account_id, asset_principal, sha256, Amount, DomainId, First, Id};
use crate::rows::{standing_ok, Go, Goes, Laid, Row, Source, To, Want, MAX_TAKES, MAX_WANTS};
use crate::state::{require, OrRefuse, Rule};
use crate::supply::{strictly_sorted, Definitions, Supply};
use crate::topics::{How, Uses};
use crate::types::{Deal, Definition, StatementCore};
use crate::{choice, record};
use alloc::{collections::BTreeMap, rc::Rc, vec::Vec};

/// How many accounts an entry may ask, each once.
pub const MAX_ASKS: usize = 16;
/// How many rows of other states / pays / lays all asks of an entry may name together.
pub const MAX_ASKED_ROWS: usize = 64;
/// Per-ask bound for lays, pays, reads, and maxGives.
pub const MAX_OF_ASK: usize = 16;
pub const MAX_INPUT_BYTES: usize = 16 * 1024;
pub const MAX_KEY_BYTES: usize = 64;
pub const MAX_VALUE_BYTES: usize = 4096;

record! {
    /// A row of *another* thing's state (`at` is always another thing — contracts read their own state directly).
    StateKey { at: Id = "at", key: Rc<[u8]> = "key", }
}
record! {
    /// An account that the answer may pay in this asset. None: the thing itself.
    Pays { of: Id = "of", to: Option<Id> = "to", }
}
record! {
    /// Per-asset spend ceiling for an ask (Spec 18 §6).
    GivesCap { of: Id = "of", max: Amount = "max", }
}
record! {
    /// What a program below is asked its bound of: what it begins with, if it begins, and what is wanted of it.
    Told { first: Option<Rc<[u8]>> = "first", input: Option<Rc<[u8]>> = "input", }
}
record! {
    /// What begins an account where it is asked: with the program of the ask, all that its id is the hash of.
    Begins { salt: Id = "salt", input: Rc<[u8]> = "input", }
}
record! {
    /// An account with a program that a `Deal` asks (Spec 04 §2).
    Ask {
        at: Id = "at",
        fuel: u32 = "fuel",
        lays: u32 = "lays",
        pays: Vec<Pays> = "pays",
        /// It begins here. Then `at` is the hash of the program, the salt and the input.
        first: Option<Begins> = "first",
        /// What is wanted of it. None only where it begins and that is all.
        input: Option<Rc<[u8]>> = "input",
        reads: Vec<StateKey> = "reads",
        /// Hash of the optional private blob in `BookInput.brings` handed only to this contract.
        brings: Option<Id> = "brings",
        /// Program hash agreed to by the asker (enforced by Chronolog's runner).
        program: Id = "program",
        max_gives: Option<Vec<GivesCap>> = "maxGives",
        for_signers: Option<Vec<Id>> = "forSigners",
    }
}

record! {
    /// What a deal takes from. Nobody is told how much there is: what a contract says must not change when somebody pays in more.
    ShownRow { laid: Option<Laid> = "laid", owner: Id = "owner", resource_id: Id = "resourceId", }
}
record! { ShownTake { by: Id = "by", to: Goes = "to", row: u32 = "row", laid: Option<Laid> = "laid", owed: bool = "owed", amount: Amount = "amount", } }
record! { ShownRead { at: Id = "at", key: Rc<[u8]> = "key", value: Option<Rc<[u8]>> = "value", } }
record! { ShownStatement { id: Id = "id", core: StatementCore = "core", } }
record! { ShownAsk { at: Id = "at", first: Option<Begins> = "first", input: Option<Rc<[u8]>> = "input", program: Id = "program", } }
record! { ShownDefinition { id: Id = "id", definition: Definition = "definition", } }

record! {
    /// What `book` tells all contracts alike, in `admitted.all` (Spec 04 §3). What the entry is shown of other logs isn't in it: Chronolog's runner gives that to every program itself.
    Question {
        tx: Id = "tx",
        log: Id = "log",
        asks: Vec<ShownAsk> = "asks",
        at_ms: u64 = "atMs",
        plan: Id = "plan",
        rows: Vec<ShownRow> = "rows",
        takes: Vec<ShownTake> = "takes",
        wants: Vec<Want> = "wants",
        domain: DomainId = "domain",
        defined: Vec<ShownDefinition> = "defined",
        statements: Vec<ShownStatement> = "statements",
    }
}
record! {
    /// Per-contract context sent from `book` in `admitted.each` (Spec 04 §3).
    Mine {
        me: Id = "me",
        reads: Vec<ShownRead> = "reads",
        brings: Option<Rc<[u8]>> = "brings",
        signers: Vec<Id> = "signers",
    }
}

record! {
    /// So much of a row goes to somebody, by the thing's word. `owed`: it is theirs already, and pays for nothing that is asked for them.
    Gives { to: Goes = "to", row: u32 = "row", laid: Option<Laid> = "laid", owed: bool = "owed", amount: Amount = "amount", }
}
record! {
    /// At least so much of this asset is left with the thing once the deal is through.
    Keep { of: Id = "of", amount: Amount = "amount", }
}
choice! {
    /// How far a word goes beyond its own account.
    Agrees {
        No = "no" {},
        /// Whoever may decide everything about this account has, and agrees to the whole deal.
        Deal = "deal" {},
        /// It has looked at what these accounts are asked here, and it is what it wants.
        To = "to" { accounts: Vec<Id> = "accounts" },
    }
}
record! {
    /// Contract's positive answer handed back to `book` in `judged.up` (Spec 04 §3).
    /// What it keeps it writes in its own topic itself.
    Word {
        gives: Vec<Gives> = "gives",
        keeps: Vec<Keep> = "keeps",
        wants: Vec<Want> = "wants",
        agrees: Agrees = "agrees",
        /// Whose agreement this word rests on. Each is asked before it.
        relies: Vec<Id> = "relies",
    }
}

impl Question {
    /// What the entry tells the account `me`. Empty where it only begins.
    pub fn input(&self, me: &Id) -> &[u8] {
        self.asks.iter().find(|a| a.at == *me).and_then(|a| a.input.as_deref()).unwrap_or(&[])
    }
}
impl ShownRow {
    pub fn of(r: &Row) -> Self {
        Self { laid: r.laid.clone(), owner: r.owner, resource_id: r.what }
    }
}
impl ShownTake {
    pub fn of(t: &Go) -> Self {
        let to = match t.to {
            To::One(id) => Goes::One { id },
            To::Supply(Supply { resource_id, unit }) => Goes::Supply { unit, resource_id },
        };
        Self { by: t.by, to, row: place(t.row), laid: t.laid.clone(), owed: t.owed, amount: Amount::from_u128(t.n) }
    }
}

/// The number that the `j`th row which ask `i` lays has among all of the transaction.
pub fn laid_place(i: usize, j: usize) -> u32 {
    place(MAX_TAKES + MAX_OF_ASK * i + j)
}

/// Whether no account is asked twice. Chronolog has no answer to one that is.
pub fn asks_once(deal: &Deal) -> bool {
    !deal.asks.iter().enumerate().any(|(i, x)| deal.asks[..i].iter().any(|y| y.at == x.at))
}
/// Whether an ask that begins an account names it by what it begins with.
fn begins_well(x: &Ask) -> bool {
    x.first.as_ref().is_none_or(|f| {
        f.input.len() <= MAX_INPUT_BYTES && account_id(&First { salt: f.salt, input: f.input.clone(), program: x.program }) == x.at
    })
}

/// Stage 1: shape validation of all `asks` in a `Deal`.
pub fn check_shapes(deal: &Deal) -> Rule<()> {
    let once = |x: &Ask, key: &StateKey, before: &[StateKey]| {
        (1..=MAX_KEY_BYTES).contains(&key.key.len()) && x.at != key.at && !before.contains(key)
    };
    let formed = |x: &Ask| {
        x.input.as_ref().is_none_or(|input| input.len() <= MAX_INPUT_BYTES)
            && (x.input.is_some() || x.first.is_some())
            && begins_well(x)
            && x.lays as usize <= MAX_OF_ASK
            && x.pays.len() <= MAX_OF_ASK
            && x.reads.len() <= MAX_OF_ASK
            && x.reads.iter().enumerate().all(|(j, key)| once(x, key, &x.reads[..j]))
            && x.max_gives.as_ref().is_none_or(|caps| {
                caps.len() <= MAX_OF_ASK
                    && caps.windows(2).all(|w| w[0].of < w[1].of)
                    && caps.iter().all(|c| c.max.is_u128())
            })
            && x.for_signers.as_ref().is_none_or(|fs| strictly_sorted(fs) && fs.iter().all(|id| deal.signers.contains(id)))
    };
    let rows: usize = deal.asks.iter().map(|x| x.lays as usize + x.pays.len() + x.reads.len()).sum();
    require(deal.asks.iter().all(formed) && asks_once(deal) && rows <= MAX_ASKED_ROWS, "ask:malformed")
}

/// Match `BookInput.brings` blobs against `ask.brings` hashes in ask order.
pub fn resolve_brings(deal: &Deal, brings: &[Rc<[u8]>]) -> Rule<Vec<Option<Rc<[u8]>>>> {
    let mut out = Vec::with_capacity(deal.asks.len());
    let mut at = 0usize;
    for ask in &deal.asks {
        match ask.brings {
            None => out.push(None),
            Some(expected) => {
                let blob = brings.get(at).or_refuse("ask:malformed")?;
                require(sha256(blob) == expected, "ask:malformed")?;
                out.push(Some(blob.clone()));
                at += 1;
            }
        }
    }
    require(at == brings.len(), "ask:malformed")?;
    Ok(out)
}

/// What all contract answers come to.
#[derive(Default)]
pub struct Heard {
    pub takes: Vec<Go>,
    pub wants: Vec<Want>,
    /// For each ask, whom it speaks for and what it said must be left.
    pub agrees: Vec<(Id, Agrees)>,
    pub keeps: Vec<(Id, Keep)>,
}

/// The most accounts that a word can name as agreed to or relied on: as many as there are others to ask.
const MAX_NAMED_IN_WORD: usize = MAX_ASKS;

fn is_formed(word: &Word) -> bool {
    let Word { gives, keeps, wants, agrees, relies } = word;
    let some = |n: &Amount| *n > Amount::ZERO && n.is_u128();
    let laid = |l: &Laid| l.lanes.is_none() && l.standing.as_ref().is_none_or(standing_ok);
    let goes = |t: &Gives| match &t.to {
        Goes::One { .. } => true,
        Goes::Supply { .. } => t.laid.is_none(),
    };
    let owed = |t: &Gives| !t.owed || t.to.supply().is_none();
    let named = |ids: &[Id]| ids.len() <= MAX_NAMED_IN_WORD && strictly_sorted(ids);
    gives.len() <= MAX_TAKES
        && gives.iter().all(|t| some(&t.amount) && goes(t) && owed(t) && t.laid.as_ref().is_none_or(laid))
        && wants.len() <= MAX_WANTS
        && wants.iter().all(|w| some(&w.n))
        && keeps.len() <= MAX_WANTS
        && keeps.iter().all(|k| some(&k.amount))
        && named(relies)
        && match agrees {
            Agrees::To { accounts } => named(accounts),
            _ => true,
        }
}

/// Validate each contract's `Word` against its `Ask` (`pays`, `lays`, `maxGives`, supply bounds) and collect takes, wants and keeps.
pub fn hear(deal: &Deal, words: Vec<Word>, rows: &[Row], uses: &Uses, definitions: &Definitions) -> Rule<Heard> {
    require(words.len() == deal.asks.len(), "ask:no_answer")?;
    let mut heard = Heard::default();
    for (i, (ask, said)) in deal.asks.iter().zip(words).enumerate() {
        let me = ask.at;
        require(is_formed(&said), "ask:no_answer")?;
        let mut lays = 0;
        let start = heard.takes.len();
        for t in said.gives {
            let row = rows.get(t.row as usize).or_refuse("ask:beyond")?;
            let mints = deal.rows.get(t.row as usize).and_then(Source::supply);
            let by = match &mints {
                Some(of) => {
                    let by = asset_principal(&of.resource_id);
                    definitions.may_mint(of, &by, |issuer| *issuer == me)?;
                    by
                }
                None => me,
            };
            let to = match &t.to {
                Goes::One { id } => {
                    let named = |p: &Pays| p.of == row.what && p.to.unwrap_or(me) == *id;
                    require(t.laid.is_some() || ask.pays.iter().any(named), "ask:beyond")?;
                    To::One(*id)
                }
                Goes::Supply { unit, resource_id } => {
                    let of = Supply { resource_id: *resource_id, unit: *unit };
                    require(uses.how(&crate::state::Topic::Supply(*resource_id)) == Some(How::Write) && mints.is_none(), "ask:beyond")?;
                    require(row.what == of.what(), "supply:wrong_asset")?;
                    To::Supply(of)
                }
            };
            let place = laid_place(i, lays);
            if t.laid.is_some() {
                require(lays < ask.lays as usize, "ask:beyond")?;
                lays += 1;
            }
            heard.takes.push(Go { by, to, row: t.row as usize, n: t.amount.low(), laid: t.laid, owed: t.owed, mints, place });
        }
        if let Some(caps) = &ask.max_gives {
            let mut given: BTreeMap<Id, u128> = BTreeMap::new();
            for g in &heard.takes[start..] {
                let asset = rows[g.row].what;
                let cap = caps.iter().find(|c| c.of == asset).or_refuse("ask:exceeded_cap")?;
                let entry = given.entry(asset).or_insert(0);
                *entry = entry.checked_add(g.n).filter(|total| *total <= cap.max.low()).or_refuse("ask:exceeded_cap")?;
            }
        }
        // What must be left is of an account that the deal takes from
        let named = |k: &Keep| deal.rows.iter().any(|r| matches!(r, Source::Balance { owner, resource_id } if *owner == me && *resource_id == k.of));
        require(said.keeps.iter().all(named), "ask:beyond")?;
        heard.keeps.extend(said.keeps.into_iter().map(|k| (me, k)));
        heard.wants.extend(said.wants);
        // Whom it rests on was asked before it, so no two rest on each other, and agrees
        let agreed = |who: &Id| {
            heard.agrees.iter().any(|(id, a)| {
                id == who && match a {
                    Agrees::No {} => false,
                    Agrees::Deal {} => true,
                    Agrees::To { accounts } => accounts.contains(&me),
                }
            })
        };
        require(said.relies.iter().all(agreed), "word:not_agreed")?;
        heard.agrees.push((me, said.agrees));
    }
    Ok(heard)
}
