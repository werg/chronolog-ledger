//! What a ledger's program decides about an entry (Spec 11), apart from how it asks for rows (`crates/ledger/module`).
use crate::admission::AdmissionPolicy;
use crate::cbor::{decode, decode_part, encode, ensure, Read, MAX_PART_BYTES};
use crate::findings::{looked_up, rules_hash, signers, Home, LedgerRules, Transaction};
use crate::genesis::Place;
use crate::ids::Id;
use crate::judge::{finding_holds, Fact, CHECKABLE_FUEL};
use crate::signed::MAX_STATEMENTS;
use crate::kernel::{lasts, syntax, transition, Call, Findings, Judges, Outcome, Programs, ACCEPTED};
use crate::state::{Code, Key, Rule, State, Stop, Tables, Writes};
use crate::topics::{Named, Uses};
use crate::{names, record, size, work};
use alloc::{collections::BTreeSet, rc::Rc, vec::Vec};

names! { ConfigFormat { V1 = "chronolog-ledger/config/1", } }
record! { Checkable { home: Home = "home", } }
record! {
    /// What a binding says of its ledger (Spec 05 §5).
    Config {
        format: ConfigFormat = "format",
        max_fuel: u64 = "maxFuel",
        programs: Programs = "programs",
        /// The proof checkers of the ledger and how many of them may lie, where programs are let in under a law (Spec 17 §5-6).
        admission: Option<AdmissionPolicy> = "admission",
        /// Whether its steps can be shown to another ledger, which holds its money.
        checkable: Option<Checkable> = "checkable",
    }
}
impl Config {
    pub fn of(bytes: &[u8]) -> Read<Self> {
        let c: Self = decode(bytes)?;
        ensure(c.max_fuel >= 1 && (c.checkable.is_none() || c.max_fuel <= CHECKABLE_FUEL))?;
        ensure(c.admission.as_ref().is_none_or(AdmissionPolicy::is_valid))?;
        Ok(c)
    }
}
record! {
    /// What a fact brings: a transaction, whose bytes a step commits to; and what shows the findings among its
    /// statements.
    Payload { evidence: Vec<Rc<[u8]>> = "evidence", transaction: Rc<[u8]> = "transaction", }
}

/// A payload that is worth judging.
pub struct Brought {
    pub transaction: Transaction,
    pub evidence: Vec<Rc<[u8]>>,
    pub named: Named,
    /// What it counts.
    pub fuel: u64,
    /// Of the transaction.
    pub bytes: usize,
}
/// Or why it isn't, and what it counts all the same.
pub type Payable = Result<Brought, (&'static str, u64)>;
/// What costs too much by its bytes alone is not decoded, and what does not decode costs its bytes.
pub fn open_payload(max_fuel: u64, payload: &[u8]) -> Payable {
    let raw: Read<Payload> = decode(payload);
    let weight = raw.as_ref().map_or(work::of_bytes(payload.len(), &[]), |p| work::of_bytes(p.transaction.len(), &p.evidence));
    if weight > max_fuel {
        return Err(("bounds:exceeded", weight));
    }
    let decoded = raw.and_then(|Payload { evidence, transaction }| {
        ensure(evidence.len() <= MAX_STATEMENTS && evidence.iter().all(|e| e.len() <= MAX_PART_BYTES))?;
        let (bytes, transaction) = (transaction.len(), decode_part::<Transaction>(&transaction)?);
        let named = transaction.intent.body.named(looked_up(&transaction.intent.body, &evidence));
        let fuel = work::count(&transaction.intent.body, bytes, &evidence);
        Ok(Brought { named, fuel, transaction, evidence, bytes })
    });
    decoded.map_err(|_| ("codec:invalid_cbor", weight))
}
/// The same with what stands beside it, and nothing that this program takes is proved there.
pub fn open_sealed(max_fuel: u64, payload: &[u8], seal: &[u8]) -> Payable {
    if seal.is_empty() { open_payload(max_fuel, payload) } else { Err(("codec:invalid_cbor", work::of_bytes(payload.len() + seal.len(), &[]))) }
}
/// What follows from a payload alone, whatever its bytes are.
pub struct Bound {
    /// The most it can count.
    pub fuel: u64,
    /// The topics it can reach.
    pub uses: Uses,
    /// Whose signatures it holds beside its author's.
    pub signers: BTreeSet<Id>,
}
pub fn bound(x: Payable) -> Bound {
    match x {
        Err((_, fuel)) => Bound { fuel, uses: Uses::default(), signers: BTreeSet::new() },
        Ok(x) => Bound { fuel: x.fuel, signers: signers(&x.transaction, &x.evidence).into_iter().collect(), uses: x.named.uses },
    }
}

/// What a fact comes to.
pub struct Judged {
    pub code: Code,
    pub stage: u8,
    /// The hash of the transaction's body, for its author.
    pub answer: Vec<u8>,
    /// Whether it is refused for good.
    pub lasts: bool,
    pub writes: Writes,
}

/// A ledger at its place, with its rules.
pub struct Ledger {
    pub place: Place,
    pub config: Config,
    /// What these rules are known by.
    pub rules: Id,
}
impl Ledger {
    /// `module`: the program by its hash, which it cannot work out itself.
    pub fn open(place: Place, module: Id, config: &[u8]) -> Read<Self> {
        let rules = LedgerRules { log_id: place.log_id, config: config.into(), module, domain_id: place.domain_id.clone() };
        Ok(Self { config: Config::of(config)?, rules: rules_hash(&encode(&rules)), place })
    }
    pub fn state<'a>(&'a self, tables: &'a dyn Tables) -> State<'a> {
        State { log_id: &self.place.log_id, domain_id: &self.place.domain_id, tables }
    }
    fn call<'a>(&'a self, x: &'a Brought, fact: &'a Fact, findings: Option<Findings<'a>>) -> Call<'a> {
        let t = &x.transaction;
        Call {
            effective_time_ms: fact.at_ms,
            author: fact.author.as_ref(),
            rules: &self.rules,
            programs: self.config.programs,
            max_fuel: self.config.max_fuel,
            statements: &t.statements,
            shown: &fact.shown,
            findings,
            named: &x.named,
            bytes: x.bytes,
            home: self.config.checkable.as_ref().map(|c| &c.home),
            admission: self.config.admission.as_ref(),
            fuel: x.fuel,
        }
    }
    /// The rows that judging it will ask for, as far as its bytes tell. What is refused by its form reads nothing.
    pub fn named_rows(&self, tables: &dyn Tables, x: &Payable, fact: &Fact) -> Vec<Key> {
        match x {
            Ok(x) if syntax(&self.state(tables), &x.transaction.intent, &self.call(x, fact, None)).is_ok() => size::named_rows(&x.transaction.intent.body, &x.named),
            _ => Vec::new(),
        }
    }
    /// Judges one fact on these tables. The same for a replica and for whoever is shown the step.
    pub fn judge(&self, tables: &dyn Tables, x: &Payable, fact: &Fact, host: &impl Judges) -> Rule<Judged> {
        self.decide(tables, x, fact, host, &|finding, evidence, here| finding_holds(finding, evidence, here, host))
    }
    /// The same with somebody's own word on what holds: a finding, what shows it, and this ledger as it is.
    pub fn decide(&self, tables: &dyn Tables, x: &Payable, fact: &Fact, host: &impl Judges, holds: &dyn Fn(&[u8], &[u8], &State) -> Rule<bool>) -> Rule<Judged> {
        let refused = |code: Code, stage| Judged { lasts: lasts(&code, stage), code, stage, answer: Vec::new(), writes: Writes::default() };
        let x = match x {
            Ok(x) => x,
            Err((code, _)) => return Ok(refused((*code).into(), 0)),
        };
        let findings = Some(Findings { evidence: &x.evidence, holds });
        Ok(match transition(&self.state(tables), &x.transaction.intent, &self.call(x, fact, findings), host).map_err(Stop::Fault)? {
            Outcome::Refused { code, stage } => refused(code, stage),
            Outcome::Accepted(a) => Judged { code: ACCEPTED.into(), stage: 6, answer: a.tx_id.to_vec(), lasts: false, writes: a.writes },
        })
    }
}
