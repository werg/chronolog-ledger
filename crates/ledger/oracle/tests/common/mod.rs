//! One ledger in memory with the contracts of `crates/contracts`, for the tests that ask them.
#![allow(dead_code, unused_imports)]
pub use ledger::ask::{Answer, Ask, Gives, Pays, Puts, StateKey};
pub use ledger::choice;
pub use ledger::cbor::{decode, encode, write_text, Cbor};
pub use ledger::findings::{rules_hash, step_input_hash, steps_root, Claim, Evidence, Finding, LedgerRules, StepInput, StepLeaf, Transaction};
pub use ledger::genesis;
pub use ledger::ids::{content_ref, row_id, sha256, signed_payload, thing_id, Amount, DomainId, Id};
pub use ledger::judge::Fact;
pub use ledger::maps::Map;
pub use ledger::admission::AdmissionPolicy;
pub use ledger::findings::Home;
pub use ledger::judge::CHECKABLE_FUEL;
pub use ledger::kernel::Programs;
pub use ledger::program::{Checkable, Config, ConfigFormat, Payload};
pub use ledger::rows::{Goes, Laid, Source, Take, Terms, Until, Want};
pub use ledger::state::{Balance, Rows, State, Table, Topic};
pub use ledger::intent::{IntentBody, TransitionIntent};
pub use ledger::types::SignedStatement;
pub use ledger::types::*;
pub use ledger_oracle::things::module;
pub use ledger_oracle::{sign, things, Ran, DOUBLE};
pub use std::rc::Rc;

pub type Bytes = Rc<[u8]>;
pub fn bytes(b: &[u8]) -> Bytes {
    b.into()
}
pub fn who(n: u8) -> Id {
    sha256(&[200, n])
}
pub const ALICE: u8 = 1;
pub const BOB: u8 = 2;

pub const LOG: Id = [9; 32];
pub fn domain() -> DomainId {
    DomainId::new("money").unwrap()
}
/// By what the ledger goes: other people check its steps.
pub fn config(admission: Option<AdmissionPolicy>) -> Vec<u8> {
    let home = Home { log_id: [1; 32], source: None, domain_id: DomainId::new("home").unwrap() };
    encode(&Config { format: ConfigFormat::V1, max_fuel: CHECKABLE_FUEL, programs: Programs::Open, admission, checkable: Some(Checkable { home }) })
}
pub fn defined(salt: u8, issuer: Id, minted_by: MintedBy) -> Definition {
    Definition {
        kind: ResourceKind::Fungible, salt: [salt; 32], minted_by, max_supply: None, origin_log_id: LOG, metadata_digest: [0; 32],
        origin_domain_id: domain(), display_decimals: 2, issuer, freezer: None,
    }
}
pub fn gold() -> Id {
    defined(1, who(0), MintedBy::Nobody).id()
}
pub fn silver() -> Id {
    defined(2, who(0), MintedBy::Nobody).id()
}
pub fn name(kind: &str, i: u8, out: &mut Vec<u8>) {
    out.extend([0xda, 0x4c, 0x45, 0x44, 0x47, 0x82]);
    write_text(out, kind);
    out.push(i);
}
/// Two people with a million of both, and these programs.
pub fn start(programs: &[Bytes]) -> Rows {
    let resource = |salt: u8| {
        let map = Map::new().text("kind", "fungible").bytes("salt", &[salt; 32]).bytes("issuer", &who(0));
        map.put("freezer", |out| out.push(0xf6)).text("mintedBy", "nobody").put("maxSupply", |out| out.push(0xf6)).bytes("metadataDigest", &[0; 32]).number("displayDecimals", 2).encode()
    };
    let accounts = [(ALICE, 0), (ALICE, 1), (BOB, 0), (BOB, 1)];
    let raw = Map::new().list("things", &[0u8; 0], |_, _| {}).list("programs", programs, |p, out| p.write(out))
        .list("resources", &[resource(1), resource(2)], |r, out| out.extend(r))
        .list("accounts", &accounts, |(n, asset), out| {
            Map::new().bytes("owner", &who(*n)).put("unit", |out| out.push(0xf6)).value("amount", &Amount::of(1_000_000)).put("resourceId", |out| name("resource", *asset, out)).write(out);
        }).encode();
    genesis::start(&genesis::Place { log_id: LOG, domain_id: domain(), creator: who(0) }, &raw).unwrap()
}

pub fn free(owner: Id, asset: Id) -> Source {
    Source::Balance { owner, resource_id: asset }
}
pub fn take(by: Id, row: u32, n: u64, to: Goes) -> Take {
    Take { by, to, row, laid: None, n: Amount::of(n) }
}
pub fn ask(thing: Option<Id>, program: &Bytes, input: &impl Cbor, pays: &[(Id, Option<Id>)]) -> Ask {
    let pays = pays.iter().map(|(of, to)| Pays { of: *of, to: *to }).collect();
    Ask { laws: None, instead: None, next_laws: None, lays: 0, pays, input: encode(input).into(), reads: vec![StateKey { at: None, key: bytes(b"book") }], thing, fuel: 50, program: content_ref(program), max_gives: None, for_signers: None }
}
/// A transaction in the making, by one who signs the entry.
pub fn plan(by: u8, once: u8) -> IntentBody {
    IntentBody {
        asks: vec![], log_id: LOG, domain_id: domain(), once: Once { at: who(by), id: [&[0xff; 4][..], &[once; 28]].concat().try_into().unwrap() },
        programs: vec![], shows: 0, admissions: vec![], definitions: vec![], freezes: vec![], holders: vec![], rows: vec![], takes: vec![], wants: vec![], statements: vec![],
        valid_from_ms: None, valid_until_ms: None, rules: None, signers: vec![who(by)],
    }
}
/// One ledger as time goes by. A copy goes its own way from there.
#[derive(Clone)]
pub struct Ledger {
    pub is: ledger_oracle::Ledger,
    pub config: Vec<u8>,
    pub now: u64,
}
impl Ledger {
    pub fn new(programs: &[Bytes]) -> Self {
        Self { is: ledger_oracle::Ledger::new(LOG, domain(), start(programs)), config: config(None), now: 86_400_000 }
    }
    /// Enters it, and goes on from there if it was accepted.
    pub fn code(&mut self, by: u8, body: IntentBody) -> String {
        self.enter(&[by], body, vec![])
    }
    /// The same when others sign too. The first enters it.
    pub fn step_by(&mut self, by: &[u8], body: IntentBody) -> String {
        self.enter(by, body, vec![])
    }
    /// The same with a statement that others signed.
    pub fn step_with(&mut self, by: u8, mut body: IntentBody, core: StatementCore, people: &[u8]) -> String {
        let digest = core.digest();
        body.statements = vec![digest];
        let signatures = people.iter().map(|n| decode(&encode(&bytes(&sign(&who(*n), &digest)))).unwrap()).collect();
        self.enter(&[by], body, vec![SignedStatement { core, signatures }])
    }
    pub fn enter(&mut self, people: &[u8], body: IntentBody, statements: Vec<SignedStatement>) -> String {
        let signed = signed_payload(&body.log_id, &body.domain_id, &body.tx_id());
        let signs = |id: &Id| people[1..].iter().any(|n| who(*n) == *id);
        let signatures = body.signers.iter().map(|id| signs(id).then(|| decode(&encode(&bytes(&sign(id, &signed)))).unwrap())).collect();
        let transaction = encode(&Transaction { intent: TransitionIntent { body, signatures }, statements });
        let payload = encode(&Payload { evidence: vec![], transaction: bytes(&transaction) });
        let fact = Fact { id: sha256(&payload), at_ms: self.now, author: Some(who(people[0])), shown: vec![] };
        self.now += 1_000;
        self.is.run([7; 32], &self.config, &fact, &payload, &DOUBLE).unwrap().code
    }
    pub fn row(&self, topic: Topic, table: Table, key: &[u8]) -> Option<&[u8]> {
        self.is.rows.get(&(topic, table, key.to_vec())).map(|row| &row[..])
    }
    pub fn has(&self, owner: Id, asset: Id) -> u128 {
        Balance::read(self.row(Topic::Account(owner), Table::Balances, &asset)).unwrap().amount.low()
    }
}
