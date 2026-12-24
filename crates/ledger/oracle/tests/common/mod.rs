//! One ledger in memory with the contracts of `crates/contracts`, for the tests that ask them.
#![allow(dead_code, unused_imports)]
pub use ledger::ask::{Answer, Ask, Gives, Pays, Puts, StateKey};
pub use ledger::choice;
pub use ledger::cbor::{decode, encode, write_text, Cbor};
pub use ledger::findings::{rules_hash, step_input_hash, steps_root, Claim, Evidence, Finding, LedgerRules, StepInput, StepLeaf, Transaction};
pub use ledger::genesis;
pub use ledger::ids::{content_ref, principal_id, row_id, signed_payload, thing_id, Amount, DomainId, Id, PublicKey};
pub use ledger::judge::finding_holds;
pub use ledger::messages::Map;
pub use ledger::program::Payload;
pub use ledger::rows::{Goes, Laid, Source, Take, Terms, Until, Want};
pub use ledger::state::{Balance, Rows, State, Table, Topic};
pub use ledger::types::*;
pub use ledger_oracle::host::{sign, Fact, Place, MODULE};
pub use ledger_oracle::world::{Ran, World};
pub use ledger_oracle::things::module;
pub use ledger_oracle::{double, entries, things, Double};
pub use std::rc::Rc;

pub type Bytes = Rc<[u8]>;
pub fn bytes(b: &[u8]) -> Bytes {
    b.into()
}
pub fn person(n: u8) -> PublicKey {
    let mut key = vec![n; 1952];
    key[0] = 200;
    decode(&encode(&bytes(&key))).unwrap()
}
pub fn who(n: u8) -> Id {
    principal_id(&person(n))
}
pub const ALICE: u8 = 1;
pub const BOB: u8 = 2;

pub fn place() -> Place {
    let home = Map::new().bytes("logId", &[1; 32]).text("domainId", "home");
    let checkable = Map::new().put("home", |out| home.write(out));
    let config = Map::new().text("format", "chronolog-ledger/config/1").number("maxFuel", 4_000_000).text("programs", "open");
    Place { log: [9; 32], domain: "money".into(), creator: person(0).to_vec(), module: MODULE, config: config.put("checkable", |out| checkable.write(out)).encode(), keys: vec![] }
}
pub fn defined(salt: u8, issuer: Id, minted_by: MintedBy) -> Definition {
    Definition {
        kind: ResourceKind::Fungible, salt: [salt; 32], minted_by, max_supply: None, origin_log_id: place().log, metadata_digest: [0; 32],
        origin_domain_id: DomainId::new(&place().domain).unwrap(), display_decimals: 2, issuer,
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
        map.text("mintedBy", "nobody").put("maxSupply", |out| out.push(0xf6)).bytes("metadataDigest", &[0; 32]).number("displayDecimals", 2).encode()
    };
    let accounts = [(ALICE, 0), (ALICE, 1), (BOB, 0), (BOB, 1)];
    let raw = Map::new().list("things", &[0u8; 0], |_, _| {}).list("programs", programs, |p, out| p.write(out))
        .list("resources", &[resource(1), resource(2)], |r, out| out.extend(r))
        .list("accounts", &accounts, |(n, asset), out| {
            Map::new().bytes("owner", &who(*n)).put("unit", |out| out.push(0xf6)).value("amount", &Amount::of(1_000_000)).put("resourceId", |out| name("resource", *asset, out)).write(out);
        }).encode();
    genesis::start(&genesis::Place { log_id: place().log, domain_id: DomainId::new(&place().domain).unwrap(), creator: who(0) }, &raw).unwrap()
}

pub fn free(owner: Id, asset: Id) -> Source {
    Source::Balance { owner, resource_id: asset }
}
pub fn take(by: Id, row: u32, n: u64, to: Goes) -> Take {
    Take { by, to, row, laid: None, n: Amount::of(n) }
}
pub fn ask(thing: Option<Id>, program: &Bytes, input: &impl Cbor, pays: &[(Id, Option<Id>)]) -> Ask {
    let pays = pays.iter().map(|(of, to)| Pays { of: *of, to: *to }).collect();
    Ask { lays: 0, pays, input: encode(input).into(), reads: vec![StateKey { at: None, key: bytes(b"book") }], thing, units: 1_000, program: content_ref(program) }
}
/// A transaction in the making, by one who signs the entry.
pub fn plan(by: u8, once: u8) -> IntentBody {
    IntentBody {
        asks: vec![], log_id: place().log, domain_id: DomainId::new(&place().domain).unwrap(), once: Once { at: who(by), id: [&[0xff; 4][..], &[once; 28]].concat().try_into().unwrap() },
        programs: vec![], definitions: vec![], rows: vec![], takes: vec![], wants: vec![], imports: vec![], statements: vec![],
        valid_from_ms: None, valid_until_ms: None, signers: vec![who(by)],
    }
}
/// One ledger with its history.
pub struct Ledger {
    pub world: World,
    pub at: usize,
    pub now: u64,
}
pub struct Step {
    pub from: usize,
    pub transaction: Bytes,
    pub entry: ledger::entry::ShownEntry,
    pub ran: Ran,
    pub at_ms: u64,
}
impl Ledger {
    pub fn new(programs: &[Bytes]) -> Self {
        let mut world = World::new(double);
        let at = world.set(0, start(programs).into_iter().map(|(key, row)| (key, Some(row))).collect());
        Self { world, at, now: 86_400_000 }
    }
    /// Enters it, and goes on from there if it was accepted.
    pub fn step(&mut self, by: u8, body: IntentBody) -> Step {
        self.enter(&[by], body, vec![])
    }
    /// The same when others sign too. The first enters it.
    pub fn step_by(&mut self, by: &[u8], body: IntentBody) -> String {
        self.enter(by, body, vec![]).ran.code
    }
    /// The same with a statement that others signed.
    pub fn step_with(&mut self, by: u8, mut body: IntentBody, core: StatementCore, people: &[u8]) -> String {
        let digest = core.digest();
        body.statements = vec![digest];
        let signatures = people.iter().map(|n| decode(&encode(&bytes(&sign(&person(*n), &digest)))).unwrap()).collect();
        self.enter(&[by], body, vec![(SignedStatement { core, signatures }, people.to_vec())]).ran.code
    }
    fn enter(&mut self, people: &[u8], body: IntentBody, said: Vec<(SignedStatement, Vec<u8>)>) -> Step {
        let key = person(people[0]);
        let signed = signed_payload(&body.log_id, &body.domain_id, &body.tx_id());
        let other = |id: &Id| people[1..].iter().find(|n| who(**n) == *id).map(|n| person(*n));
        let mut others: Vec<PublicKey> = body.signers.iter().filter_map(other).collect();
        others.extend(said.iter().flat_map(|(_, people)| people.iter().map(|n| person(*n))));
        let statements = said.into_iter().map(|(s, _)| s).collect();
        let signatures = body.signers.iter().map(|id| other(id).map(|key| decode(&encode(&bytes(&sign(&key, &signed)))).unwrap())).collect();
        let transaction = encode(&Transaction { keys: others, intent: TransitionIntent { body, signatures }, imports: vec![], statements });
        let payload = encode(&Payload { evidence: vec![], transaction: bytes(&transaction) });
        let topic = Topic::Account(who(people[0])).name();
        let (id, message, mut entry) = entries::entry(&place().log, &place().domain, &key, self.now, &topic, &payload);
        entry.seal.signature = sign(&key, &message).into();
        let fact = Fact { id, at_ms: self.now, author: Some(key.to_vec()), payload };
        let ran = self.world.run(self.at, &place(), &fact, true);
        let step = Step { from: self.at, transaction: transaction.into(), entry, at_ms: self.now, ran };
        self.at = step.ran.state;
        self.now += 1_000;
        step
    }
    pub fn code(&mut self, by: u8, body: IntentBody) -> String {
        self.step(by, body).ran.code
    }
    pub fn has(&mut self, owner: Id, asset: Id) -> u128 {
        let row = self.world.row(self.at, &(Topic::Account(owner), Table::Balances, asset.to_vec()));
        Balance::read(row.as_deref()).unwrap().amount.low()
    }
}
