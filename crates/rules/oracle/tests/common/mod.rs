//! What the tests here share: a ledger with its rules, its money book and contracts.
#![allow(dead_code, unused_imports)]
pub use book::ask::{Agrees, Ask, Begins, Keep, Pays, StateKey, Word};
pub use book::cbor::{decode, encode, write_text, Canonical, Cbor};
pub use book::genesis;
pub use book::ids::{account_id, sha256, signed_payload, statement_type, Amount, First, DomainId, Id, Signature, NOTHING_TOLD};
pub use book::maps::Map;
pub use book::gives::{Give, Source, To, Want};
pub use book::state::{Balance, Rows, State, Table, Topic};
pub use book::types::{
    BookConfig, BookConfigFormat, BookInput, Deal, Definition, Mark, MintedBy, Once, ResourceKind, SignedStatement,
    StatementCore, NeedsBelow, TopicUse, DEFAULT_NOTICE_MS,
};
pub use book::{choice, record};
pub use rules::config::{Home, RulesConfig, RulesConfigFormat};
pub use rules::types::{Below, Own, Payload};
pub use rules_oracle::contracts::{self, module, run_contract, ContractOutcome};
pub use rules_oracle::tree::StateRows;
pub use rules_oracle::{sign, Ran, DOUBLE};
pub use std::collections::BTreeMap;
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
pub const RULES_MOD: Id = [7; 32];
pub const BOOK_MOD: Id = [8; 32];
pub fn domain() -> DomainId {
    DomainId::new("money").unwrap()
}

pub fn config(checkable: bool) -> Vec<u8> {
    let bc = encode(&BookConfig { format: BookConfigFormat::V1, max_fuel: 800_000, notice_ms: DEFAULT_NOTICE_MS, checkable });
    let home = checkable.then(|| Home { log_id: [1; 32], source: None, domain_id: DomainId::new("home").unwrap() });
    encode(&RulesConfig {
        book: BOOK_MOD,
        home,
        format: RulesConfigFormat::V1,
        max_fuel: 1_000_000,
        notice_ms: DEFAULT_NOTICE_MS,
        book_config: bc.into(),
        book_from: None,
    })
}

pub fn defined(salt: u8, issuer: Id, minted_by: MintedBy) -> Definition {
    Definition {
        kind: ResourceKind::Fungible,
        salt: [salt; 32],
        minted_by,
        max_supply: None,
        origin_log_id: LOG,
        metadata_digest: [0; 32],
        origin_domain_id: domain(),
        display_decimals: 2,
        issuer,
        freezer: None,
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

/// Two people (Alice and Bob) with 1,000,000 of gold and silver.
pub fn start() -> StateRows {
    let resource = |salt: u8| {
        let map = Map::new().text("kind", "fungible").bytes("salt", &[salt; 32]).bytes("issuer", &who(0));
        map.put("freezer", |out| out.push(0xf6))
            .text("mintedBy", "nobody")
            .put("maxSupply", |out| out.push(0xf6))
            .bytes("metadataDigest", &[0; 32])
            .number("displayDecimals", 2)
            .encode()
    };
    let accounts = [(ALICE, 0), (ALICE, 1), (BOB, 0), (BOB, 1)];
    let raw = Map::new()
        .list("resources", &[resource(1), resource(2)], |r, out| out.extend(r))
        .list("accounts", &accounts, |(n, asset), out| {
            Map::new()
                .bytes("owner", &who(*n))
                .put("unit", |out| out.push(0xf6))
                .value("amount", &Amount::of(1_000_000))
                .put("resourceId", |out| name("resource", *asset, out))
                .write(out);
        })
        .encode();
    let rows = genesis::start(&genesis::Place { log_id: LOG, domain_id: domain(), creator: who(0) }, &raw).unwrap();
    StateRows { book: rows, frozen: BTreeMap::new(), programs: BTreeMap::new() }
}

pub fn free(owner: Id, asset: Id) -> Source {
    Source::Account { owner, resource_id: asset }
}
pub fn to(owner: Id) -> To {
    To::Account { owner }
}
/// So much goes out of the place `from` among those that the deal gives from.
pub fn give(from: u32, n: u64, to: To) -> Give {
    Give { to, from, owed: false, amount: Amount::of(n) }
}
/// The account that begins here with `first`, asked nothing else.
pub fn begins(program: &Bytes, salt: u8, first: impl Into<Bytes>, pays: &[(Id, Id)]) -> Ask {
    let (salt, input, program_id) = ([salt; 32], first.into(), sha256(program));
    let at = account_id(&First { salt, input: input.clone(), program: program_id });
    Ask { first: Some(Begins { salt, input }), input: None, ..ask(at, program, &0u64, pays) }
}
pub fn ask(at: Id, program: &Bytes, input: &impl Cbor, pays: &[(Id, Id)]) -> Ask {
    let pays = pays.iter().map(|(of, to)| Pays { of: *of, to: *to }).collect();
    Ask {
        pays,
        at,
        first: None,
        input: Some(encode(input).into()),
        reads: vec![],
        fuel: 500,
        program: sha256(program),
        brings: None,
        max_gives: None,
        for_signers: None,
    }
}

/// A `Deal` template signed by `by`.
pub fn deal(by: u8, once: u8) -> Deal {
    Deal {
        asks: vec![],
        log_id: LOG,
        domain_id: domain(),
        once: Once { at: who(by), id: [&[0xff; 4][..], &[once; 28]].concat().try_into().unwrap() },
        shows: 0,
        definitions: vec![],
        from: vec![],
        gives: vec![],
        wants: vec![],
        statements: vec![],
        valid_from_ms: None,
        valid_until_ms: None,
        signers: vec![who(by)],
    }
}

pub fn encode_sig(raw: &[u8]) -> Signature {
    decode(&encode(&bytes(raw))).unwrap()
}

/// Build `Payload` bytes for a `Deal` signed by every signer in `deal.signers`.
pub fn pack_deal(d: Deal, statements: Vec<SignedStatement>) -> Vec<u8> {
    let tx = d.tx_id(&NOTHING_TOLD);
    let msg = signed_payload(&d.log_id, &d.domain_id, &tx);
    let signatures: Vec<Option<Signature>> = d.signers.iter().map(|id| Some(encode_sig(&sign(id, &msg)))).collect();
    let needs: Vec<NeedsBelow> = d.asks.iter().map(|_| NeedsBelow { uses: vec![], signers: vec![] }).collect();
    let input = BookInput { own: None, deal: d, needs, brings: vec![], changes: vec![], statements, freeze_assets: vec![] };
    let input_bytes = encode(&input);
    let book_fuel = book::work::total_book_fuel(&input, input_bytes.len()) as u32;
    let payload = Payload {
        own: None,
        book: Below { fuel: book_fuel, input: input_bytes.into(), other: None },
        signatures,
    };
    encode(&payload)
}

/// One ledger in memory.
#[derive(Clone)]
pub struct Ledger {
    pub is: rules_oracle::Ledger,
    pub config: Vec<u8>,
    pub now: u64,
}
impl Ledger {
    pub fn new(programs: &[Bytes]) -> Self {
        let mut is = rules_oracle::Ledger::new(LOG, domain(), start());
        for p in programs {
            is.declare(sha256(p), p.clone());
        }
        Self { is, config: config(false), now: 86_400_000 }
    }
    pub fn code(&mut self, _by: u8, d: Deal) -> String {
        self.enter(d, vec![])
    }
    pub fn step_by(&mut self, _by: &[u8], d: Deal) -> String {
        self.enter(d, vec![])
    }
    pub fn step_with(&mut self, _by: u8, mut d: Deal, core: StatementCore, people: &[u8]) -> String {
        let digest = core.digest();
        d.statements = vec![digest];
        let signatures = people.iter().map(|n| encode_sig(&sign(&who(*n), &digest))).collect();
        self.enter(d, vec![SignedStatement { core, signatures }])
    }
    pub fn enter(&mut self, d: Deal, statements: Vec<SignedStatement>) -> String {
        self.run_deal(d, statements).code
    }
    pub fn run_deal(&mut self, d: Deal, statements: Vec<SignedStatement>) -> Ran {
        let payload = pack_deal(d, statements);
        let fact_id = sha256(&payload);
        let at_ms = self.now;
        self.now += 1_000;
        self.is.run(RULES_MOD, &self.config, at_ms, fact_id, None, &payload, &[], &[], &DOUBLE).unwrap()
    }
    pub fn has(&self, owner: Id, asset: Id) -> u128 {
        Balance::read(self.row(Topic::Account(owner), Table::Balances, &asset))
            .unwrap()
            .amount
            .low()
    }
    pub fn row(&self, topic: Topic, table: Table, key: &[u8]) -> Option<&[u8]> {
        self.is.state.book.get(&(topic, table, key.to_vec())).map(|v| v.as_slice())
    }
}

/// What `crates/obedient` is told so that it says this, and keeps nothing.
pub fn says(said: &Word) -> Bytes {
    bytes(&[&[0x82], &encode(said)[..], &[0x80]].concat())
}
