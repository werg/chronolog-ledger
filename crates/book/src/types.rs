//! Canonical types of the money book (Spec 03 §2.1 and §2.2).
use crate::ask::Ask;
use crate::cbor::{encode, ensure, head, write_text, Canonical, Cbor, Read, Reader};
use crate::ids::{marked, plan_id as hash_plan_id, prefixed, tx_id as hash_tx_id, Amount, DomainId, Id, Signature, NOTHING_TOLD};
use crate::gives::{Give, Source, Want};
use crate::state::Table;
use crate::{choice, names, record};
use alloc::{rc::Rc, vec::Vec};

/// Default notice period for book and contract program exchanges: 4 days (Spec 04 §6).
pub const DEFAULT_NOTICE_MS: u64 = 4 * 86_400_000;

names! { ResourceKind { Fungible = "fungible", NonFungible = "non-fungible", } }
names! {
    /// Who may make more of an asset.
    MintedBy {
        /// Only the transition that defines it.
        Nobody = "nobody",
        /// Its issuer: somebody who signs, or a thing that is asked.
        Issuer = "issuer",
    }
}
record! { Definition {
    kind: ResourceKind = "kind",
    salt: Id = "salt",
    /// Who can freeze what others have of it: somebody who signs, or a thing that is asked. None: nobody ever.
    freezer: Option<Id> = "freezer",
    minted_by: MintedBy = "mintedBy",
    /// The most of it there may be at a time.
    max_supply: Option<Amount> = "maxSupply",
    origin_log_id: Id = "originLogId",
    metadata_digest: Id = "metadataDigest",
    origin_domain_id: DomainId = "originDomainId",
    display_decimals: u32 = "displayDecimals",
    issuer: Id = "issuerPrincipalId",
} }
impl Definition {
    /// An asset is called by all that is said of it, so nobody can put another in its place. The last bit says whether it has a freezer.
    pub fn id(&self) -> Id {
        marked(prefixed("chronolog-ledger/asset/v1", &encode(self)), self.freezer.is_some())
    }
}
record! { SupplyRecord {
    circulating: Amount = "circulating",
    total_burned: Amount = "totalBurned",
    total_minted: Amount = "totalMinted",
} }

record! {
    /// What is carried out at most once, whoever signs it and however often.
    Once { at: Id = "at", id: Id = "id", }
}
impl Once {
    /// The minute after which it cannot be tried any more, which its id begins with. None if that never comes.
    pub fn until(&self) -> Option<u32> {
        until(&self.id)
    }
    pub fn mark(&self) -> (crate::state::Topic, Mark) {
        (crate::state::Topic::Account(self.at), Mark::Once { id: self.id })
    }
}
fn until([a, b, c, d, ..]: &Id) -> Option<u32> {
    Some(u32::from_be_bytes([*a, *b, *c, *d])).filter(|n| *n != u32::MAX)
}
/// A length of time that marks of what was carried out lie together for, in minutes: 32 days.
pub const ONCE_PERIOD: u32 = 32 * 24 * 60;

choice! {
    /// Something that can happen once in a topic, and has.
    Mark {
        Once = "once" { id: Id = "onceId" },
        Unit = "unit" { unit: Id = "unit" },
    }
}
impl Mark {
    pub fn table(&self) -> (Table, Option<u32>) {
        let period = if let Self::Once { id } = self { until(id).map(|n| n / ONCE_PERIOD) } else { None };
        (period.map_or(Table::Marks, |n| if n % 2 == 0 { Table::MarksEven } else { Table::MarksOdd }), period)
    }
    pub fn key(&self) -> Vec<u8> {
        match self {
            Self::Once { id } => [&[0], &id[..]].concat(),
            Self::Unit { unit } => [&[Self::UNIT], &unit[..]].concat(),
        }
    }
    pub const UNIT: u8 = 2;
}
record! { Marked { tx_id: Id = "txId", } }

record! {
    /// Something principals signed outside the transition: an agreement, a vote, a quote.
    StatementCore {
        log_id: Id = "logId",
        type_id: Id = "typeId",
        payload: Canonical = "payload",
        signers: Vec<Id> = "signers",
        domain_id: DomainId = "domainId",
    }
}
impl StatementCore {
    pub fn digest(&self) -> Id {
        prefixed("chronolog-ledger/statement/v1", &encode(self))
    }
}
record! { SignedStatement { core: StatementCore = "core", signatures: Vec<Signature> = "signatures", } }

// ---- Spec 03 §2.1: The entry in layers ----

/// What a program below uses, as it said itself: `[name, how]` or `[name, how, turn]`, as the runner writes it (`needs`), and handed on to it like that. Nobody signs
/// it: the runner checks it. What the runner can't even read is no use here either. Else this book would hand it on, and would itself be what nobody can read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TopicUse {
    pub name: Rc<str>,
    pub how: Rc<str>,
    /// 0: the first.
    pub turn: u64,
}
/// The words of Chronolog's runner for how a topic is used.
const HOWS: [&str; 5] = ["add", "fixed", "read", "spend", "write"];
/// Its `MAX_BATCH_NAME_BYTES`, and its `MAX_BATCH_USES`, which no turn is beyond.
const MAX_NAME: usize = 512;
const MAX_TURN: u64 = 512;
impl Cbor for TopicUse {
    const SHAPE: crate::described::Shape = crate::described::Shape::Any;
    fn read(r: &mut Reader) -> Read<Self> {
        let n = r.array()?;
        ensure(n == 2 || n == 3)?;
        let (name, how): (Rc<str>, Rc<str>) = (Cbor::read(r)?, Cbor::read(r)?);
        let turn = if n == 3 { r.uint()? } else { 0 };
        ensure((n == 3) == (turn > 0) && turn <= MAX_TURN && name.len() <= MAX_NAME && HOWS.contains(&&*how))?;
        // The empty name is the topic where the program stands. Each step of another has to have a place in the tree
        ensure(name.is_empty() || name.split('/').all(|step| !step.is_empty()))?;
        Ok(Self { name, how, turn })
    }
    fn write(&self, out: &mut Vec<u8>) {
        head(out, 4, 2 + u64::from(self.turn > 0));
        write_text(out, &self.name);
        write_text(out, &self.how);
        if self.turn > 0 {
            head(out, 0, self.turn);
        }
    }
}
impl TopicUse {
    /// In the order of their names, merging any duplicates (`"write"` wins when modes differ; maximum `turn`).
    pub fn in_order(uses: &[TopicUse]) -> Vec<TopicUse> {
        let mut by: alloc::collections::BTreeMap<Rc<str>, (Rc<str>, u64)> = alloc::collections::BTreeMap::new();
        for u in uses {
            by.entry(u.name.clone())
                .and_modify(|(how, turn)| {
                    if *how != u.how {
                        *how = Rc::from("write");
                    }
                    *turn = (*turn).max(u.turn);
                })
                .or_insert_with(|| (u.how.clone(), u.turn));
        }
        by.into_iter().map(|(name, (how, turn))| TopicUse { name, how, turn }).collect()
    }
}
record! {
    /// What a program below said of itself that Chronolog's runner has to know before it is asked.
    #[derive(Default)]
    NeedsBelow { uses: Vec<TopicUse> = "uses", signers: Vec<Id> = "signers", }
}
record! {
    /// What a transition's signers agree to about money and contracts (Spec 03 §2.1).
    Deal {
        asks: Vec<Ask> = "asks",
        from: Vec<Source> = "from",
        once: Once = "once",
        gives: Vec<Give> = "gives",
        log_id: Id = "logId",
        shows: u32 = "shows",
        wants: Vec<Want> = "wants",
        signers: Vec<Id> = "signers",
        domain_id: DomainId = "domainId",
        statements: Vec<Id> = "statements",
        definitions: Vec<Definition> = "definitions",
        valid_from_ms: Option<u64> = "validFromMs",
        valid_until_ms: Option<u64> = "validUntilMs",
    }
}
record! {
    /// The plan part of a `Deal`: everything except `signers`, `statements`, and `shows` (Spec 03 §2.1).
    DealPlan {
        asks: Vec<Ask> = "asks",
        from: Vec<Source> = "from",
        once: Once = "once",
        gives: Vec<Give> = "gives",
        log_id: Id = "logId",
        wants: Vec<Want> = "wants",
        domain_id: DomainId = "domainId",
        definitions: Vec<Definition> = "definitions",
        valid_from_ms: Option<u64> = "validFromMs",
        valid_until_ms: Option<u64> = "validUntilMs",
    }
}
impl Deal {
    pub fn signed_by(&self, id: &Id) -> bool {
        self.signers.contains(id)
    }
    /// `SHA-256("chronolog-ledger/tx/v3" || SHA-256(CBOR(deal)) || own)`.
    pub fn tx_id(&self, own: &Id) -> Id {
        hash_tx_id(&encode(self), own)
    }
    /// All of it but who signs, what they say and what is shown.
    pub fn plan(&self) -> DealPlan {
        DealPlan {
            asks: self.asks.clone(),
            from: self.from.clone(),
            once: self.once.clone(),
            gives: self.gives.clone(),
            log_id: self.log_id,
            wants: self.wants.clone(),
            domain_id: self.domain_id.clone(),
            definitions: self.definitions.clone(),
            valid_from_ms: self.valid_from_ms,
            valid_until_ms: self.valid_until_ms,
        }
    }
    /// `SHA-256("chronolog-ledger/plan/v2" || SHA-256(CBOR(plan)) || own)`.
    pub fn plan_id(&self, own: &Id) -> Id {
        hash_plan_id(&encode(&self.plan()), own)
    }
}

record! {
    /// The input handed to `book` (layer 2) by `rules` (layer 1) or by a vault's `judge` (Spec 03 §2.1, Spec 07 §3.1).
    BookInput {
        /// The hash of the rules' part. None: they were told nothing (`NOTHING_TOLD`).
        own: Option<Id> = "own",
        deal: Deal = "deal",
        /// What each ask needs, in the order of the asks, as its program says it.
        needs: Vec<NeedsBelow> = "needs",
        brings: Vec<Rc<[u8]>> = "brings",
        changes: Vec<Id> = "changes",
        statements: Vec<SignedStatement> = "statements",
        freeze_assets: Vec<Id> = "freezeAssets",
    }
}
impl BookInput {
    /// What the deal's name says of the rules' part.
    pub fn told(&self) -> Id {
        self.own.unwrap_or(NOTHING_TOLD)
    }
}

// ---- Spec 03 §2.2: What passes between rules (layer 1) and book (layer 2) ----

choice! {
    /// A program-exchange instruction passed down by non-stock rules (e.g. `crates/obedient`, §2.6).
    /// Chronolog's runner enforces the topic's full notice period before applying any change.
    ProgramChange {
        Next = "next" {
            stops: Option<bool> = "stops",
            topic: Rc<str> = "topic",
            config: Option<Rc<[u8]>> = "config",
            from_ms: u64 = "fromMs",
            notice: Option<u64> = "notice",
            program: Option<Id> = "program"
        },
        Notice = "notice" { topic: Rc<str> = "topic", notice: u64 = "notice" },
        Stays = "stays" { topic: Rc<str> = "topic" },
    }
}
record! {
    /// Asset freeze authorization check requested by `rules` from `book` (book reads `asset/<id>` and checks `decides(&freezer)`).
    CheckFreeze { unit: Option<Id> = "unit", resource_id: Id = "resourceId", }
}
record! {
    /// Handed down from `rules` (`admit`) to `book` (`given.each`), Spec 03 §2.2.
    RulesToBook {
        changes: Vec<ProgramChange> = "changes",
        /// One for each signer, in their order. None: they wrote the entry (`signed::authenticate`).
        signatures: Vec<Option<Signature>> = "signatures",
        check_freezes: Vec<CheckFreeze> = "checkFreezes",
    }
}
record! {
    /// An account and a freezable asset in it from which something went to somebody else in this deal (Spec 03 §2.2).
    LeftHolder { at: Id = "at", of: Id = "of", }
}
/// Per-freeze verdict code returned in `BookToRules.freezes`.
pub const FREEZE_OK: u8 = 0;
pub const FREEZE_NOT_FREEZABLE: u8 = 1;
pub const FREEZE_NOT_ALLOWED: u8 = 2;
pub const FREEZE_UNKNOWN_RESOURCE: u8 = 3;
pub const FREEZE_WRONG_KIND: u8 = 4;

record! {
    /// Handed up from `book` (`settle`) to `rules` (`below[0].up`), Spec 03 §2.2.
    BookToRules {
        left: Vec<LeftHolder> = "left",
        /// For each `CheckFreeze`: `FREEZE_*` code above, packed one byte per request.
        freezes: Rc<[u8]> = "freezes",
    }
}

// ---- Book configuration ----

names! { BookConfigFormat { V1 = "chronolog-ledger/book-config/1", } }
record! {
    /// Configuration of the money book module (Spec 05 §5, Spec 07 §3.1).
    BookConfig {
        format: BookConfigFormat = "format",
        max_fuel: u64 = "maxFuel",
        /// Default notice period in ms for every thing begun under this book (>= 4 days for vaults).
        notice_ms: u64 = "noticeMs",
        /// Others check each of its steps, so none may be too large to be shown (`work::MAX_STEP_BYTES`).
        checkable: bool = "checkable",
    }
}
impl BookConfig {
    pub fn of(bytes: &[u8]) -> Read<Self> {
        let c: Self = crate::cbor::decode(bytes)?;
        ensure(c.max_fuel >= 1)?;
        Ok(c)
    }
}
