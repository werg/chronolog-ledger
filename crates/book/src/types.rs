//! Spec 03's types that the money book knows: assets, marks, statements, and what it is told to do.
use crate::ask::Ask;
use crate::cbor::{encode, Canonical};
use crate::ids::{marked, prefixed, Amount, DomainId, Id, Signature};
use crate::rows::{Source, Take, Want};
use crate::state::{Table, Topic};
use crate::{choice, names, record};
use alloc::{rc::Rc, vec::Vec};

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
    /// What is carried out at most once, whoever signs it and however often: an intention, and the account where its mark lies. That is one of
    /// the signers, or a thing that is asked here.
    Once { at: Id = "at", id: Id = "id", }
}
impl Once {
    /// The minute after which it cannot be tried any more, which its id begins with. None if that never comes.
    pub fn until(&self) -> Option<u32> {
        until(&self.id)
    }
    pub fn mark(&self) -> (Topic, Mark) {
        (Topic::Account(self.at), Mark::Once { id: self.id })
    }
}
fn until([a, b, c, d, ..]: &Id) -> Option<u32> {
    Some(u32::from_be_bytes([*a, *b, *c, *d])).filter(|n| *n != u32::MAX)
}
/// A length of time that marks of what was carried out lie together for, in minutes: 32 days. Nothing can be tried for longer.
pub const ONCE_PERIOD: u32 = 32 * 24 * 60;

choice! {
    /// Something that can happen once in a topic, and has.
    Mark {
        /// An intention was carried out in the name of this account.
        Once = "once" { id: Id = "onceId" },
        /// This unit of the collection was made. It can be destroyed, and is never made again.
        Unit = "unit" { unit: Id = "unit" },
    }
}
impl Mark {
    /// Where its row is, and which period that table is for, if the mark goes some time.
    pub fn table(&self) -> (Table, Option<u32>) {
        let period = if let Self::Once { id } = self { until(id).map(|n| n / ONCE_PERIOD) } else { None };
        (period.map_or(Table::Marks, |n| if n % 2 == 0 { Table::MarksEven } else { Table::MarksOdd }), period)
    }
    /// The first byte says what of the two it is, since people choose the ids of what they carry out.
    pub fn key(&self) -> Vec<u8> {
        match self {
            Self::Once { id } => [&[0], &id[..]].concat(),
            Self::Unit { unit } => [&[Self::UNIT], &unit[..]].concat(),
        }
    }
    pub const UNIT: u8 = 2;
}
record! {
    /// By which transaction.
    Marked { tx_id: Id = "txId", }
}
record! {
    /// Something principals signed outside the transition: an agreement, a vote, a quote. `type_id` is the
    /// hash of the type's name; `payload` is canonical CBOR the type defines.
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

/// All of a transition that the money book is told. What else its signers signed is between them and the rules.
#[derive(Clone, Copy)]
pub struct Order<'a> {
    pub asks: &'a [Ask],
    pub once: &'a Once,
    pub rows: &'a [Source],
    pub takes: &'a [Take],
    pub wants: &'a [Want],
    pub definitions: &'a [Definition],
    pub programs: &'a [Rc<[u8]>],
    pub signers: &'a [Id],
    /// The statements it relies on, by their digests.
    pub statements: &'a [Id],
    pub valid_from_ms: Option<u64>,
    pub valid_until_ms: Option<u64>,
    pub log_id: &'a Id,
    pub domain_id: &'a DomainId,
}
impl Order<'_> {
    pub fn signed_by(&self, id: &Id) -> bool {
        self.signers.contains(id)
    }
}
