//! Spec 03's types: assets, marks, signed statements and the intent that a transition's signers sign.
use crate::admission::AdmissionAct;
use crate::ask::Ask;
use crate::cbor::{encode, Canonical};
use crate::freezing::{Freeze, Holder};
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
record! { IntentBody {
    /// The things whose word it needs.
    asks: Vec<Ask> = "asks",
    once: Once = "once",
    /// The rows that `takes` take from, each once.
    rows: Vec<Source> = "rows",
    log_id: Id = "logId",
    /// Good under these rules of the ledger alone (`findings::rules_hash`). None: also under later ones (Spec 12 §6).
    rules: Option<Id> = "rules",
    /// How many bytes of other logs it shows at most (`imports::size`). It names them itself, so that whoever orders it and whoever judges it count the same.
    shows: u32 = "shows",
    /// All carried out or none (`rows::deal`).
    takes: Vec<Take> = "takes",
    wants: Vec<Want> = "wants",
    freezes: Vec<Freeze> = "freezes",
    /// Whose the laid rows are that it takes from, where what lies there can be frozen. The bytes of a balance say that themselves.
    holders: Vec<Holder> = "holders",
    signers: Vec<Id> = "signers",
    domain_id: DomainId = "domainId",
    /// Programs this transition adds to the ledger's.
    programs: Vec<Rc<[u8]>> = "programs",
    /// Law-governed program admission commits, claims, and convictions (Spec 17 §5-6).
    admissions: Vec<AdmissionAct> = "admissions",
    /// The statements it relies on, by their digests.
    statements: Vec<Id> = "statements",
    definitions: Vec<Definition> = "definitions",
    valid_from_ms: Option<u64> = "validFromMs",
    valid_until_ms: Option<u64> = "validUntilMs",
} }
record! {
    /// `signatures` has one place for each of the body's `signers`. It is empty for whoever signed the entry this comes in, and for nobody else:
    /// that signature covers the body too, and there is one way to write it.
    TransitionIntent { body: IntentBody = "body", signatures: Vec<Option<Signature>> = "signatures", }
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
record! { SignedStatement { core: StatementCore = "core", signatures: Vec<Signature> = "signatures", } }

impl IntentBody {
    pub fn tx_id(&self) -> Id {
        prefixed("chronolog-ledger/tx/v2", &encode(self))
    }
    /// The transition without who signs it, what statements it relies on and how much it shows, for whoever agrees to it before that is known. All of `once` is in it,
    /// so what they agreed to happens at most once.
    pub fn plan_id(&self) -> Id {
        prefixed("chronolog-ledger/plan/v1", &encode(&Self { signers: Vec::new(), statements: Vec::new(), shows: 0, ..self.clone() }))
    }
}
impl StatementCore {
    pub fn digest(&self) -> Id {
        prefixed("chronolog-ledger/statement/v1", &encode(self))
    }
}
