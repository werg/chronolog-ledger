//! Layer-1 rules configuration (Spec 05 §5, Spec 07 §8).
use book::cbor::{decode, encode, ensure, Read};
use book::ids::{prefixed, DomainId, Id};
use book::imports::ShownFrom;
use book::types::BookConfig;
use book::{names, record};
use alloc::rc::Rc;

names! { RulesConfigFormat { V1 = "chronolog-ledger/rules-config/1", } }

record! {
    /// The home ledger that checks this ledger's steps via a vault, if any (Spec 07 §8).
    Home {
        log_id: Id = "logId",
        source: Option<Rc<str>> = "source",
        domain_id: DomainId = "domainId",
    }
}
impl Home {
    pub fn matches(&self, of: &ShownFrom) -> bool {
        match of {
            ShownFrom::Source { name } => self.source.as_deref() == Some(name.as_ref()),
            ShownFrom::Log { log_id, domain_id } => *log_id == self.log_id && *domain_id == self.domain_id,
            ShownFrom::SelfDomain { .. } | ShownFrom::None {} => false,
        }
    }
}

record! {
    /// Configuration of the rules module.
    /// No `programs: open | genesis` and no `admission` — Chronolog owns laws and kinds (§4).
    RulesConfig {
        book: Id = "book",
        home: Option<Home> = "home",
        format: RulesConfigFormat = "format",
        max_fuel: u64 = "maxFuel",
        /// Null: the book that the ledger began with. The time is the members' to say, so an announcement made twice changes nothing.
        book_from: Option<u64> = "bookFrom",
        notice_ms: u64 = "noticeMs",
        book_config: Rc<[u8]> = "bookConfig",
    }
}
impl RulesConfig {
    pub fn of(bytes: &[u8]) -> Read<Self> {
        let c: Self = decode(bytes)?;
        let bc = BookConfig::of(&c.book_config)?;
        // Else the book would take a transaction that these rules find too large. Whoever asked for it at home would close the vault there, since nobody could carry it out
        let room = bc.max_fuel.min(book::work::MOST_SHOWN).saturating_add(crate::work::most_for_carried());
        ensure(c.max_fuel >= 1 && bc.checkable == c.home.is_some() && (c.home.is_none() || c.max_fuel >= room))?;
        Ok(c)
    }
}

record! {
    RulesIdentity {
        log_id: Id = "logId",
        config: Rc<[u8]> = "config",
        module: Id = "module",
        domain_id: DomainId = "domainId",
    }
}

/// Content hash identifying a rules binding `(log, domain, module, config)` for `Own.rules` opt-in pinning.
pub fn rules_hash(log_id: Id, domain_id: &DomainId, module: Id, config: &[u8]) -> Id {
    let id = RulesIdentity { log_id, config: config.into(), module, domain_id: domain_id.clone() };
    prefixed("chronolog-ledger/rules/v1", &encode(&id))
}
