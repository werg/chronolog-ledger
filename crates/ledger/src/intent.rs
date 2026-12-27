//! What the signers of a transition sign, and what is entered: the money book's part of it (`types::Order`) and what only the rules look at.
use crate::admission::AdmissionAct;
use crate::ask::Ask;
use crate::cbor::encode;
use crate::freezing::{Freeze, Holder};
use crate::ids::{content_ref, prefixed, DomainId, Id, Signature};
use crate::record;
use crate::rows::{Source, Take, Want};
use crate::state::StateAt;
use crate::topics::{Named, Uses, MAX_NAMED};
use crate::types::{Definition, Once, Order};
use crate::{admission, freezing, kernel};
use alloc::{rc::Rc, vec::Vec};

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

impl IntentBody {
    pub fn tx_id(&self) -> Id {
        prefixed("chronolog-ledger/tx/v2", &encode(self))
    }
    /// The transition without who signs it, what statements it relies on and how much it shows, for whoever agrees to it before that is known. All of `once` is in it,
    /// so what they agreed to happens at most once.
    pub fn plan_id(&self) -> Id {
        prefixed("chronolog-ledger/plan/v1", &encode(&Self { signers: Vec::new(), statements: Vec::new(), shows: 0, ..self.clone() }))
    }
    /// What of it the money book is told.
    pub fn order(&self) -> Order<'_> {
        Order {
            asks: &self.asks,
            once: &self.once,
            rows: &self.rows,
            takes: &self.takes,
            wants: &self.wants,
            definitions: &self.definitions,
            programs: &self.programs,
            signers: &self.signers,
            statements: &self.statements,
            valid_from_ms: self.valid_from_ms,
            valid_until_ms: self.valid_until_ms,
            log_id: &self.log_id,
            domain_id: &self.domain_id,
        }
    }
    /// What follows from it alone. What it says that makes no sense is left out here, and refused when it is judged.
    pub fn named(&self, looks: Vec<StateAt>) -> Named {
        let (tx_id, programs) = (self.tx_id(), self.programs.iter().map(|p| content_ref(p)).collect::<Vec<_>>());
        let mut uses = Uses::default();
        if kernel::fits(self) {
            uses = Uses::of(&self.order(), &tx_id, &programs, &looks);
            freezing::name(self, &mut uses);
            admission::name(self, &programs, &mut uses);
        }
        if uses.iter().len() > MAX_NAMED {
            uses = Uses::default();
        }
        Named { uses, tx_id, programs, looks }
    }
}
