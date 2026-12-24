//! Something of another ledger, with what convinces this one of it: the state a committee signed, and the
//! path from the root of all its topics to the row, or to the gap where it would be. Anyone may carry an import; it
//! needs no trust in who does. The committee comes with it and may be anyone's: whether to believe it is for
//! the thing it is for.
use crate::cbor::encode;
use crate::ids::{prefixed, Amount, DomainId, Id};
use crate::quorum::{verify, Certified};
use crate::state::{require, Balance, Host, Key, Rule, Table, Topic};
use crate::tree::proves;
use crate::types::Mark;
use crate::{choice, record};
use alloc::{rc::Rc, vec::Vec};

choice! {
    /// What an import shows of another ledger's state.
    ImportedRow {
        /// A row of a thing's state; under an empty key, which program it has.
        State = "state" { thing: Id = "thing", value: Rc<[u8]> = "value", key: Rc<[u8]> = "rowKey" },
        /// What an account holds; never zero, since an empty account has no row.
        Account = "account" { balance: Amount = "balance", resource_id: Id = "resourceId", principal: Id = "principalId" },
        /// That the thing `actor` has not used `import_id` there.
        Unused = "unused" { actor: Id = "actor", import_id: Id = "importId" },
    }
}
record! { LedgerImport {
    row: ImportedRow = "row",
    /// A witness of the state tree for that one row.
    proof: Rc<[u8]> = "proof",
    certified: Certified = "certified",
} }
choice! {
    /// What of a row is its name.
    RowName {
        State = "state" { thing: Id = "thing", value: Rc<[u8]> = "value", key: Rc<[u8]> = "rowKey" },
        Account = "account" { through_ms: u64 = "throughMs", resource_id: Id = "resourceId", principal: Id = "principalId" },
        Unused = "unused" { actor: Id = "actor", import_id: Id = "importId", through_ms: u64 = "throughMs" },
    }
}
record! { ImportName { row: RowName = "row", log_id: Id = "logId", domain_id: DomainId = "domainId", } }
/// One that a transition brings, checked, and the thing it is for.
pub struct Imported<'a> {
    pub id: Id,
    pub by: Id,
    pub from: &'a LedgerImport,
}

fn name(row: RowName, log_id: &Id, domain_id: &DomainId) -> Id {
    prefixed("chronolog-ledger/import/v3", &encode(&ImportName { row, log_id: *log_id, domain_id: domain_id.clone() }))
}
/// What a row of a thing's state is called where it is imported.
pub fn state_import(log_id: &Id, domain_id: &DomainId, thing: Id, key: &[u8], value: &[u8]) -> Id {
    name(RowName::State { thing, value: value.into(), key: key.into() }, log_id, domain_id)
}

impl LedgerImport {
    /// What an import is called, whichever committee and signatures prove it. What an account holds, or that something is missing, is named as of a time, since
    /// it changes; what stands in a row of state counts once, whenever it does.
    pub fn id(&self) -> Id {
        let a = &self.certified.attestation;
        let row = match &self.row {
            ImportedRow::State { thing, value, key } => return state_import(&a.log_id, &a.domain_id, *thing, key, value),
            ImportedRow::Account { resource_id, principal, .. } => {
                RowName::Account { through_ms: a.through_ms, resource_id: *resource_id, principal: *principal }
            }
            ImportedRow::Unused { actor, import_id } => RowName::Unused { actor: *actor, import_id: *import_id, through_ms: a.through_ms },
        };
        name(row, &a.log_id, &a.domain_id)
    }
    /// The row of the source's tables it shows, and what is in it; none when it says there is no such row.
    pub fn entry(&self) -> (Key, Option<Vec<u8>>) {
        match &self.row {
            ImportedRow::State { key, thing, value } => ((Topic::Account(*thing), Table::State, key.to_vec()), Some(value.to_vec())),
            ImportedRow::Account { balance, resource_id, principal } => {
                ((Topic::Account(*principal), Table::Balances, resource_id.to_vec()), Balance { amount: *balance }.row())
            }
            ImportedRow::Unused { actor, import_id } => ((Topic::Account(*actor), Table::Marks, Mark::Import { id: *import_id }.key()), None),
        }
    }
    /// Check what it proves: its committee signed the state it names, and the row is in that state's tables,
    /// or missing from them. Who the committee is is not judged here: the thing it is for sees that.
    pub fn check(&self, host: &impl Host) -> Rule<()> {
        verify(&self.certified, host)?;
        let small = !matches!(&self.row, ImportedRow::Account { balance, .. } if !balance.is_u128() || *balance == Amount::ZERO);
        let (key, value) = self.entry();
        let shown = proves(&self.certified.attestation.state_root, &key, value.as_deref(), &self.proof);
        require(small && shown, "import:not_in_state")
    }
}
