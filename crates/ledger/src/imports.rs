//! Something of another ledger, with what convinces this one of it: the state a committee signed, and the
//! path from the root of all its topics to the row, or to the gap where it would be. Anyone may carry an import; it
//! needs no trust in who does. The committee comes with it and may be anyone's: whether to believe it is for
//! the predicate that acts on it.
use crate::cbor::{encode, head, write_text, Cbor};
use crate::ids::{field_hash, sha256, Amount, DomainId, Id};
use crate::quorum::{verify, Attestation, Certificate, Member};
use crate::state::{pair, require, Balance, Host, Key, Rule, Table, Topic};
use crate::tree::proves;
use crate::types::VersionedObject;
use crate::{choice, record};
use alloc::{rc::Rc, vec::Vec};

choice! {
    /// What an import shows of another ledger's state.
    ImportedRow {
        Object = "object" { object: VersionedObject = "object" },
        /// What an account holds; never zero, since an empty account has no row.
        Account = "account" { balance: Amount = "balance", resource_id: Id = "resourceId", principal: Id = "principalId" },
        /// That nobody has used up `import_id` there for the resource `actor`.
        Unused = "unused" { actor: Id = "actor", import_id: Id = "importId" },
    }
}
record! { LedgerImport {
    row: ImportedRow = "row",
    proof: Rc<[u8]> = "proof",
    committee: Vec<Member> = "committee",
    attestation: Attestation = "attestation",
    certificate: Certificate = "certificate",
} }
record! {
    /// A ledger and the committee a log's authority believes about its state. It admits nothing by itself: a
    /// predicate sees whether an import is from one of these, and may ask for that instead of naming a committee.
    ImportSource { log_id: Id = "logId", domain_id: DomainId = "domainId", committee: Id = "committeeConfigHash", }
}

impl LedgerImport {
    /// What an import is called, whichever committee and signatures prove it. It is the hash of one map, so
    /// a predicate can compute it.
    pub fn id(&self) -> Id {
        let a = &self.attestation;
        field_hash("chronolog-ledger/import/v2", |out| {
            head(out, 5, 3);
            write_text(out, "row");
            head(out, 4, 2);
            let mut name = |kind: &str, fields: u64| {
                write_text(out, kind);
                head(out, 5, fields);
            };
            // One version of an object, or an account as of a time, since what it holds changes
            match &self.row {
                ImportedRow::Object { object } => {
                    name("Object", 2);
                    write_text(out, "version");
                    object.version.write(out);
                    write_text(out, "objectId");
                    object.object_id.write(out);
                }
                ImportedRow::Account { resource_id, principal, .. } => {
                    name("Account", 3);
                    write_text(out, "owner");
                    principal.write(out);
                    write_text(out, "throughMs");
                    a.through_ms.write(out);
                    write_text(out, "resourceId");
                    resource_id.write(out);
                }
                ImportedRow::Unused { actor, import_id } => {
                    name("Unused", 2);
                    write_text(out, "actor");
                    actor.write(out);
                    write_text(out, "importId");
                    import_id.write(out);
                }
            }
            write_text(out, "sourceLogId");
            a.log_id.write(out);
            write_text(out, "sourceDomainIdHash");
            sha256(a.domain_id.as_bytes()).write(out);
        })
    }
    /// The row of the source's tables it shows, and what is in it; none when it says there is no such row.
    pub fn entry(&self) -> (Key, Option<Vec<u8>>) {
        match &self.row {
            ImportedRow::Object { object } => ((object.held().topic(), Table::Objects, object.object_id.to_vec()), Some(encode(object))),
            ImportedRow::Account { balance, resource_id, principal } => {
                ((Topic::Account(*principal), Table::Balances, resource_id.to_vec()), Balance { amount: *balance }.row())
            }
            ImportedRow::Unused { actor, import_id } => ((Topic::Supply(*actor), Table::Imports, pair(actor, import_id)), None),
        }
    }
    /// Check what it proves: its committee signed the state it names, and the row is in that state's tables,
    /// or missing from them. Who the committee is is not judged here: the predicate it is for sees that.
    pub fn check(&self, host: &impl Host) -> Rule<()> {
        let a = &self.attestation;
        verify(a, &self.certificate, &self.committee, host)?;
        let here = !matches!(&self.row, ImportedRow::Object { object } if object.domain_id != a.domain_id);
        let small = !matches!(&self.row, ImportedRow::Account { balance, .. } if !balance.is_u128() || *balance == Amount::ZERO);
        let (key, value) = self.entry();
        let shown = proves(&a.state_root, &key, value.as_deref(), &self.proof);
        require(here && small && shown, "import:not_in_state")
    }
    /// Whether the log's authority names its ledger and committee.
    pub fn is_configured(&self, sources: &[ImportSource]) -> bool {
        let a = &self.attestation;
        sources.iter().any(|s| s.log_id == a.log_id && s.domain_id == a.domain_id && s.committee == a.committee)
    }
}
