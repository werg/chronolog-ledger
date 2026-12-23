//! A committee's certificate over the state of a ledger it executed.
use crate::cbor::{encode, head, write_text, Cbor, Read, Reader};
use crate::ids::{field_hash, prefixed, principal_id, DomainId, Id, PublicKey, Signature};
use crate::state::{refuse, require, Fault, Host, Rule, Stop};
use crate::{names, record};
use alloc::{rc::Rc, vec::Vec};

record! { Attestation {
    log_id: Id = "logId",
    domain_id: DomainId = "domainId",
    contract_hash: Id = "contractHash",
    state_root: Id = "domainStateRoot",
    through_ms: u64 = "executedThroughMs",
    committee: Id = "committeeConfigHash",
    execution_frontier: Id = "executionFrontierHash",
    input_frontier: Id = "executedInputFrontierHash",
} }
names! { CertificateFormat { V1 = "chronolog-settlement-qc/v1", } }
names! { CertificateKind { Execution = "execution", } }
record! { Certificate {
    format: CertificateFormat = "format",
    kind: CertificateKind = "qcKind",
    signatures: Vec<Signature> = "signatures",
    signers: Rc<[u8]> = "signerBitmap",
    committee: Id = "committeeConfigHash",
} }
/// A member, with its id: the hash of its key, which the wire leaves out.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Member {
    pub key: PublicKey,
    pub id: Id,
    pub weight: u64,
}
impl Cbor for Member {
    fn read(r: &mut Reader) -> Read<Self> {
        r.fields(2)?;
        r.key("pubKey")?;
        let key = PublicKey::read(r)?;
        r.key("weight")?;
        Ok(Self { id: principal_id(&key), key, weight: r.uint()? })
    }
    fn write(&self, out: &mut Vec<u8>) {
        head(out, 5, 2);
        write_text(out, "pubKey");
        self.key.write(out);
        write_text(out, "weight");
        self.weight.write(out);
    }
}
/// The most members a committee may have: as many as fit in the statement by which it hands over.
pub const MAX_COMMITTEE: usize = 58;
/// Names a committee by the ids and weights of its members, so that a contract can compute it too.
pub fn committee_hash(members: &[Member]) -> Id {
    field_hash("chronolog-ledger/committee/v2", |out| {
        head(out, 4, members.len() as u64);
        for m in members {
            head(out, 5, 2);
            write_text(out, "id");
            m.id.write(out);
            write_text(out, "weight");
            m.weight.write(out);
        }
    })
}

/// Refused unless members with more than two thirds of the weight signed the attestation.
pub fn verify(a: &Attestation, c: &Certificate, members: &[Member], host: &impl Host) -> Rule<()> {
    let signing = signing(a, c, members).or_else(refuse)?;
    let message = message(a);
    // A host that has to look asks for all of them at once: each time it comes back, everything up to here is done again
    let mut asked = Ok(());
    for (m, s) in signing.iter().zip(&c.signatures) {
        match host.verify(&m.key, &message, s) {
            Err(Stop::Fault(Fault::Asked)) => asked = Err(Stop::Fault(Fault::Asked)),
            good => require(good?, "qc:invalid_signature")?,
        }
    }
    asked
}
/// What members sign.
pub fn message(a: &Attestation) -> Id {
    prefixed("chronolog-ledger/qc-exec/v2", &encode(a))
}
/// Those who are said to have signed, more than two thirds of the weight; else why it is no certificate.
pub fn signing<'a>(a: &Attestation, c: &Certificate, members: &'a [Member]) -> Result<Vec<&'a Member>, &'static str> {
    if members.is_empty() {
        return Err("qc:invalid_config");
    }
    if members.len() > MAX_COMMITTEE {
        return Err("qc:too_many_members");
    }
    let mut total = 0u64;
    for (i, m) in members.iter().enumerate() {
        if m.weight == 0 || i > 0 && members[i - 1].id >= m.id {
            return Err("qc:invalid_config");
        }
        total = total.checked_add(m.weight).ok_or("qc:weight_overflow")?;
    }
    let signing: Vec<&Member> =
        members.iter().enumerate().filter(|(i, _)| c.signers.get(i / 8).is_some_and(|b| b >> (i % 8) & 1 == 1)).map(|(_, m)| m).collect();
    let committee = committee_hash(members);
    if c.committee != committee || a.committee != committee {
        return Err("qc:context_mismatch");
    }
    if c.signers.len() != members.len().div_ceil(8) {
        return Err("qc:bitmap_length");
    }
    let tail = members.len() % 8;
    if tail > 0 && c.signers.last().is_some_and(|b| b >> tail != 0) {
        return Err("qc:nonzero_bitmap_padding");
    }
    if signing.len() != c.signatures.len() {
        return Err("qc:sig_count_mismatch");
    }
    let signed: u128 = signing.iter().map(|m| m.weight as u128).sum();
    if signed * 3 <= total as u128 * 2 {
        return Err("qc:insufficient_weight");
    }
    Ok(signing)
}
