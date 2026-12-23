//! What a predicate sees of a transition (Spec 04): everything the kernel has checked, nothing it has not.
use crate::accounts::Touched;
use crate::capabilities::Act;
use crate::ids::{sha256, Amount, Id};
use crate::imports::{ImportedRow, LedgerImport};
use crate::types::{
    CapabilitySpec, Direction, Identity, IntentBody, OwnershipGuard, ProposedObject, ResourceDelta, ResourceEntry, StatementCore, Target,
    TargetKind, VersionedObject,
};
use alloc::rc::Rc;
use crl_core::{Context, Val, Views};

/// An import the transition names, checked.
pub struct Imported<'a> {
    pub id: Id,
    pub target: &'a Target,
    pub from: &'a LedgerImport,
    pub configured: bool,
}
pub struct Checked<'a> {
    pub body: &'a IntentBody,
    pub tx_id: Id,
    pub plan_id: Id,
    pub effective_time_ms: u64,
    pub inputs: &'a [VersionedObject],
    pub outputs: &'a [VersionedObject],
    pub refs: &'a [VersionedObject],
    pub statements: &'a [(Id, &'a StatementCore)],
    pub imports: &'a [Imported<'a>],
    pub acts: &'a [Act<'a>],
    pub accounts: &'a [Touched<'a>],
    /// Roles the log's authority grants, with who has them.
    pub roles: &'a [(Id, Rc<[u8]>)],
}

fn all<T>(xs: &[T], view: impl FnMut(&T) -> Val) -> Val {
    Val::List(xs.iter().map(view).collect())
}
fn id(x: &Id) -> Val {
    Val::word(*x)
}
fn amount(n: &Amount) -> Val {
    Val::word(n.0)
}
fn number(n: u32) -> Val {
    Val::Num(n as u64)
}
/// A record's fields, in the order of its type: that of their names' bytes.
macro_rules! record {
    ($($name:literal: $value:expr,)*) => {{
        const _: () = assert!(in_order(&[$($name),*]));
        Val::List([$($value),*].into())
    }};
}
const fn in_order(names: &[&str]) -> bool {
    let mut i = 1;
    while i < names.len() {
        let (a, b) = (names[i - 1].as_bytes(), names[i].as_bytes());
        let mut j = 0;
        while j < a.len() && j < b.len() && a[j] == b[j] {
            j += 1;
        }
        if j == b.len() || j < a.len() && a[j] > b[j] {
            return false;
        }
        i += 1;
    }
    true
}
/// One of two or more cases, by the place of its name in that order.
fn case(at: u32, x: Val) -> Val {
    Val::Case(at, x.into())
}
fn text_hash(s: &str) -> Val {
    id(&sha256(s.as_bytes()))
}
pub fn target_view(t: &Target) -> Val {
    let at = match t.kind {
        TargetKind::Grant => 0,
        TargetKind::Input => 1,
        TargetKind::Output => 2,
        TargetKind::ResourceDelta => 3,
        TargetKind::Revocation => 4,
        TargetKind::Withdrawal => 5,
    };
    case(at, number(t.index))
}
fn entry(r: &ResourceEntry) -> Val {
    record! { "amount": amount(&r.quantity()), "resourceId": id(&r.resource_id), "units": all(r.units(), id), }
}
fn ownership(g: &OwnershipGuard) -> Val {
    match g {
        OwnershipGuard::Immutable {} => case(0, Val::unit()),
        OwnershipGuard::Predicate { check_on_init, params, program } => {
            case(1, record! { "checkOnInit": Val::Bool(*check_on_init), "paramsDigest": id(params), "predicateRef": id(&program.0), })
        }
        OwnershipGuard::Principal { principal } => case(2, id(principal)),
        OwnershipGuard::Shared { domain_id, params, program } => {
            case(3, record! { "domainIdHash": text_hash(domain_id), "paramsDigest": id(params), "predicateRef": id(&program.0), })
        }
    }
}
/// What an object, an output and an imported object show alike.
struct Common {
    datum: Val,
    datum_hash: Val,
    has_capability: Val,
    object_id: Val,
    ownership: Val,
    resources: Val,
    version: Val,
}
fn common(o: &VersionedObject) -> Common {
    Common {
        datum: Val::Bytes(o.datum.shared()),
        datum_hash: id(&sha256(&o.datum)),
        has_capability: Val::Bool(o.capability.is_some()),
        object_id: id(&o.object_id),
        ownership: ownership(&o.ownership),
        resources: all(&o.resources, entry),
        version: Val::Num(o.version),
    }
}
fn object_view(o: &VersionedObject) -> Val {
    let (c, p) = (common(o), &o.provenance);
    let provenance =
        record! { "createdTxId": id(&p.created_tx), "originDomainIdHash": text_hash(&p.origin_domain_id), "originLogId": id(&p.origin_log_id), };
    record! {
        "datumBytes": c.datum,
        "datumHash": c.datum_hash,
        "hasCapability": c.has_capability,
        "objectId": c.object_id,
        "ownership": c.ownership,
        "provenance": provenance,
        "resources": c.resources,
        "version": c.version,
    }
}
fn output_view(o: &VersionedObject, p: &ProposedObject) -> Val {
    let c = common(o);
    // A payment into an account looks like a new object
    let identity = match p.identity {
        Identity::Successor { input } => case(1, number(input)),
        _ => case(0, Val::unit()),
    };
    record! {
        "allocatedTo": Val::some(p.allocated_to.map(number)),
        "datumBytes": c.datum,
        "datumHash": c.datum_hash,
        "hasCapability": c.has_capability,
        "identity": identity,
        "objectId": c.object_id,
        "ownership": c.ownership,
        "resources": c.resources,
        "version": c.version,
    }
}
fn delta_view(d: &ResourceDelta) -> Val {
    record! {
        "authorizingCapObjectId": Val::some(d.capability.as_ref().map(|r| id(&r.object_id))),
        "direction": case((d.direction == Direction::Mint) as u32, Val::unit()),
        "entry": entry(&d.entry),
    }
}
fn row_view(row: &ImportedRow) -> Val {
    match row {
        ImportedRow::Account { balance, resource_id, principal } => {
            case(0, record! { "balance": amount(balance), "owner": id(principal), "resourceId": id(resource_id), })
        }
        ImportedRow::Object { object } => {
            let c = common(object);
            let object = record! {
                "datumBytes": c.datum,
                "datumHash": c.datum_hash,
                "hasCapability": c.has_capability,
                "objectId": c.object_id,
                "ownership": c.ownership,
                "resources": c.resources,
                "version": c.version,
            };
            case(1, object)
        }
        ImportedRow::Unused { actor, import_id } => case(2, record! { "actor": id(actor), "importId": id(import_id), }),
    }
}
fn import_view(x: &Imported) -> Val {
    let a = &x.from.attestation;
    record! {
        "committee": id(&a.committee),
        "configured": Val::Bool(x.configured),
        "importId": id(&x.id),
        "row": row_view(&x.from.row),
        "sourceDomainIdHash": text_hash(&a.domain_id),
        "sourceLogId": id(&a.log_id),
        "stateRoot": id(&a.state_root),
        "target": target_view(x.target),
        "throughMs": Val::Num(a.through_ms),
    }
}
fn statement_view((digest, core): &(Id, &StatementCore)) -> Val {
    record! {
        "digest": id(digest),
        "payload": Val::Bytes(core.payload.shared()),
        "signers": all(&core.signers, id),
        "typeId": id(&core.type_id),
    }
}
fn act_view(a: &Act) -> Val {
    let CapabilitySpec::Act { scope, grantor, bound, object } = a.spec else { return Val::None };
    record! {
        "amount": amount(&a.amount),
        "boundDigest": Val::some(bound.as_ref().map(id)),
        "grantor": id(grantor),
        "holder": Val::some(a.holder.as_ref().map(id)),
        "scope": Val::bytes(scope.as_bytes()),
        "target": target_view(&a.target),
        "targetObjectId": Val::some(object.as_ref().map(id)),
    }
}
fn account_view(a: &Touched) -> Val {
    record! {
        "balance": Val::some(a.shown().as_ref().map(amount)),
        "object": Val::some(a.object.map(|o| id(&o.object_id))),
        "owner": id(&a.owner),
        "paidIn": amount(&a.paid_in),
        "resourceId": id(&a.resource_id),
        "takenOut": amount(&a.taken_out),
    }
}

/// What every predicate of one transition sees, made once: `Context::of` adds what is one predicate's alone.
pub fn context(views: &Views, t: &Checked) -> Option<Context> {
    let (b, own) = (t.body, Val::None);
    let outputs = t.outputs.iter().zip(&b.outputs).map(|(o, p)| output_view(o, p)).collect();
    // The order of `encodeTransitionContext`
    let values = [
        own.clone(),
        own.clone(),
        own.clone(),
        id(&b.log_id),
        text_hash(&b.domain_id),
        id(&t.tx_id),
        id(&t.plan_id),
        own,
        Val::Num(b.cut_ms),
        Val::Num(t.effective_time_ms),
        all(t.inputs, object_view),
        all(t.refs, object_view),
        Val::List(outputs),
        all(&b.deltas, delta_view),
        all(t.imports, import_view),
        all(t.statements, statement_view),
        all(t.acts, act_view),
        all(t.accounts, account_view),
        all(&b.signers, id),
    ];
    Context::new(views, values, t.roles.into())
}
