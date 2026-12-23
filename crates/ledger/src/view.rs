//! What a predicate sees of a transition (Spec 04): everything the kernel has checked, nothing it has not.
use crate::accounts::Touched;
use crate::capabilities::Act;
use crate::ids::{sha256, Amount, Id};
use crate::imports::{ImportedRow, LedgerImport};
use crate::state::{require, OrRefuse, Rule};
use crate::types::{
    CapabilitySpec, Direction, Identity, IntentBody, OwnershipGuard, ProposedObject, ResourceEntry, StatementCore, Target, TargetKind,
    VersionedObject,
};
use alloc::{rc::Rc, vec, vec::Vec};
use crl_core::cbor::V;

const MAX_CONTEXT_BYTES: usize = 65536;
const MAX_ROLES: usize = 256;
const MAX_ROLE_BYTES: usize = 64;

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
    pub at_ms: u64,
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

fn list(xs: Vec<V>) -> V {
    V::array(xs)
}
fn all<T>(xs: &[T], view: impl FnMut(&T) -> V) -> V {
    list(xs.iter().map(view).collect())
}
fn id(x: &Id) -> V {
    V::bytes(x)
}
fn amount(n: &Amount) -> V {
    V::bytes(&n.0)
}
fn some(x: Option<V>) -> V {
    x.map_or(V::Null, |x| list(vec![V::Uint(1), x]))
}
fn case(name: &str, x: V) -> V {
    list(vec![V::text(name), x])
}
/// A record whose fields are given in the order of the canonical form.
fn fields<const N: usize>(all: [(&str, V); N]) -> V {
    debug_assert!(all.windows(2).all(|w| (w[0].0.len(), w[0].0) < (w[1].0.len(), w[1].0)));
    V::Map(all.into_iter().map(|(k, v)| (V::text(k), v)).collect())
}
pub fn unit() -> V {
    fields([("_unit", V::Bool(true))])
}
fn text_hash(s: &str) -> V {
    id(&sha256(s.as_bytes()))
}
fn target_view(t: &Target) -> V {
    let name = match t.kind {
        TargetKind::Input => "Input",
        TargetKind::Output => "OutputInit",
        TargetKind::ResourceDelta => "ResourceDelta",
        TargetKind::Withdrawal => "Withdrawal",
        TargetKind::Grant => "Grant",
        TargetKind::Revocation => "Revocation",
    };
    case(name, V::Uint(t.index as u64))
}
fn entry(r: &ResourceEntry) -> V {
    fields([("units", all(r.units(), id)), ("amount", amount(&r.quantity())), ("resourceId", id(&r.resource_id))])
}
fn ownership(g: &OwnershipGuard) -> V {
    match g {
        OwnershipGuard::Immutable {} => case("Immutable", unit()),
        OwnershipGuard::Principal { principal } => case("OwnedByPrincipal", id(principal)),
        OwnershipGuard::Shared { domain_id, params, program } => {
            let of = [("domainIdHash", text_hash(domain_id)), ("paramsDigest", id(params)), ("predicateRef", id(&program.0))];
            case("SharedByPredicate", fields(of))
        }
        OwnershipGuard::Predicate { check_on_init, params, program } => {
            let of = [("checkOnInit", V::Bool(*check_on_init)), ("paramsDigest", id(params)), ("predicateRef", id(&program.0))];
            case("OwnedByPredicate", fields(of))
        }
    }
}
/// What an object, an output and an imported object show alike, in the order of the canonical form.
struct Common {
    version: V,
    object_id: V,
    datum_hash: V,
    ownership: V,
    resources: V,
    datum: V,
    has_capability: V,
}
fn common(o: &VersionedObject) -> Common {
    Common {
        version: V::Uint(o.version),
        object_id: id(&o.object_id),
        datum_hash: id(&sha256(&o.datum)),
        ownership: ownership(&o.ownership),
        resources: all(&o.resources, entry),
        datum: V::Bytes(o.datum.shared()),
        has_capability: V::Bool(o.capability.is_some()),
    }
}
fn object_view(o: &VersionedObject) -> V {
    let (c, p) = (common(o), &o.provenance);
    let provenance =
        [("createdTxId", id(&p.created_tx)), ("originLogId", id(&p.origin_log_id)), ("originDomainIdHash", text_hash(&p.origin_domain_id))];
    fields([
        ("version", c.version),
        ("objectId", c.object_id),
        ("datumHash", c.datum_hash),
        ("ownership", c.ownership),
        ("resources", c.resources),
        ("datumBytes", c.datum),
        ("provenance", fields(provenance)),
        ("hasCapability", c.has_capability),
    ])
}
fn output_view(o: &VersionedObject, p: &ProposedObject) -> V {
    let c = common(o);
    // A payment into an account looks like a new object
    let identity = match p.identity {
        Identity::Successor { input } => case("Successor", V::Uint(input as u64)),
        _ => case("Fresh", unit()),
    };
    fields([
        ("version", c.version),
        ("identity", identity),
        ("objectId", c.object_id),
        ("datumHash", c.datum_hash),
        ("ownership", c.ownership),
        ("resources", c.resources),
        ("datumBytes", c.datum),
        ("allocatedTo", some(p.allocated_to.map(|i| V::Uint(i as u64)))),
        ("hasCapability", c.has_capability),
    ])
}
fn row_view(row: &ImportedRow) -> V {
    match row {
        ImportedRow::Object { object } => {
            let c = common(object);
            let of = [
                ("version", c.version),
                ("objectId", c.object_id),
                ("datumHash", c.datum_hash),
                ("ownership", c.ownership),
                ("resources", c.resources),
                ("datumBytes", c.datum),
                ("hasCapability", c.has_capability),
            ];
            case("Object", fields(of))
        }
        ImportedRow::Account { balance, resource_id, principal } => {
            case("Account", fields([("owner", id(principal)), ("balance", amount(balance)), ("resourceId", id(resource_id))]))
        }
        ImportedRow::Unused { actor, import_id } => case("Unused", fields([("actor", id(actor)), ("importId", id(import_id))])),
    }
}
fn import_view(x: &Imported) -> V {
    let a = &x.from.attestation;
    fields([
        ("row", row_view(&x.from.row)),
        ("target", target_view(x.target)),
        ("importId", id(&x.id)),
        ("committee", id(&a.committee)),
        ("stateRoot", id(&a.state_root)),
        ("throughMs", V::Uint(a.through_ms)),
        ("configured", V::Bool(x.configured)),
        ("sourceLogId", id(&a.log_id)),
        ("sourceDomainIdHash", text_hash(&a.domain_id)),
    ])
}
fn act_view(a: &Act) -> V {
    let CapabilitySpec::Act { scope, grantor, bound, object } = a.spec else { return V::Null };
    fields([
        ("scope", V::bytes(scope.as_bytes())),
        ("amount", amount(&a.amount)),
        ("holder", some(a.holder.as_ref().map(id))),
        ("target", target_view(&a.target)),
        ("grantor", id(grantor)),
        ("boundDigest", some(bound.as_ref().map(id))),
        ("targetObjectId", some(object.as_ref().map(id))),
    ])
}
fn account_view(a: &Touched) -> V {
    fields([
        ("owner", id(&a.owner)),
        ("object", some(a.object.map(|o| id(&o.object_id)))),
        ("paidIn", amount(&a.paid_in)),
        ("balance", amount(&a.balance)),
        ("takenOut", amount(&a.taken_out)),
        ("resourceId", id(&a.resource_id)),
    ])
}

/// The context of every predicate of one transition: what they all see is made once.
pub struct Context(Vec<V>);
impl Context {
    pub fn new(t: &Checked) -> Self {
        let b = t.body;
        let delta = |d: &crate::types::ResourceDelta| {
            let direction = case(if d.direction == Direction::Mint { "Mint" } else { "Burn" }, unit());
            let capability = some(d.capability.as_ref().map(|r| id(&r.object_id)));
            fields([("entry", entry(&d.entry)), ("direction", direction), ("authorizingCapObjectId", capability)])
        };
        let statement = |(digest, core): &(Id, &StatementCore)| {
            let payload = V::Bytes(core.payload.shared());
            fields([("digest", id(digest)), ("typeId", id(&core.type_id)), ("payload", payload), ("signers", all(&core.signers, id))])
        };
        // The order of `encodeTransitionContext`; what differs from one predicate to the next is null here
        Self(vec![
            V::Null,
            V::Null,
            V::Null,
            id(&b.log_id),
            text_hash(&b.domain_id),
            id(&t.tx_id),
            id(&t.plan_id),
            V::Null,
            V::Uint(b.cut_ms),
            V::Uint(t.at_ms),
            all(t.inputs, object_view),
            all(t.refs, object_view),
            list(t.outputs.iter().zip(&b.outputs).map(|(o, p)| output_view(o, p)).collect()),
            all(&b.deltas, delta),
            all(t.imports, import_view),
            all(t.statements, statement),
            all(t.acts, act_view),
            all(t.accounts, account_view),
            all(&b.signers, id),
            all(t.roles, |(who, role)| list(vec![id(who), V::Bytes(role.clone())])),
        ])
    }
    /// What one predicate sees. `guarded` is the object it answers for, none for a resource's policy.
    pub fn of(&self, target: &Target, program: &V, name: &Id, guarded: Option<&VersionedObject>, redeemer: &[u8], roles: &[(Id, Rc<[u8]>)]) -> Rule<V> {
        let mut all = self.0.clone();
        let nothing = unit().encode();
        all[0] = target_view(target);
        all[2] = crl_core::fits_datum(program, guarded.map_or(&nothing, |o| &o.datum)).or_refuse("predicate:bad_datum")?;
        all[1] = crl_core::fits_redeemer(program, redeemer).or_refuse("predicate:bad_redeemer")?;
        all[7] = id(name);
        let context = list(all);
        let roles = roles.len() <= MAX_ROLES && roles.iter().all(|(_, role)| role.len() <= MAX_ROLE_BYTES);
        require(roles && context.encode().len() <= MAX_CONTEXT_BYTES, "bounds:exceeded")?;
        Ok(context)
    }
}
