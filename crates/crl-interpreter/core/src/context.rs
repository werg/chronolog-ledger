//! What a predicate sees of a transition (`encodeTransitionContext`).
use crate::cbor::{ensure, head_size, Malformed, Read, Reader};
use crate::program::Program;
use crate::types::{Shape, Ty, Types, Val};
use crate::u256::Word;
use alloc::{rc::Rc, vec::Vec};

const MAX_BYTES: usize = 65536;
const MAX_ROLES: usize = 256;
const MAX_ROLE_BYTES: usize = 64;

/// The places of the values that a predicate has for itself; every predicate of a transition sees the rest
/// alike.
pub const TARGET: usize = 0;
pub const REDEEMER: usize = 1;
pub const DATUM: usize = 2;
pub const PROGRAM: usize = 7;
pub const VALUES: usize = 19;

/// Roles the log's authority grants, with who has them.
pub type Roles = Rc<[(Word, Rc<[u8]>)]>;

/// The types of a context's values. Those of the redeemer and the datum are the program's to say.
pub struct Views {
    pub(crate) types: Types<'static>,
    pub(crate) of: [Ty; VALUES],
}
impl Default for Views {
    fn default() -> Self {
        let mut types = Types::new(None);
        let of = views(&mut types).expect("each of these is a type");
        Self { types, of }
    }
}

fn views(t: &mut Types<'static>) -> Read<[Ty; VALUES]> {
    let record = |t: &mut Types<'static>, fields: &[(&'static str, Ty)]| t.of(Shape::Record(fields.into()));
    let variant = |t: &mut Types<'static>, cases: &[(&'static str, Ty)]| t.of(Shape::Variant(cases.into()));
    let vector = |t: &mut Types<'static>, fields: &[(&'static str, Ty)], most| {
        let one = record(t, fields)?;
        t.of(Shape::Vec(one, most))
    };
    let (flag, u64, u256, id) = (t.of(Shape::Bool)?, t.of(Shape::U64)?, t.of(Shape::U256)?, t.of(Shape::Bytes32)?);
    let (datum, scope) = (t.of(Shape::Bytes(4096))?, t.of(Shape::Bytes(64))?);
    let (some_id, some_u64, some_u256, ids) = (t.of(Shape::Option(id))?, t.of(Shape::Option(u64))?, t.of(Shape::Option(u256))?, t.of(Shape::Vec(id, 16))?);
    let unit = record(t, &[("_unit", flag)])?;
    let private = record(t, &[("checkOnInit", flag), ("paramsDigest", id), ("predicateRef", id)])?;
    let shared = record(t, &[("domainIdHash", id), ("paramsDigest", id), ("predicateRef", id)])?;
    let owner = variant(
        t,
        &[("Immutable", unit), ("OwnedByPredicate", private), ("OwnedByPrincipal", id), ("SharedByPredicate", shared)],
    )?;
    let entry = [("amount", u256), ("resourceId", id), ("units", ids)];
    let (resources, entry) = (vector(t, &entry, 16)?, record(t, &entry)?);
    let provenance = record(t, &[("createdTxId", id), ("originDomainIdHash", id), ("originLogId", id)])?;
    let identity = variant(t, &[("Fresh", unit), ("Successor", u64)])?;
    let direction = variant(t, &[("Burn", unit), ("Mint", unit)])?;
    let target = ["Grant", "Input", "OutputInit", "ResourceDelta", "Revocation", "Withdrawal"].map(|kind| (kind, u64));
    let target = variant(t, &target)?;

    let object = [
        ("datumBytes", datum),
        ("datumHash", id),
        ("hasCapability", flag),
        ("objectId", id),
        ("ownership", owner),
        ("provenance", provenance),
        ("resources", resources),
        ("version", u64),
    ];
    let output = [
        ("allocatedTo", some_u64),
        ("datumBytes", datum),
        ("datumHash", id),
        ("hasCapability", flag),
        ("identity", identity),
        ("objectId", id),
        ("ownership", owner),
        ("resources", resources),
        ("version", u64),
    ];
    let imported: Vec<_> = object.into_iter().filter(|f| f.0 != "provenance").collect();
    let row = [
        ("Account", record(t, &[("balance", u256), ("owner", id), ("resourceId", id)])?),
        ("Object", record(t, &imported)?),
        ("Unused", record(t, &[("actor", id), ("importId", id)])?),
    ];
    let import = [
        ("committee", id),
        ("configured", flag),
        ("importId", id),
        ("row", variant(t, &row)?),
        ("sourceDomainIdHash", id),
        ("sourceLogId", id),
        ("stateRoot", id),
        ("target", target),
        ("throughMs", u64),
    ];
    let act = [
        ("amount", u256),
        ("boundDigest", some_id),
        ("grantor", id),
        ("holder", some_id),
        ("scope", scope),
        ("target", target),
        ("targetObjectId", some_id),
    ];
    let delta = [("authorizingCapObjectId", some_id), ("direction", direction), ("entry", entry)];
    let statement = [("digest", id), ("payload", datum), ("signers", ids), ("typeId", id)];
    let account = [("balance", some_u256), ("object", some_id), ("owner", id), ("paidIn", u256), ("resourceId", id), ("takenOut", u256)];
    let objects = vector(t, &object, 32)?;
    Ok([
        target,
        unit,
        unit,
        id,
        id,
        id,
        id,
        id,
        u64,
        u64,
        objects,
        objects,
        vector(t, &output, 32)?,
        vector(t, &delta, 16)?,
        vector(t, &import, 8)?,
        vector(t, &statement, 16)?,
        vector(t, &act, 16)?,
        vector(t, &account, 64)?,
        ids,
    ])
}

/// What the predicates of one transition see, and what it takes, written.
pub struct Context {
    pub(crate) values: [Val; VALUES],
    pub(crate) roles: Roles,
    size: usize,
}
impl Context {
    /// None if a value is not of its type. What each predicate has for itself is left out until `of`.
    pub fn new(views: &Views, values: [Val; VALUES], roles: Roles) -> Option<Self> {
        let mut size = 1 + head_size(roles.len() as u64);
        for (i, v) in values.iter().enumerate() {
            if ![TARGET, REDEEMER, DATUM, PROGRAM].contains(&i) {
                size += views.types.written(views.of[i], v)?;
            }
        }
        for (_, role) in roles.iter() {
            size += 1 + 34 + head_size(role.len() as u64) + role.len();
        }
        Some(Self { values, roles, size })
    }
    /// What one predicate sees, given the bytes of its redeemer and its datum; none if it is too large.
    pub fn of(&self, views: &Views, target: Val, program: Word, redeemer: (Val, usize), datum: (Val, usize)) -> Option<Self> {
        let roles = self.roles.len() <= MAX_ROLES && self.roles.iter().all(|(_, role)| role.len() <= MAX_ROLE_BYTES);
        let size = self.size + views.types.written(views.of[TARGET], &target)? + 34 + redeemer.1 + datum.1;
        let mut values = self.values.clone();
        values[TARGET] = target;
        values[PROGRAM] = Val::word(program);
        values[REDEEMER] = redeemer.0;
        values[DATUM] = datum.0;
        (roles && size <= MAX_BYTES).then(|| Self { values, roles: self.roles.clone(), size })
    }
    /// Read a context of a program, `size` bytes long.
    pub(crate) fn read(p: &Program, size: usize, r: &mut Reader) -> Read<Self> {
        ensure(size <= MAX_BYTES)?;
        r.tuple(VALUES as u64 + 1)?;
        let mut values = [const { Val::None }; VALUES];
        for (v, t) in values.iter_mut().zip(p.context) {
            *v = p.types.value(t, r)?;
        }
        let n = r.array()?;
        ensure(n <= MAX_ROLES as u64)?;
        let role = |r: &mut Reader| {
            r.tuple(2)?;
            let who = r.bytes()?.try_into().map_err(|_| Malformed)?;
            let role = r.bytes()?;
            ensure(role.len() <= MAX_ROLE_BYTES)?;
            Ok((who, role.into()))
        };
        let roles = (0..n).map(|_| role(r)).collect::<Read<Vec<_>>>()?;
        Ok(Self { values, roles: roles.into(), size })
    }
    pub(crate) fn redeemer(&self) -> &Val {
        &self.values[REDEEMER]
    }
}
