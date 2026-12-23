//! The transition kernel. Chronolog orders facts, authenticates their authors and keeps finality; this
//! decides one ledger transition against the ledger's tables. It knows no module: escrow, votes and every
//! other feature are predicates over the mechanisms here (`docs/specs/03`).
use crate::accounts::{self, Guarded, Touched};
use crate::capabilities::{check_shape, granting_object, revoking_object, Grants, Parts};
use crate::conservation::{self, check_descriptor, strictly_sorted, Definitions};
use crate::findings::FINDING;
use crate::ids::{content_ref, hex, principal_id, sha256, signed_payload, Amount, Id, PublicKey, Signature};
use crate::imports::{ImportSource, LedgerImport};
use crate::state::{pair, put, ref_key, refuse, require, Code, Fault, Host, OrRefuse, Rule, State, Stop, Table, Writes};
use crate::types::{
    AccountRecord, ConsumedMarker, Identity, ImportMarker, IntentBody, ObjectRef, OwnershipGuard, Provenance, ReadOnlyRef, Receipt,
    SignedStatement, StatementCore, Target, TargetKind, TransitionIntent, UnitMarker, VersionedObject,
};
use crate::value::V;
use crate::view::{context, target_view, Checked, Imported};
use crate::{cbor::Canonical, names, size, work};
use alloc::{format, rc::Rc, string::String, vec, vec::Vec};
use crl_core::{Program, Verdict, Views};

pub const MAX_INPUTS: usize = 32;
pub const MAX_REFS: usize = 32;
pub const MAX_OUTPUTS: usize = 32;
pub const MAX_WITHDRAWALS: usize = 32;
pub const MAX_ACCOUNTS: usize = 64;
pub const MAX_DELTAS: usize = 16;
pub const MAX_SIGNERS: usize = 16;
pub const MAX_IMPORTS: usize = 8;
pub const MAX_STATEMENTS: usize = 16;
pub const MAX_USES: usize = 32;
pub const MAX_REVOCATIONS: usize = 32;
pub const MAX_DEFINITIONS: usize = 8;
pub const MAX_PROGRAMS: usize = 4;
pub const MAX_DATUM_BYTES: usize = 4096;
/// What one object may hold: as many entries as a predicate can be shown.
pub const MAX_OBJECT_RESOURCES: usize = 16;

names! {
    /// Whether transitions may add programs, or the ledger runs only those of its genesis.
    Programs { Open = "open", Genesis = "genesis", }
}
/// What the ledger's authority supplies a transition.
pub struct Authority<'a> {
    pub cut_ms: u64,
    /// The keys the transition brings. An id is the hash of its key, so a key proves itself.
    pub keys: &'a [PublicKey],
    pub revoked: &'a [Id],
    pub roles: &'a [(Id, Rc<[u8]>)],
    pub programs: Programs,
    /// The ledgers and committees whose imports count as configured.
    pub sources: &'a [ImportSource],
    pub max_fuel: u64,
}
/// Checks what a transition says this ledger found itself, on the evidence it carries.
pub struct Findings<'a> {
    pub evidence: &'a [Rc<[u8]>],
    pub holds: &'a dyn Fn(&[u8], &[u8], &State) -> Rule<bool>,
}
pub struct Call<'a> {
    /// The one time that counts: whatever begins or runs out is compared with it, inclusively, and with no other. Whoever runs the rules says which it is,
    /// and it never goes back from one entry to the next (Spec 11 §2). It is never a field of the transaction, or an old date would bring back
    /// what has run out.
    pub effective_time_ms: u64,
    pub fact_id: Id,
    pub authority: Authority<'a>,
    /// Chronolog's id of the effect in a slot of this request.
    pub effect_id: &'a dyn Fn(&str) -> Id,
    /// The statements and imports the fact carries, in the order the intent names them.
    pub statements: &'a [SignedStatement],
    pub imports: &'a [LedgerImport],
    /// None stands without it.
    pub findings: Option<Findings<'a>>,
    /// How many bytes the fact brings beside evidence: the intent, the keys, the statements and the imports.
    pub bytes: usize,
    /// Whether this ledger's steps can be shown to others, so that their size is bounded.
    pub checkable: bool,
    /// Another word on what an import shows, for a ledger that can tell by itself.
    pub vouches: Option<&'a dyn Fn(&LedgerImport) -> Rule<bool>>,
}

/// An effect of an accepted transition, kept until it is released.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Intention {
    pub id: Id,
    pub slot: String,
    pub topic: &'static str,
    /// Canonical CBOR: texts, and lists and maps of them.
    pub payload: Vec<u8>,
}
pub struct Accepted {
    pub tx_id: Id,
    /// As the intent's; those paid into accounts are not objects of the ledger.
    pub outputs: Vec<VersionedObject>,
    pub effects: Vec<Intention>,
    pub fuel: u64,
    pub writes: Writes,
}
pub enum Outcome {
    Accepted(Accepted),
    Refused { code: Code, stage: u8, fuel: u64 },
}

/// Read a live object; a consuming read refuses one already consumed.
fn read_object(state: &State, r: &ObjectRef, consuming: bool) -> Rule<VersionedObject> {
    require(!consuming || state.consumed(r)?.is_none(), "object:already_consumed")?;
    state.object(&r.object_id)?.filter(|o| o.version == r.version).or_refuse("object:not_found")
}

/// A datum with every mention of an output by its place replaced by the object it becomes.
fn resolve(value: &V, refs: &[Option<ObjectRef>], depth: usize) -> Rule<V> {
    let of = |xs: &[V]| xs.iter().map(|x| resolve(x, refs, depth + 1)).collect::<Rule<Vec<V>>>();
    match value {
        V::Array(xs) => Ok(V::array(of(xs)?)),
        V::Map(_) if matches!(value.field("kind"), Ok(V::Text(kind)) if &**kind == "outputOrdinal") => {
            let index = value.field("index").and_then(|i| i.num()).ok().filter(|_| value.fields().is_ok_and(|f| f.len() == 2));
            let r = index.and_then(|i| refs.get(usize::try_from(i).ok()?)?.as_ref()).or_refuse("intent:malformed_inputs")?;
            // It takes two levels more, which must still be CBOR
            require(depth + 2 <= crate::cbor::MAX_DEPTH, "intent:malformed_inputs")?;
            let object = V::map(vec![(V::text("version"), V::Uint(r.version)), (V::text("objectId"), V::bytes(&r.object_id))]);
            Ok(V::map(vec![(V::text("kind"), V::text("existing")), (V::text("objectRef"), object)]))
        }
        V::Map(fields) => {
            let all = fields.iter().map(|(k, v)| Ok((k.clone(), resolve(v, refs, depth + 1)?)));
            Ok(V::Map(all.collect::<Rule<Vec<_>>>()?.into()))
        }
        _ => Ok(value.clone()),
    }
}
/// What output `j` makes, by its place: the next version of an input, or something new.
pub fn ref_of_output(b: &IntentBody, tx: &Id, j: usize) -> Rule<ObjectRef> {
    match b.outputs[j].identity {
        Identity::Successor { input } => {
            let r = b.inputs.get(input as usize).or_refuse("intent:malformed_inputs")?;
            Ok(ObjectRef { object_id: r.object_id, version: r.version.checked_add(1).or_refuse("object:version_overflow")? })
        }
        _ => Ok(ObjectRef { object_id: IntentBody::fresh_id(tx, j), version: 0 }),
    }
}
/// The outputs as objects. A payment into accounts is shown to predicates like a fresh object, but no object
/// is kept of it.
pub fn materialize(b: &IntentBody, tx: &Id) -> Rule<Vec<VersionedObject>> {
    let mut used = [false; MAX_INPUTS];
    let mut refs = Vec::with_capacity(b.outputs.len());
    for (j, o) in b.outputs.iter().enumerate() {
        if let Identity::Successor { input } = o.identity {
            let used = used.get_mut(input as usize).filter(|_| (input as usize) < b.inputs.len()).or_refuse("intent:malformed_inputs")?;
            require(!core::mem::replace(used, true), "intent:malformed_inputs")?;
        }
        refs.push(ref_of_output(b, tx, j)?);
    }
    let named: Vec<_> = refs.iter().zip(&b.outputs).map(|(r, o)| (!o.is_payment()).then(|| r.clone())).collect();
    let datum = |d: &Canonical| -> Rule<Canonical> {
        const ORDINAL: &[u8] = b"outputOrdinal";
        if !d.windows(ORDINAL.len()).any(|w| w == ORDINAL) {
            return Ok(d.clone());
        }
        let value = V::decode(d).or_refuse("intent:malformed_inputs")?;
        Canonical::new(resolve(&value, &named, 0)?.encode().into()).or_refuse("intent:malformed_inputs")
    };
    let objects = b.outputs.iter().zip(&refs).map(|(o, r)| {
        Ok(VersionedObject {
            datum: datum(&o.datum)?,
            version: r.version,
            domain_id: b.domain_id.clone(),
            object_id: r.object_id,
            ownership: o.ownership.clone(),
            resources: o.resources.clone(),
            capability: o.capability.clone(),
            provenance: Provenance { created_tx: *tx, origin_log_id: b.log_id, origin_domain_id: b.domain_id.clone() },
        })
    });
    objects.collect()
}

/// What an intent is called, and what it makes.
pub struct Shape {
    pub tx_id: Id,
    outputs: Vec<VersionedObject>,
}
/// Stage 1: the intent is well formed, for this ledger, and in its window and bounds.
pub fn syntax(state: &State, intent: &TransitionIntent, call: &Call, count: u64) -> Rule<Shape> {
    let (b, bounds) = (&intent.body, &intent.body.bounds);
    require(b.log_id == *state.log_id && &*b.domain_id == state.domain_id, "intent:wrong_domain")?;
    let current = bounds.valid_from_ms.is_none_or(|n| call.effective_time_ms >= n) && bounds.valid_until_ms.is_none_or(|n| call.effective_time_ms <= n);
    require(current, "bounds:invalid_window")?;
    let max_datum = MAX_DATUM_BYTES.min(bounds.max_datum_bytes as usize);
    let refs = |f: fn(&ReadOnlyRef) -> bool| b.refs.iter().filter(|r| f(r)).count();
    let steps = work::steps(b);
    let fits = b.inputs.len() <= MAX_INPUTS
        && b.withdrawals.len() <= MAX_WITHDRAWALS
        && b.refs.len() <= MAX_REFS
        && b.deltas.len() <= MAX_DELTAS
        && b.outputs.len() <= MAX_OUTPUTS.min(bounds.max_outputs as usize)
        && b.signers.len() <= MAX_SIGNERS
        && refs(|r| matches!(r, ReadOnlyRef::Import { .. })) <= MAX_IMPORTS
        && refs(|r| matches!(r, ReadOnlyRef::Statement { .. })) <= MAX_STATEMENTS
        && b.uses.len() <= MAX_USES
        && b.revocations.len() <= MAX_REVOCATIONS
        && b.definitions.len() <= MAX_DEFINITIONS
        && b.programs.len() <= MAX_PROGRAMS
        && b.outputs.iter().all(|o| o.datum.len() <= max_datum && o.resources.len() <= MAX_OBJECT_RESOURCES)
        && steps <= bounds.max_fuel as u128
        && bounds.max_fuel <= call.authority.max_fuel
        && count as u128 + steps <= call.authority.max_fuel as u128;
    require(fits, "bounds:exceeded")?;
    let repeated = |i: usize, r: &ReadOnlyRef| {
        b.refs[..i].iter().any(|x| match (x, r) {
            (ReadOnlyRef::Statement { digest: a }, ReadOnlyRef::Statement { digest: b }) => a == b,
            (ReadOnlyRef::Import { import_id: a, .. }, ReadOnlyRef::Import { import_id: b, .. }) => a == b,
            _ => false,
        })
    };
    // A transition with neither signer nor input would be anyone's, and repeatable
    let formed = b.signers.len() + b.inputs.len() > 0
        && strictly_sorted(&b.signers)
        && strictly_sorted(&b.revocations)
        && b.signers.len() == intent.signatures.len()
        && b.inputs.windows(2).all(|w| w[0].object_id < w[1].object_id)
        && !b.refs.iter().enumerate().any(|(i, r)| repeated(i, r));
    require(formed, "intent:malformed_inputs")?;
    accounts::check_shapes(b)?;
    for o in &b.outputs {
        if let OwnershipGuard::Shared { domain_id, .. } = &o.ownership {
            require(*domain_id == b.domain_id, "intent:wrong_domain")?;
        }
        if let Some(c) = &o.capability {
            check_shape(c)?;
            require(o.resources.is_empty(), "capability:carries_value")?;
        }
    }
    let tx_id = b.tx_id();
    let outputs = materialize(b, &tx_id)?;
    require(outputs.iter().all(|o| o.datum.len() <= max_datum), "bounds:exceeded")?;
    Ok(Shape { tx_id, outputs })
}
/// Still stage 1: it is not a repeat. A plan happens once, whoever signs it and whatever statements it relies on. What consumes nothing could
/// otherwise be replayed: a payment under an allowance, a mint, or one that approvals let anyone carry out.
fn is_new(state: &State, b: &IntentBody) -> Rule<(Id, Option<Id>)> {
    let (plan_id, request) = (b.plan_id(), b.request_key());
    require(state.receipt(&plan_id)?.is_none(), "intent:duplicate_already_committed")?;
    if let Some(key) = &request {
        require(!state.has(Table::Requests, key)?, "intent:command_id_conflict")?;
    }
    Ok((plan_id, request))
}

fn is_finding(core: &StatementCore) -> bool {
    core.type_id == FINDING
}
/// Stage 2: every signature the transition relies on, its own and those of the statements it names.
fn authenticate<'a>(intent: &TransitionIntent, tx: &Id, call: &Call<'a>, host: &impl Host) -> Rule<Vec<(Id, &'a StatementCore)>> {
    let (b, a) = (&intent.body, &call.authority);
    require(a.cut_ms == b.cut_ms, "auth:authority_cut_mismatch")?;
    let keys: Vec<(Id, &PublicKey)> = a.keys.iter().map(|k| (principal_id(k), k)).collect();
    let check = |who: &Id, message: &Id, signature: &Signature| {
        let (_, key) = keys.iter().find(|(id, _)| id == who).or_refuse("auth:unknown_principal")?;
        require(!a.revoked.contains(who), "auth:revoked")?;
        require(host.verify(key, message, signature)?, "auth:invalid_signature")
    };
    let payload = signed_payload(&b.log_id, &b.domain_id, tx);
    for (who, signature) in b.signers.iter().zip(&intent.signatures) {
        check(who, &payload, signature)?;
    }
    let named = b.refs.iter().filter_map(|r| match r {
        ReadOnlyRef::Statement { digest } => Some(digest),
        _ => None,
    });
    require(call.statements.len() == named.clone().count(), "statement:mismatch")?;
    let mut statements = Vec::with_capacity(call.statements.len());
    for (digest, SignedStatement { core, signatures }) in named.zip(call.statements) {
        require(core.digest() == *digest, "statement:mismatch")?;
        require(core.log_id == b.log_id && core.domain_id == b.domain_id, "statement:wrong_domain")?;
        require(core.cut_ms <= b.cut_ms, "statement:future_authority")?;
        // Someone signs every statement but a finding, which nobody does: whatever a contract reads as one, the last stage has checked
        let signed = if is_finding(core) { core.signers.is_empty() && call.findings.is_some() } else { !core.signers.is_empty() };
        let formed = signed
            && core.signers.len() <= MAX_SIGNERS
            && strictly_sorted(&core.signers)
            && core.signers.len() == signatures.len()
            && core.payload.len() <= MAX_DATUM_BYTES;
        require(formed, "statement:malformed")?;
        for (who, signature) in core.signers.iter().zip(signatures) {
            check(who, digest, signature)?;
        }
        statements.push((*digest, core));
    }
    Ok(statements)
}

/// The objects a transition reads, and the imports it acts on.
fn read_references<'a>(state: &State, b: &'a IntentBody, call: &Call<'a>, host: &impl Host) -> Rule<(Vec<VersionedObject>, Vec<Imported<'a>>)> {
    let (mut refs, mut imports) = (Vec::<VersionedObject>::new(), Vec::new());
    for r in &b.refs {
        match r {
            ReadOnlyRef::Object { object } => {
                let twice = b.inputs.contains(object) || refs.iter().any(|o| o.object_id == object.object_id && o.version == object.version);
                require(!twice, "intent:malformed_inputs")?;
                refs.push(read_object(state, object, false)?);
            }
            ReadOnlyRef::Import { import_id, target } => {
                let from = call.imports.get(imports.len()).filter(|x| x.id() == *import_id).or_refuse("import:mismatch")?;
                from.check(host)?;
                if let Some(vouches) = call.vouches {
                    require(vouches(from)?, "import:not_so")?;
                }
                imports.push(Imported { id: *import_id, target, from, configured: from.is_configured(call.authority.sources) });
            }
            ReadOnlyRef::Statement { .. } => {}
        }
    }
    require(imports.len() == call.imports.len(), "import:mismatch")?;
    Ok((refs, imports))
}

/// Who acts on an import: the object, the owner of its accounts, or the resource, whose predicate runs for
/// the import's target. It is used up for them alone, so nobody can use up what is meant for someone else, and
/// it works once for each. An output cannot act on one: every new object would be someone new.
fn import_actor(target: &Target, b: &IntentBody, inputs: &[VersionedObject], accounts: &[Touched], definitions: &Definitions) -> Rule<Id> {
    let i = target.index as usize;
    match target.kind {
        TargetKind::Input => {
            if let Some(o) = inputs.get(i).filter(|o| o.ownership.program().is_some()) {
                return Ok(o.object_id);
            }
        }
        TargetKind::Withdrawal if i < b.withdrawals.len() && accounts[i].object.is_some() => return Ok(accounts[i].owner),
        TargetKind::ResourceDelta => {
            if let Some(d) = b.deltas.get(i) {
                if definitions.policy(&d.entry.resource_id)?.is_some() {
                    return Ok(d.entry.resource_id);
                }
            }
        }
        _ => {}
    }
    refuse("import:bad_target")
}

/// A predicate the transition must satisfy, and the object it answers for.
struct Required<'a> {
    kind: TargetKind,
    index: usize,
    program: Id,
    object: Option<&'a VersionedObject>,
}
/// The programs a ledger may run: those the transition adds, then those it has.
struct Known<'a> {
    published: Vec<(Id, Rc<[u8]>)>,
    state: State<'a>,
}
impl Known<'_> {
    fn get(&self, id: &Id) -> Rule<Option<Rc<[u8]>>> {
        match self.published.iter().find(|(x, _)| x == id) {
            Some((_, p)) => Ok(Some(p.clone())),
            None => self.state.program(id),
        }
    }
    fn has(&self, id: &Id) -> Rule<bool> {
        Ok(self.published.iter().any(|(x, _)| x == id) || self.state.has(Table::Programs, id)?)
    }
}

/// The slot of the effect a guarded consumption writes.
pub fn consumption_slot(r: &ObjectRef) -> String {
    format!("{}:{}", hex(&r.object_id), r.version)
}
/// The topic of the effect every consumption of a guarded object writes.
pub const CONSUMED_TOPIC: &str = "ledger.consumed";
/// What a guarded consumption did, from the accepted transition itself, so it is true whoever reads it. A
/// module's kit decodes `datum` and `redeemer` into its own terms.
fn consumption(b: &IntentBody, tx: &Id, r: &Required, redeemer: &[u8], outputs: &[VersionedObject], call: &Call) -> Option<Intention> {
    let input = r.object.filter(|_| r.kind == TargetKind::Input)?;
    let record = |all: Vec<(&str, V)>| V::map(all.into_iter().map(|(k, v)| (V::text(k), v)).collect());
    let hexed = |b: &[u8]| V::text(&hex(b));
    let settled = b.outputs.iter().zip(outputs).filter(|(p, _)| p.allocated_to == Some(crate::cbor::place(r.index))).map(|(p, o)| {
        // A payment into an account left no object
        let name = if p.is_payment() { (V::text(""), V::text("")) } else { (hexed(&o.object_id), V::text(&format!("{}", o.version))) };
        let resources = o.resources.iter().map(|r| {
            let units = V::array(r.units().iter().map(|u| hexed(u)).collect());
            record(vec![("resourceId", hexed(&r.resource_id)), ("quantity", V::text(&format!("{}", r.quantity()))), ("units", units)])
        });
        let owner = o.ownership.principal().map_or(V::text(""), |p| hexed(p));
        record(vec![("objectId", name.0), ("version", name.1), ("owner", owner), ("resources", V::array(resources.collect()))])
    });
    let payload = record(vec![
        ("txId", hexed(tx)),
        ("objectId", hexed(&input.object_id)),
        ("version", V::text(&format!("{}", input.version))),
        ("predicate", hexed(&r.program)),
        ("datum", hexed(&input.datum)),
        ("redeemer", hexed(redeemer)),
        ("outputs", V::array(settled.collect())),
    ]);
    let slot = consumption_slot(&input.reference());
    Some(Intention { id: (call.effect_id)(&slot), slot, topic: CONSUMED_TOPIC, payload: payload.encode() })
}

/// The last check: what the transition says this ledger found itself. It comes after the predicates, so that
/// nobody has every replica run a step that no contract asked about.
fn check_findings(state: &State, statements: &[(Id, &StatementCore)], call: &Call) -> Rule<()> {
    let said: Vec<&StatementCore> = statements.iter().map(|(_, core)| *core).filter(|core| is_finding(core)).collect();
    let evidence = call.findings.as_ref().map_or(&[][..], |f| f.evidence);
    require(said.len() == evidence.len(), "finding:mismatch")?;
    for (core, evidence) in said.iter().zip(evidence) {
        let holds = match &call.findings {
            Some(f) => (f.holds)(&core.payload, evidence, state)?,
            None => false,
        };
        require(holds, "finding:not_found")?;
    }
    Ok(())
}

/// Decide one transition. A fault is no refusal: nothing was decided.
pub fn transition(state: &State, intent: &TransitionIntent, call: &Call, host: &impl Host) -> Result<Outcome, Fault> {
    let evidence = call.findings.as_ref().map_or(&[][..], |f| f.evidence);
    let (mut stage, mut fuel) = (1, work::count(&intent.body, call.bytes, evidence));
    match run(state, intent, call, host, &mut stage, &mut fuel) {
        Ok(accepted) => Ok(Outcome::Accepted(accepted)),
        Err(Stop::Refused(code)) => Ok(Outcome::Refused { code, stage, fuel }),
        Err(Stop::Fault(fault)) => Err(fault),
    }
}
fn run(state: &State, intent: &TransitionIntent, call: &Call, host: &impl Host, stage: &mut u8, fuel: &mut u64) -> Rule<Accepted> {
    let b = &intent.body;
    require(!call.checkable || call.bytes <= size::BOUND, "bounds:not_checkable")?;
    let Shape { tx_id, outputs } = syntax(state, intent, call, *fuel)?;
    // From here on only rows that were counted are read. So the outcome rests on nothing but the values of these rows
    let counted = size::count(state, b, &tx_id, call.checkable.then_some(call.bytes))?;
    let state = &State { tables: &counted, ..*state };
    let (plan_id, request) = is_new(state, b)?;

    *stage = 2;
    let statements = authenticate(intent, &tx_id, call, host)?;

    *stage = 3;
    let inputs = b.inputs.iter().map(|r| read_object(state, r, true)).collect::<Rule<Vec<_>>>()?;
    let (refs, imports) = read_references(state, b, call, host)?;
    let guarded = Guarded::new(inputs.iter().chain(&refs));
    let accounts = accounts::touched(state, b, &guarded)?;
    require(accounts.len() <= MAX_ACCOUNTS, "bounds:exceeded")?;
    let definitions = Definitions::new(&b.definitions, *state);
    let mut used_imports = Vec::with_capacity(imports.len());
    for x in &imports {
        let key = pair(&import_actor(x.target, b, &inputs, &accounts, &definitions)?, &x.id);
        require(!state.has(Table::Imports, &key)?, "import:already_used")?;
        used_imports.push(key);
    }
    require(!inputs.iter().any(|o| o.ownership == OwnershipGuard::Immutable {}), "object:immutable_consumed")?;
    // What is paid into an account is no object
    for (o, _) in outputs.iter().zip(&b.outputs).filter(|(_, p)| !p.is_payment()) {
        require(o.ownership != OwnershipGuard::Immutable {} || o.version == 0, "object:invalid_version")?;
        let taken = |table| Ok(o.version == 0 && state.has(table, &o.object_id)?);
        require(!taken(Table::Objects)? && !(o.capability.is_some() && taken(Table::Grants)?), "object:already_exists")?;
    }
    let views = Views::default();
    let mut programs = Known { published: Vec::new(), state: *state };
    for p in &b.programs {
        require(call.authority.programs == Programs::Open, "predicate:programs_closed")?;
        require(crl_core::is_program(&views, p), "predicate:invalid_program")?;
        programs.published.push((content_ref(p), p.shared()));
    }
    for (i, d) in b.definitions.iter().enumerate() {
        require(d.origin_log_id == b.log_id && d.origin_domain_id == b.domain_id, "resource:invalid_descriptor")?;
        check_descriptor(d)?;
        require(b.signers.contains(&d.issuer), "resource:issuer_unsigned")?;
        let twice = b.definitions[..i].iter().any(|x| x.resource_id == d.resource_id);
        require(!state.has(Table::Definitions, &d.resource_id)? && !twice, "resource:already_defined")?;
        if let Some(p) = &d.policy {
            require(programs.has(&p.0)?, "predicate:unknown_program")?;
        }
    }
    for o in &b.outputs {
        // An output guarded by a program the ledger lacks could never be spent
        if let Some(p) = o.ownership.program() {
            require(programs.has(p)?, "predicate:unknown_program")?;
        }
        let to_guarded = |i: u32| inputs.get(i as usize).is_some_and(|o| o.ownership.program().is_some());
        require(o.allocated_to.is_none_or(to_guarded), "intent:bad_allocation")?;
    }
    let mut grants = Grants::new(*state, call.effective_time_ms);
    let parts = Parts {
        body: b,
        inputs: &inputs,
        refs: &refs,
        outputs: &outputs,
        accounts: &accounts,
        guarded: &guarded,
        definitions: &definitions,
        effective_time_ms: call.effective_time_ms,
    };
    let acts = parts.authorize(&mut grants)?;

    *stage = 4;
    let conserved = conservation::check(state, b, &inputs, &definitions)?;
    let balances = accounts::settle(&accounts)?;
    parts.check_outputs(&mut grants)?;

    *stage = 5;
    let required = required(&parts, state)?;
    require(b.redeemers.len() >= required.len(), "predicate:missing_redeemer")?;
    let same = b.redeemers.iter().zip(&required).all(|(r, q)| r.target.kind == q.kind && r.target.index as usize == q.index);
    require(b.redeemers.len() == required.len() && same, "predicate:unexpected_redeemer")?;
    let mut effects = Vec::new();
    if !required.is_empty() {
        let all = Checked {
            body: b,
            tx_id,
            plan_id,
            effective_time_ms: call.effective_time_ms,
            inputs: &inputs,
            outputs: &outputs,
            refs: &refs,
            statements: &statements,
            imports: &imports,
            acts: &acts,
            accounts: &accounts,
            roles: call.authority.roles,
        };
        // What a predicate cannot be shown: another ledger's committee may sign an object larger than one may be here
        let shared = context(&views, &all);
        let nothing = [0xa1, 0x65, b'_', b'u', b'n', b'i', b't', 0xf5];
        for (q, r) in required.iter().zip(&b.redeemers) {
            let bytes = programs.get(&q.program)?.or_refuse("predicate:unknown_program")?;
            let program = Program::read(&views, &bytes).ok().filter(|_| content_ref(&bytes) == q.program);
            let program = program.ok_or(Stop::Fault(Fault::State("programs")))?;
            // A resource's policy answers for no object
            let datum = program.datum(q.object.map_or(&nothing, |o| &o.datum)).or_refuse("predicate:bad_datum")?;
            let redeemer = program.redeemer(&r.redeemer).or_refuse("predicate:bad_redeemer")?;
            let context = shared.as_ref().and_then(|s| s.of(&views, target_view(&r.target), q.program, redeemer, datum)).or_refuse("bounds:exceeded")?;
            let (verdict, steps) = crl_core::run(&program, &context, r.fuel_limit).ok_or(Stop::Fault(Fault::State("programs")))?;
            *fuel += steps;
            match verdict {
                Verdict::OutOfFuel => return refuse("predicate:fuel_exhausted"),
                Verdict::Reject(code) => return Err(Stop::Refused(format!("predicate:rejected({code})").into())),
                Verdict::Accept => effects.extend(consumption(b, &tx_id, q, &r.redeemer, &outputs, call)),
            }
        }
    }
    check_findings(state, &statements, call)?;

    *stage = 6;
    let mut writes = Writes::new();
    for o in &inputs {
        writes.insert((Table::Objects, o.object_id.to_vec()), None);
        let object = sha256(&crate::cbor::encode(o));
        put(&mut writes, Table::Consumed, &ref_key(&o.reference()), &ConsumedMarker { tx_id, object, fact_id: call.fact_id, at_ms: call.effective_time_ms });
    }
    for (o, _) in outputs.iter().zip(&b.outputs).filter(|(_, p)| !p.is_payment()) {
        put(&mut writes, Table::Objects, &o.object_id, o);
    }
    for (a, balance) in accounts.iter().zip(balances) {
        let key = pair(&a.owner, &a.resource_id);
        if balance > Amount::ZERO {
            put(&mut writes, Table::Accounts, &key, &AccountRecord { balance });
        } else {
            writes.insert((Table::Accounts, key), None);
        }
    }
    for (id, p) in &programs.published {
        writes.insert((Table::Programs, id.to_vec()), Some(p.to_vec()));
    }
    for d in &b.definitions {
        put(&mut writes, Table::Definitions, &d.resource_id, d);
    }
    for s in &conserved.supply {
        put(&mut writes, Table::Supply, &s.resource_id, s);
    }
    for key in &conserved.minted {
        put(&mut writes, Table::Units, key, &UnitMarker { mint_tx: tx_id });
    }
    for (id, g) in &grants.changed {
        put(&mut writes, Table::Grants, id, g);
    }
    for e in &effects {
        writes.insert((Table::Intentions, e.id.to_vec()), Some(intention_row(e)));
    }
    for (x, key) in imports.iter().zip(&used_imports) {
        let a = &x.from.attestation;
        let marker = ImportMarker { at_ms: call.effective_time_ms, tx_id, source_log_id: a.log_id, source_domain_id: a.domain_id.clone() };
        put(&mut writes, Table::Imports, key, &marker);
    }
    let receipt = Receipt { tx_id, outcome: sha256(&V::array(vec![V::text("accepted"), V::bytes(&tx_id)]).encode()) };
    put(&mut writes, Table::Receipts, &plan_id, &receipt);
    if let Some(key) = &request {
        put(&mut writes, Table::Requests, key, &receipt);
    }
    counted.covers(writes.keys())?;
    Ok(Accepted { tx_id, outputs, effects, fuel: *fuel, writes })
}

/// The predicates a transition must satisfy, from state and outputs alone: inputs, outputs, deltas, then what
/// is done in objects' names: withdrawals, grants and revocations.
fn required<'a>(parts: &Parts<'a>, state: &State) -> Rule<Vec<Required<'a>>> {
    let b = parts.body;
    let of = |kind, index, object: Option<&'a VersionedObject>| {
        object.and_then(|o| Some(Required { kind, index, program: *o.ownership.program()?, object }))
    };
    let mut all = Vec::new();
    all.extend(parts.inputs.iter().enumerate().filter_map(|(i, o)| of(TargetKind::Input, i, Some(o))));
    let checked = |o: &VersionedObject| !matches!(o.ownership, OwnershipGuard::Predicate { check_on_init: false, .. });
    all.extend(parts.outputs.iter().enumerate().filter(|(_, o)| checked(o)).filter_map(|(i, o)| of(TargetKind::Output, i, Some(o))));
    for (index, d) in b.deltas.iter().enumerate() {
        let policy = parts.definitions.policy(&d.entry.resource_id)?;
        all.extend(policy.map(|program| Required { kind: TargetKind::ResourceDelta, index, program, object: None }));
    }
    let withdrawn = parts.accounts.iter().take(b.withdrawals.len());
    all.extend(withdrawn.enumerate().filter_map(|(i, a)| of(TargetKind::Withdrawal, i, a.object)));
    all.extend(b.outputs.iter().enumerate().filter_map(|(i, o)| of(TargetKind::Grant, i, granting_object(o, parts.guarded))));
    for (i, id) in b.revocations.iter().enumerate() {
        all.extend(of(TargetKind::Revocation, i, revoking_object(state, id, &b.signers, parts.guarded)?));
    }
    Ok(all)
}

/// An effect as the ledger's tables keep it.
fn intention_row(e: &Intention) -> Vec<u8> {
    let mut row = Vec::with_capacity(e.payload.len() + 80);
    crate::cbor::head(&mut row, 5, 3);
    crate::cbor::write_text(&mut row, "id");
    crate::cbor::write_bytes(&mut row, &e.id);
    crate::cbor::write_text(&mut row, "topic");
    crate::cbor::write_text(&mut row, e.topic);
    crate::cbor::write_text(&mut row, "payload");
    row.extend_from_slice(&e.payload);
    row
}
