//! Spec 03's types: objects, resources, capabilities, signed statements and the intent a transition's
//! signers sign. The kernel knows no module; a module is a predicate over these types.
use crate::cbor::{encode, head, write_text, Canonical, Cbor, Malformed, Read, Reader};
use crate::ids::{fresh_object_id, object_principal, prefixed, Amount, DomainId, Id, Signature};
use crate::rows::{Source, Take, Want};
use crate::state::{Table, Topic};
use crate::{choice, names, record};
use alloc::{rc::Rc, vec::Vec};

/// A program, by its content address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProgramRef(pub Id);
impl Cbor for ProgramRef {
    fn read(r: &mut Reader) -> Read<Self> {
        r.tuple(2)?;
        r.key("cas")?;
        Ok(Self(Cbor::read(r)?))
    }
    fn write(&self, out: &mut Vec<u8>) {
        head(out, 4, 2);
        write_text(out, "cas");
        self.0.write(out);
    }
}

record! { ObjectRef { version: u64 = "version", object_id: Id = "objectId", } }
record! {
    /// An object and where it lies: with the person or the contract that has it, by the principal that is paid, or alone if nobody can change it.
    HeldRef { holder: Option<Id> = "holder", version: u64 = "version", object_id: Id = "objectId", }
}
impl HeldRef {
    pub fn topic(&self) -> Topic {
        self.holder.map_or(Topic::Object(self.object_id), Topic::Account)
    }
    pub fn object(&self) -> ObjectRef {
        ObjectRef { version: self.version, object_id: self.object_id }
    }
}

/// How much of a resource, or which units of a non-fungible one, sorted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Held {
    Amount(Amount),
    Units(Vec<Id>),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResourceEntry {
    pub resource_id: Id,
    pub held: Held,
}
impl ResourceEntry {
    /// What an entry counts against a supply or a capability's limit.
    pub fn quantity(&self) -> Amount {
        match &self.held {
            Held::Amount(n) => *n,
            Held::Units(units) => Amount::of(units.len() as u64),
        }
    }
    pub fn units(&self) -> &[Id] {
        match &self.held {
            Held::Amount(_) => &[],
            Held::Units(units) => units,
        }
    }
    pub fn is_units(&self) -> bool {
        matches!(self.held, Held::Units(_))
    }
}
impl Cbor for ResourceEntry {
    fn read(r: &mut Reader) -> Read<Self> {
        r.fields(2)?;
        let held = match r.text()? {
            "amount" => Held::Amount(Cbor::read(r)?),
            "units" => Held::Units(Cbor::read(r)?),
            _ => return Err(Malformed),
        };
        r.key("resourceId")?;
        Ok(Self { resource_id: Cbor::read(r)?, held })
    }
    fn write(&self, out: &mut Vec<u8>) {
        head(out, 5, 2);
        match &self.held {
            Held::Amount(n) => {
                write_text(out, "amount");
                n.write(out);
            }
            Held::Units(units) => {
                write_text(out, "units");
                units.write(out);
            }
        }
        write_text(out, "resourceId");
        self.resource_id.write(out);
    }
}

names! { ResourceKind { Fungible = "fungible", NonFungible = "non-fungible", } }
names! { SupplyPolicy {
    /// Only the defining transition mints.
    Fixed = "fixed",
    Capability = "capability-controlled",
    /// `max_supply` bounds what circulates.
    Capped = "capped",
    /// The policy predicate alone decides every mint and burn. None needs a capability, but one that is named must allow it.
    Predicate = "predicate-controlled",
} }
record! { Definition {
    kind: ResourceKind = "kind",
    salt: Id = "salt",
    max_supply: Option<Amount> = "maxSupply",
    origin_log_id: Id = "originLogId",
    supply_policy: SupplyPolicy = "supplyPolicy",
    metadata_digest: Id = "metadataDigest",
    origin_domain_id: DomainId = "originDomainId",
    display_decimals: u32 = "displayDecimals",
    issuer: Id = "issuerPrincipalId",
    policy: Option<ProgramRef> = "policyPredicateRef",
} }
impl Definition {
    /// An asset is called by all that is said of it, so nobody can put another in its place.
    pub fn id(&self) -> Id {
        prefixed("chronolog-ledger/asset/v1", &encode(self))
    }
}
record! { SupplyRecord {
    circulating: Amount = "circulating",
    total_burned: Amount = "totalBurned",
    total_minted: Amount = "totalMinted",
} }

choice! { OwnershipGuard {
    Immutable = "immutable" {},
    Principal = "ownedByPrincipal" { principal: Id = "principalId" },
    Predicate = "ownedByPredicate" { check_on_init: bool = "checkOnInit", params: Id = "paramsDigest", program: ProgramRef = "predicateRef" },
    Shared = "sharedByPredicate" { domain_id: DomainId = "domainId", params: Id = "paramsDigest", program: ProgramRef = "predicateRef" },
} }
impl OwnershipGuard {
    /// The program that decides about the object: when it is consumed, and what leaves its accounts.
    pub fn program(&self) -> Option<&Id> {
        match self {
            Self::Predicate { program, .. } | Self::Shared { program, .. } => Some(&program.0),
            _ => None,
        }
    }
    pub fn principal(&self) -> Option<&Id> {
        match self {
            Self::Principal { principal } => Some(principal),
            _ => None,
        }
    }
    /// With whom an object lies that is owned like this (`HeldRef::holder`).
    pub fn holder(&self, object: &Id) -> Option<Id> {
        match self {
            Self::Immutable {} => None,
            Self::Principal { principal } => Some(*principal),
            Self::Predicate { .. } | Self::Shared { .. } => Some(object_principal(object)),
        }
    }
}

choice! { CapabilitySpec {
    Mint = "MintCap" { resources: Vec<Id> = "resourceIds" },
    Burn = "BurnCap" { resources: Vec<Id> = "resourceIds" },
    /// Spend what `grantor` owns, to `recipients` only unless null.
    Spend = "SpendCap" { grantor: Id = "grantor", resources: Vec<Id> = "resourceIds", recipients: Option<Vec<Id>> = "allowedRecipients" },
    /// Act for `grantor` in `scope`; predicates decide what that is worth.
    Act = "ActCap" { scope: Rc<str> = "scope", grantor: Id = "grantor", bound: Option<Id> = "boundDigest", object: Option<Id> = "targetObjectId" },
} }
impl CapabilitySpec {
    pub fn grantor(&self) -> Option<&Id> {
        match self {
            Self::Spend { grantor, .. } | Self::Act { grantor, .. } => Some(grantor),
            _ => None,
        }
    }
    pub fn resources(&self) -> &[Id] {
        match self {
            Self::Mint { resources } | Self::Burn { resources } | Self::Spend { resources, .. } => resources,
            Self::Act { .. } => &[],
        }
    }
}
record! { Period { amount: Amount = "amount", length_ms: u64 = "lengthMs", } }
record! {
    /// What may be used of a capability, its descendants included: in all, in one transition, in one period.
    Limits { per_tx: Option<Amount> = "perTx", total: Option<Amount> = "total", period: Option<Period> = "period", }
}
record! { TemporalBound {
    expires_at_ms: Option<u64> = "expiresAtMs",
    valid_from_ms: Option<u64> = "validFromMs",
    expires_at_cut_ms: Option<u64> = "expiresAtAuthorityCutMs",
} }
pub const MAX_DELEGATION_DEPTH: u32 = 8;
/// How many more levels may be delegated below a capability.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Levels(pub u32);
impl Cbor for Levels {
    fn read(r: &mut Reader) -> Read<Self> {
        match u32::read(r)? {
            n if n <= MAX_DELEGATION_DEPTH => Ok(Self(n)),
            _ => Err(Malformed),
        }
    }
    fn write(&self, out: &mut Vec<u8>) {
        self.0.write(out);
    }
}
record! {
    /// Authority an object carries, identified by the object's id, which a successor keeps. `lineage` names
    /// its ancestors from the root down: revoking any of them revokes it, and its use counts against the
    /// limits of them all.
    Capability {
        spec: CapabilitySpec = "spec",
        /// Who gave the first of the line: its grantor, or the issuer of its resources. What is left of each lies with them.
        giver: Id = "giver",
        limits: Limits = "limits",
        lineage: Vec<Id> = "lineage",
        temporal: TemporalBound = "temporalBound",
        depth: Levels = "delegationDepth",
        min_cut_ms: u64 = "minAuthorityCutMs",
    }
}
record! { Provenance { created_tx: Id = "createdTxId", origin_log_id: Id = "originLogId", origin_domain_id: DomainId = "originDomainId", } }
record! { VersionedObject {
    datum: Canonical = "datum",
    version: u64 = "version",
    domain_id: DomainId = "domainId",
    object_id: Id = "objectId",
    ownership: OwnershipGuard = "ownership",
    resources: Vec<ResourceEntry> = "resources",
    capability: Option<Capability> = "capability",
    provenance: Provenance = "provenance",
} }
impl VersionedObject {
    pub fn reference(&self) -> ObjectRef {
        ObjectRef { version: self.version, object_id: self.object_id }
    }
    pub fn held(&self) -> HeldRef {
        HeldRef { holder: self.ownership.holder(&self.object_id), version: self.version, object_id: self.object_id }
    }
}

choice! {
    /// A new object, the next version of a consumed one, or value paid into its owner's accounts: no object then.
    Identity { Fresh = "fresh" {}, Successor = "successor" { input: u32 = "inputIndex" }, Account = "account" {}, }
}
record! { ProposedObject {
    datum: Canonical = "datum",
    identity: Identity = "identity",
    ownership: OwnershipGuard = "ownership",
    resources: Vec<ResourceEntry> = "resources",
    capability: Option<Capability> = "capability",
    /// The guarded input this output settles. A predicate judges the outputs allocated to its own input, so
    /// two inputs can never count one output.
    allocated_to: Option<u32> = "allocatedTo",
} }
impl ProposedObject {
    pub fn is_payment(&self) -> bool {
        matches!(self.identity, Identity::Account {})
    }
}

names! {
    /// What a predicate is run to judge. The last three are what is done in the name of a guarded object,
    /// under the principal of its accounts.
    TargetKind {
        Input = "input", Output = "output", ResourceDelta = "resourceDelta",
        Withdrawal = "withdrawal", Grant = "grant", Revocation = "revocation",
    }
}
record! { Target { kind: TargetKind = "kind", index: u32 = "index", } }
choice! { ReadOnlyRef {
    Object = "object" { object: HeldRef = "objectRef" },
    /// Something of another ledger's state, for the predicate at `target` to act on.
    Import = "import" { target: Target = "target", import_id: Id = "importId" },
    Statement = "statement" { digest: Id = "digest" },
} }
choice! { Use {
    Spend = "spend" { input: u32 = "inputIndex", resource_id: Id = "resourceId" },
    Act = "act" { amount: Amount = "amount", target: Target = "target" },
    Withdraw = "withdraw" { withdrawal: u32 = "withdrawalIndex" },
} }
record! {
    /// A capability that is used, by the object that carries it and by whoever gave the first of its line.
    CapRef { giver: Id = "giver", version: u64 = "version", object_id: Id = "objectId", }
}
record! {
    /// One named use of a capability. The kernel never searches for one.
    CapabilityUse { what: Use = "use", capability: CapRef = "capRef", }
}
record! { Revocation { id: Id = "id", giver: Id = "giver", } }
record! {
    /// Value taken out of the account of a principal, or of a guarded object this transition reads or
    /// consumes, whose predicate then judges it. What is paid in is an output.
    Withdrawal { amount: Amount = "amount", resource_id: Id = "resourceId", principal: Id = "principalId", }
}
names! { Direction { Mint = "mint", Burn = "burn", } }
record! { ResourceDelta {
    entry: ResourceEntry = "entry",
    direction: Direction = "direction",
    /// Null only for a mint of a resource this same intent defines, or a supply a predicate decides.
    capability: Option<CapRef> = "authorizingCapRef",
} }
record! { TargetedRedeemer { target: Target = "target", redeemer: Canonical = "redeemer", fuel_limit: u64 = "fuelLimit", } }
record! { Bounds {
    max_fuel: u64 = "maxFuel",
    max_outputs: u16 = "maxOutputs",
    valid_from_ms: Option<u64> = "validFromMs",
    valid_until_ms: Option<u64> = "validUntilMs",
    max_datum_bytes: u32 = "maxDatumBytes",
} }
/// A length of time that marks of what was carried out lie together for, in minutes: 32 days. Nothing can be tried for longer.
pub const ONCE_PERIOD: u32 = 32 * 24 * 60;
record! {
    /// What is carried out at most once, whoever signs it and however often: an intention, and the account where its mark lies. That is one of
    /// the signers, or a contract that decides here.
    Once { at: Id = "at", id: Id = "id", }
}
impl Once {
    /// The minute after which it cannot be tried any more, which its id begins with. None if that never comes.
    pub fn until(&self) -> Option<u32> {
        let [a, b, c, d, ..] = self.id;
        Some(u32::from_be_bytes([a, b, c, d])).filter(|n| *n != u32::MAX)
    }
    /// The table of its mark, and which period that is for, if the mark goes some time.
    pub fn table(&self) -> (Table, Option<u32>) {
        match self.until().map(|n| n / ONCE_PERIOD) {
            None => (Table::OnceEver, None),
            Some(period) => (if period % 2 == 0 { Table::OnceEven } else { Table::OnceOdd }, Some(period)),
        }
    }
}
record! { IntentBody {
    once: Once = "once",
    /// The rows that `takes` take from, each once.
    rows: Vec<Source> = "rows",
    log_id: Id = "logId",
    /// All carried out or none (`rows::deal`).
    takes: Vec<Take> = "takes",
    wants: Vec<Want> = "wants",
    /// The programs whose word is needed for what is there already: which these are does not follow from the rest. Sorted.
    guards: Vec<Id> = "guards",
    domain_id: DomainId = "domainId",
    /// Canonical CRL programs this transition adds to the ledger's.
    programs: Vec<Canonical> = "programs",
    definitions: Vec<Definition> = "definitions",
    /// Capabilities revoked from this transition on, with everything delegated under them.
    revocations: Vec<Revocation> = "revocations",
    /// Sorted by principal, then resource; one for each account.
    withdrawals: Vec<Withdrawal> = "withdrawals",
    refs: Vec<ReadOnlyRef> = "readOnlyRefs",
    cut_ms: u64 = "authorityCutMs",
    uses: Vec<CapabilityUse> = "capabilityUses",
    inputs: Vec<HeldRef> = "consumedInputs",
    bounds: Bounds = "declaredBounds",
    deltas: Vec<ResourceDelta> = "resourceDeltas",
    outputs: Vec<ProposedObject> = "proposedOutputs",
    signers: Vec<Id> = "requiredSigners",
    redeemers: Vec<TargetedRedeemer> = "redeemersByTarget",
} }
record! { TransitionIntent { body: IntentBody = "body", signatures: Vec<Signature> = "signatures", } }

record! {
    /// Something principals signed outside the transition: an agreement, a vote, a quote. `type_id` is the
    /// hash of the type's name; `payload` is canonical CBOR the type defines.
    StatementCore {
        log_id: Id = "logId",
        type_id: Id = "typeId",
        payload: Canonical = "payload",
        signers: Vec<Id> = "signers",
        domain_id: DomainId = "domainId",
        cut_ms: u64 = "authorityCutMs",
    }
}
record! { SignedStatement { core: StatementCore = "core", signatures: Vec<Signature> = "signatures", } }

record! {
    /// Who used up a version of an object and when. `object` is the hash of its bytes, so that what it said
    /// can still be told.
    ConsumedMarker { tx_id: Id = "txId", fact_id: Id = "factId", object: Id = "object", at_ms: u64 = "authorTimeMs", }
}
record! {
    /// What the ledger keeps of a capability from its issue on, by object id. The object says who holds it;
    /// this says what is left of it, so a use reads the capability and never has to consume it.
    GrantRecord {
        used: Amount = "used",
        limits: Limits = "limits",
        /// The latest period (`time / length`) it was used in. Zero without a period limit.
        period: u64 = "period",
        lineage: Vec<Id> = "lineage",
        revoked: bool = "revoked",
        /// Its grantor, the issuer of its resources, or the holder who delegated it.
        revoker: Id = "revoker",
        used_in_period: Amount = "usedInPeriod",
    }
}
record! {
    /// A unit that was ever minted. The record outlives a burn, so the unit can never be minted again.
    UnitMarker { mint_tx: Id = "mintTxId", }
}
record! { ImportMarker { at_ms: u64 = "atMs", tx_id: Id = "txId", source_log_id: Id = "sourceLogId", source_domain_id: DomainId = "sourceDomainId", } }

impl IntentBody {
    pub fn tx_id(&self) -> Id {
        prefixed("chronolog-ledger/tx/v2", &encode(self))
    }
    /// The transition without who signs it and what statements it relies on, for whoever agrees to it before that is known. All of `once` is in it,
    /// so what they agreed to happens at most once.
    pub fn plan_id(&self) -> Id {
        let refs = self.refs.iter().filter(|r| !matches!(r, ReadOnlyRef::Statement { .. })).cloned().collect();
        prefixed("chronolog-ledger/plan/v1", &encode(&Self { signers: Vec::new(), guards: Vec::new(), refs, ..self.clone() }))
    }
    pub fn fresh_id(tx: &Id, output: usize) -> Id {
        fresh_object_id(tx, crate::cbor::place(output))
    }
}
impl StatementCore {
    pub fn digest(&self) -> Id {
        prefixed("chronolog-ledger/statement/v1", &encode(self))
    }
}
