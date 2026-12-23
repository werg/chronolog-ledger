import ChronologLedger.Cbor
import ChronologLedger.Rows

/-!
# Spec 03's types and their canonical encodings

Objects, resources, capabilities, signed statements and the intent a transition's signers sign, as
`packages/core/src/transition.ts` defines them. The kernel knows no module: a module is a predicate
over these types.
-/

namespace ChronologLedger

abbrev ResourceId := Digest32
abbrev ObjectId := Digest32
abbrev VerifySignature := ByteArray → Digest32 → ByteArray → Bool

structure ObjectRef where
  objectId : ObjectId
  version : Nat
  deriving DecidableEq

def ObjectRef.encode (r : ObjectRef) := fields [("objectId", .bytes r.objectId), ("version", .uint r.version)]

/-- An object and with whom it lies: the person or the contract that has it, by the principal that is paid, or nobody
    if it can never change. So the signed bytes alone say in which topic it is (Spec 14 §3). -/
structure HeldRef extends ObjectRef where
  holder : Option PrincipalId
  deriving DecidableEq

def HeldRef.encode (r : HeldRef) := fields [("objectId", .bytes r.objectId), ("version", .uint r.version), ("holder", nullable .bytes r.holder)]

/-- A capability by the object that carries it, and by whoever gave the first of its line. -/
structure CapRef extends ObjectRef where
  giver : PrincipalId
  deriving DecidableEq

def CapRef.encode (r : CapRef) := fields [("objectId", .bytes r.objectId), ("version", .uint r.version), ("giver", .bytes r.giver)]

def amountBytes (a : Nat) := CborVal.bytes (bigEndian 32 a)

/-- What an entry holds: an amount of a fungible resource, or units of a non-fungible one. -/
inductive Holding where
  | amount (n : U256)
  | units (ids : List Digest32)
  deriving DecidableEq

structure ResourceEntry where
  resourceId : ResourceId
  holding : Holding
  deriving DecidableEq

/-- How much an entry counts against a supply or a capability's limit. -/
def ResourceEntry.quantity (e : ResourceEntry) : Nat :=
  match e.holding with
  | .amount n => n.val
  | .units us => us.length

def ResourceEntry.unitIds (e : ResourceEntry) : List Digest32 :=
  match e.holding with
  | .amount _ => []
  | .units us => us

def ResourceEntry.encode (e : ResourceEntry) : CborVal := fields [("resourceId", .bytes e.resourceId),
  match e.holding with
  | .amount n => ("amount", amountBytes n.val)
  | .units us => ("units", byteStrings us)]

inductive SupplyPolicy where
  | fixed | capabilityControlled | capped
  /-- The policy predicate alone decides every mint and burn: none needs a capability. -/
  | predicateControlled
  deriving DecidableEq

def SupplyPolicy.name : SupplyPolicy → String
  | .fixed => "fixed"
  | .capabilityControlled => "capability-controlled"
  | .capped => "capped"
  | .predicateControlled => "predicate-controlled"

structure ResourceDescriptor where
  fungible : Bool
  originLogId : Digest32
  originDomainId : String
  issuerPrincipalId : PrincipalId
  salt : Digest32
  displayDecimals : Nat
  supplyPolicy : SupplyPolicy
  maxSupply : Option U256
  policyPredicateRef : Option Digest32
  metadataDigest : Digest32
  deriving DecidableEq

def ResourceDescriptor.encode (d : ResourceDescriptor) := fields [
  ("kind", .text (if d.fungible then "fungible" else "non-fungible")),
  ("originLogId", .bytes d.originLogId), ("originDomainId", .text d.originDomainId),
  ("issuerPrincipalId", .bytes d.issuerPrincipalId), ("salt", .bytes d.salt), ("displayDecimals", .uint d.displayDecimals),
  ("supplyPolicy", .text d.supplyPolicy.name), ("maxSupply", nullable (fun n : U256 => amountBytes n.val) d.maxSupply),
  ("policyPredicateRef", nullable casRef d.policyPredicateRef), ("metadataDigest", .bytes d.metadataDigest)]

/-- An asset is called by all that is said of it (Spec 14 §3), so that no other definition can take its place. -/
def ResourceDescriptor.resourceId (d : ResourceDescriptor) : ResourceId :=
  match prefixedCbor "chronolog-ledger/asset/v1" d.encode with | .ok id => id | .error _ => ByteArray.empty

structure SupplyRecord where
  resourceId : ResourceId
  totalMinted : Nat := 0
  totalBurned : Nat := 0
  circulating : Nat := 0
  deriving DecidableEq

def SupplyRecord.encode (s : SupplyRecord) := fields [
  ("totalMinted", amountBytes s.totalMinted),
  ("totalBurned", amountBytes s.totalBurned), ("circulating", amountBytes s.circulating)]

inductive OwnershipGuard where
  | immutable
  | ownedByPrincipal (principalId : PrincipalId)
  | ownedByPredicate (predicateRef paramsDigest : Digest32) (checkOnInit : Bool)
  | sharedByPredicate (domainId : String) (predicateRef paramsDigest : Digest32)
  deriving DecidableEq

def OwnershipGuard.encode : OwnershipGuard → CborVal
  | .immutable => fields [("kind", .text "immutable")]
  | .ownedByPrincipal p => fields [("kind", .text "ownedByPrincipal"), ("principalId", .bytes p)]
  | .ownedByPredicate r d check => fields [("kind", .text "ownedByPredicate"), ("predicateRef", casRef r),
      ("paramsDigest", .bytes d), ("checkOnInit", .bool check)]
  | .sharedByPredicate dom r d => fields [("kind", .text "sharedByPredicate"), ("domainId", .text dom),
      ("predicateRef", casRef r), ("paramsDigest", .bytes d)]

/-- The predicate that guards an object, if one does. -/
def OwnershipGuard.program : OwnershipGuard → Option Digest32
  | .ownedByPredicate r _ _ | .sharedByPredicate _ r _ => some r
  | _ => none

/-- With whom an object lies that is owned like this: with its owner, with itself if a program guards it, or with nobody. -/
def OwnershipGuard.holder (object : ObjectId) : OwnershipGuard → Option PrincipalId
  | .immutable => none
  | .ownedByPrincipal p => some p
  | .ownedByPredicate .. | .sharedByPredicate .. => some (objectPrincipal object)

inductive CapabilitySpec where
  | mint (resources : List ResourceId)
  | burn (resources : List ResourceId)
  /-- Spend what `grantor` owns, to `recipients` only unless none is named. -/
  | spend (grantor : PrincipalId) (resources : List ResourceId) (recipients : Option (List PrincipalId))
  /-- Act for `grantor` in `scope`; predicates decide what that is worth. -/
  | act (grantor : PrincipalId) (scope : String) (target bound : Option Digest32)
  deriving DecidableEq

def CapabilitySpec.encode : CapabilitySpec → CborVal
  | .mint ids => fields [("kind", .text "MintCap"), ("resourceIds", byteStrings ids)]
  | .burn ids => fields [("kind", .text "BurnCap"), ("resourceIds", byteStrings ids)]
  | .spend p ids rs => fields [("kind", .text "SpendCap"), ("grantor", .bytes p), ("resourceIds", byteStrings ids),
      ("allowedRecipients", nullable byteStrings rs)]
  | .act p scope t b => fields [("kind", .text "ActCap"), ("grantor", .bytes p), ("scope", .text scope),
      ("targetObjectId", nullable .bytes t), ("boundDigest", nullable .bytes b)]

structure PeriodLimit where
  lengthMs : Nat
  amount : U256
  deriving DecidableEq

/-- What may be used of a capability, its descendants included: in all, in one transition and in one
    period. Fixed when it is issued. -/
structure Limits where
  total : Option U256 := none
  perTx : Option U256 := none
  period : Option PeriodLimit := none
  deriving DecidableEq

def Limits.encode (l : Limits) := fields [
  ("total", nullable (fun n : U256 => amountBytes n.val) l.total), ("perTx", nullable (fun n : U256 => amountBytes n.val) l.perTx),
  ("period", nullable (fun p : PeriodLimit => fields [("lengthMs", .uint p.lengthMs), ("amount", amountBytes p.amount.val)]) l.period)]

/-- Authority an object carries, identified by the object's id. `lineage` names its ancestors from
    the root down, the parent last: revoking any of them revokes it, and its use counts against the
    limits of them all. `giver` is who gave the first of the line: its grantor, or the issuer of its resources. What is
    left of each of them lies in that account. -/
structure Capability where
  spec : CapabilitySpec
  giver : PrincipalId
  limits : Limits := {}
  validFromMs : Option Nat := none
  expiresAtMs : Option Nat := none
  expiresAtAuthorityCutMs : Option Nat := none
  minAuthorityCutMs : Nat := 0
  delegationDepth : Nat := 0
  lineage : List ObjectId := []
  deriving DecidableEq

def Capability.encode (c : Capability) := fields [
  ("spec", c.spec.encode), ("giver", .bytes c.giver),
  ("limits", c.limits.encode),
  ("temporalBound", fields [("validFromMs", nullable .uint c.validFromMs), ("expiresAtMs", nullable .uint c.expiresAtMs),
    ("expiresAtAuthorityCutMs", nullable .uint c.expiresAtAuthorityCutMs)]),
  ("minAuthorityCutMs", .uint c.minAuthorityCutMs), ("delegationDepth", .uint c.delegationDepth),
  ("lineage", byteStrings c.lineage)]

/-- What the ledger keeps of a capability from its issue on, by giver and object id. The object says who holds
    it; this says what is left of it, so a use reads the capability and never has to consume it. -/
structure GrantRecord where
  limits : Limits
  lineage : List ObjectId := []
  /-- Who may revoke it; none when a predicate held the parent it was delegated from. -/
  revoker : PrincipalId
  revoked : Bool := false
  used : Nat := 0
  /-- The latest period it was used in, and what was used in it. Zero without a period limit. -/
  period : Nat := 0
  usedInPeriod : Nat := 0
  deriving DecidableEq

def GrantRecord.encode (g : GrantRecord) := fields [
  ("limits", g.limits.encode), ("lineage", byteStrings g.lineage), ("revoker", .bytes g.revoker),
  ("revoked", .bool g.revoked), ("used", amountBytes g.used), ("period", .uint g.period),
  ("usedInPeriod", amountBytes g.usedInPeriod)]

structure VersionedObject where
  ref : ObjectRef
  domainId : String
  ownership : OwnershipGuard
  resources : List ResourceEntry
  datum : ByteArray
  capability : Option Capability := none
  originLogId : Digest32
  originDomainId : String
  createdTxId : Digest32
  deriving DecidableEq

def VersionedObject.encode (o : VersionedObject) := fields [
  ("objectId", .bytes o.ref.objectId), ("version", .uint o.ref.version), ("domainId", .text o.domainId),
  ("ownership", o.ownership.encode), ("resources", .array (o.resources.map (·.encode))), ("datum", .bytes o.datum),
  ("capability", nullable Capability.encode o.capability),
  ("provenance", fields [("originLogId", .bytes o.originLogId), ("originDomainId", .text o.originDomainId),
    ("createdTxId", .bytes o.createdTxId)])]

/-- The object and with whom it lies. -/
def VersionedObject.held (o : VersionedObject) : HeldRef := { o.ref with holder := o.ownership.holder o.ref.objectId }

/-- What an output becomes: a new object, the next version of a consumed one, or value paid into its
    owner's accounts, which leaves no object. -/
inductive ProposedIdentity where
  | fresh
  | successor (inputIndex : Nat)
  | account
  deriving DecidableEq

def ProposedIdentity.encode : ProposedIdentity → CborVal
  | .fresh => fields [("kind", .text "fresh")]
  | .successor i => fields [("kind", .text "successor"), ("inputIndex", .uint i)]
  | .account => fields [("kind", .text "account")]

structure ProposedObject where
  identity : ProposedIdentity := .fresh
  ownership : OwnershipGuard
  resources : List ResourceEntry := []
  datum : ByteArray
  capability : Option Capability := none
  /-- The predicate-guarded input this output settles, or none. -/
  allocatedTo : Option Nat := none
  deriving DecidableEq

def ProposedObject.encode (o : ProposedObject) := fields [
  ("identity", o.identity.encode), ("ownership", o.ownership.encode), ("resources", .array (o.resources.map (·.encode))),
  ("datum", .bytes o.datum), ("capability", nullable Capability.encode o.capability), ("allocatedTo", nullable .uint o.allocatedTo)]

/-- What a predicate is run to judge. -/
inductive PredicateTarget where
  | input (index : Nat)
  | output (index : Nat)
  | resourceDelta (index : Nat)
  /-- A withdrawal from the account of a guarded object. -/
  | withdrawal (index : Nat)
  /-- The capability of an output, granted in the name of a guarded object. -/
  | grant (index : Nat)
  /-- A revocation in the name of a guarded object. -/
  | revocation (index : Nat)
  deriving DecidableEq

def PredicateTarget.encode (t : PredicateTarget) :=
  let (kind, i) := match t with
    | .input i => ("input", i)
    | .output i => ("output", i)
    | .resourceDelta i => ("resourceDelta", i)
    | .withdrawal i => ("withdrawal", i)
    | .grant i => ("grant", i)
    | .revocation i => ("revocation", i)
  fields [("kind", .text kind), ("index", .uint i)]

inductive ReadOnlyRef where
  | object (ref : HeldRef)
  /-- Something of another ledger's state, by its `importId`, for the predicate at `target` to act on. -/
  | imported (id : Digest32) (target : PredicateTarget)
  | statement (digest : Digest32)
  deriving DecidableEq

def ReadOnlyRef.encode : ReadOnlyRef → CborVal
  | .object r => fields [("kind", .text "object"), ("objectRef", r.encode)]
  | .imported id t => fields [("kind", .text "import"), ("importId", .bytes id), ("target", t.encode)]
  | .statement d => fields [("kind", .text "statement"), ("digest", .bytes d)]

inductive NamedUse where
  | spend (inputIndex : Nat) (resourceId : ResourceId)
  | act (target : PredicateTarget) (amount : U256)
  | withdraw (withdrawalIndex : Nat)
  deriving DecidableEq

/-- One named use of a capability. The kernel never searches for one. -/
structure CapabilityUse where
  capRef : CapRef
  use : NamedUse
  deriving DecidableEq

def CapabilityUse.encode (u : CapabilityUse) := fields [("capRef", u.capRef.encode), ("use", match u.use with
  | .spend i r => fields [("kind", .text "spend"), ("inputIndex", .uint i), ("resourceId", .bytes r)]
  | .act t n => fields [("kind", .text "act"), ("target", t.encode), ("amount", amountBytes n.val)]
  | .withdraw i => fields [("kind", .text "withdraw"), ("withdrawalIndex", .uint i)])]

/-- A capability to revoke, and whoever gave the first of its line. -/
structure Revocation where
  id : ObjectId
  giver : PrincipalId
  deriving DecidableEq
def Revocation.encode (r : Revocation) := fields [("id", .bytes r.id), ("giver", .bytes r.giver)]

/-- What names an account: a principal and a fungible resource. -/
abbrev AccountKey := PrincipalId × ResourceId

/-- Value taken out of an account. What is paid into one is an output (`ProposedIdentity.account`). -/
structure Withdrawal where
  principalId : PrincipalId
  resourceId : ResourceId
  amount : U256
  deriving DecidableEq

def Withdrawal.encode (w : Withdrawal) := fields [
  ("principalId", .bytes w.principalId), ("resourceId", .bytes w.resourceId), ("amount", amountBytes w.amount.val)]
def Withdrawal.account (w : Withdrawal) : AccountKey := (w.principalId, w.resourceId)
/-- A withdrawal as an entry of the balance it goes into. -/
def Withdrawal.entry (w : Withdrawal) : ResourceEntry := ⟨w.resourceId, .amount w.amount⟩

structure ResourceDelta where
  entry : ResourceEntry
  mint : Bool
  /-- None only for a mint of a resource this same intent defines. -/
  authorizingCapRef : Option CapRef
  deriving DecidableEq

def ResourceDelta.encode (d : ResourceDelta) := fields [("entry", d.entry.encode),
  ("direction", .text (if d.mint then "mint" else "burn")), ("authorizingCapRef", nullable CapRef.encode d.authorizingCapRef)]

structure TargetedRedeemer where
  target : PredicateTarget
  redeemer : ByteArray
  fuelLimit : Nat
  deriving DecidableEq

def TargetedRedeemer.encode (r : TargetedRedeemer) := fields [
  ("target", r.target.encode), ("redeemer", .bytes r.redeemer), ("fuelLimit", .uint r.fuelLimit)]

structure DeclaredBounds where
  maxFuel : Nat
  maxOutputs : Nat := 32
  maxDatumBytes : Nat := 4096
  validFromMs : Option Nat := none
  validUntilMs : Option Nat := none
  deriving DecidableEq

def DeclaredBounds.encode (b : DeclaredBounds) := fields [
  ("maxFuel", .uint b.maxFuel), ("maxOutputs", .uint b.maxOutputs), ("maxDatumBytes", .uint b.maxDatumBytes),
  ("validFromMs", nullable .uint b.validFromMs), ("validUntilMs", nullable .uint b.validUntilMs)]

/-- What is carried out at most once, whoever signs it and however often: an intention, and the account where its mark
    lies (Spec 14 §3). The first 4 bytes of `id` say until which minute it can be carried out at all. -/
structure Once where
  at_ : PrincipalId
  id : Digest32
  deriving DecidableEq
def Once.encode (o : Once) := fields [("at", .bytes o.at_), ("id", .bytes o.id)]
/-- The minute after which it cannot be carried out any more; none for one that is for good. -/
def Once.until_ (o : Once) : Option Nat :=
  let n := fromBigEndian (o.id.extract 0 4)
  if n = 2^32 - 1 then none else some n

/-! ## Rows (Spec 17 §2)

The laws of `Rows.lean` speak of numbers. A principal is one more than its bytes as a number, since 0 stands for whoever
lays a row; an asset is its bytes as a number. -/

def placeOf (p : PrincipalId) : Rows.Place := fromBigEndian p + 1
def principalOf (p : Rows.Place) : PrincipalId := bigEndian 32 (p - 1)
def assetOf (r : ResourceId) : Rows.Asset := fromBigEndian r
def resourceOf (a : Rows.Asset) : ResourceId := bigEndian 32 a

def encodeNamed (p : Rows.Place) : CborVal :=
  if p = Rows.layer then fields [("kind", .text "layer")]
  else fields [("kind", .text "one"), ("principalId", .bytes (principalOf p))]
/-- `per` 0 is the whole row, and is written as nothing. -/
def encodeTerms (c : Rows.Cond) : CborVal := fields [
  ("by", nullable encodeNamed c.by_), ("of", .bytes (resourceOf c.pay)), ("least", amountBytes c.least),
  ("per", if c.per = 0 then .null else amountBytes c.per), ("only", nullable encodeNamed c.only), ("from", .uint c.from_),
  ("until", if c.days = 0 then fields [("kind", .text "day"), ("number", .uint c.until_)]
    else fields [("kind", .text "days"), ("number", .uint c.days)]), ("bound", .bool c.bound)]
/-- What an owner attaches to a row they lay. -/
structure Laying where
  terms : Rows.Cond
  form : Option Rows.Cond
  deriving DecidableEq
def Laying.encode (l : Laying) : CborVal := fields [("terms", encodeTerms l.terms), ("form", nullable encodeTerms l.form)]

/-- A row that a transition takes from: what somebody has free of an asset, or one that was laid. -/
inductive RowSource where
  | balance (k : AccountKey)
  | row (id : Digest32)
  deriving DecidableEq
def RowSource.encode : RowSource → CborVal
  | .balance k => fields [("kind", .text "balance"), ("owner", .bytes k.1), ("resourceId", .bytes k.2)]
  | .row id => fields [("kind", .text "row"), ("rowId", .bytes id)]
/-- So much of the row at `row` among the transition's goes to `to_`, on the word of `by_`. -/
structure RowTake where
  row : Nat
  amount : U256
  by_ : PrincipalId
  to_ : PrincipalId
  laid : Option Laying
  deriving DecidableEq
def RowTake.encode (t : RowTake) : CborVal := fields [("row", .uint t.row), ("amount", amountBytes t.amount.val), ("by", .bytes t.by_),
  ("to", .bytes t.to_), ("laid", nullable Laying.encode t.laid)]
/-- What somebody has to get from others in all, beside what their rows say. -/
structure RowWant where
  to_ : PrincipalId
  of_ : ResourceId
  amount : U256
  form : Option Rows.Cond
  deriving DecidableEq
def RowWant.encode (w : RowWant) : CborVal := fields [("to", .bytes w.to_), ("of", .bytes w.of_), ("amount", amountBytes w.amount.val),
  ("form", nullable encodeTerms w.form)]
/-- A row that was laid, as its topic keeps it. -/
def encodeRow (r : Rows.Row) : CborVal := fields [("owner", .bytes (principalOf r.owner)), ("resourceId", .bytes (resourceOf r.what)),
  ("amount", amountBytes r.n), ("laid", (Laying.mk r.toCond r.form).encode)]

structure IntentBody where
  logId : Digest32
  domainId : String
  authorityCutMs : Nat
  once : Once
  requiredSigners : List PrincipalId
  /-- The rows that `takes` take from, each once. In the bytes they are called `rows`. -/
  sources : List RowSource := []
  /-- All carried out or none. -/
  takes : List RowTake := []
  wants : List RowWant := []
  /-- The programs whose word is needed for what is there already. Which these are does not follow from the rest, so
      whoever writes the transaction looks it up. Sorted. -/
  guards : List Digest32 := []
  consumedInputs : List HeldRef
  /-- Sorted by principal, then resource; one for each account. -/
  withdrawals : List Withdrawal := []
  readOnlyRefs : List ReadOnlyRef := []
  capabilityUses : List CapabilityUse := []
  /-- Capabilities revoked, by object id, before anything is used. -/
  revocations : List Revocation := []
  /-- Canonical CRL programs this transition adds to the ledger's programs. -/
  programs : List ByteArray := []
  definitions : List ResourceDescriptor := []
  proposedOutputs : List ProposedObject
  resourceDeltas : List ResourceDelta := []
  redeemersByTarget : List TargetedRedeemer := []
  declaredBounds : DeclaredBounds
  deriving DecidableEq

def encodeIntentBody (b : IntentBody) := fields [
  ("logId", .bytes b.logId), ("domainId", .text b.domainId), ("authorityCutMs", .uint b.authorityCutMs),
  ("rows", .array (b.sources.map (·.encode))), ("takes", .array (b.takes.map (·.encode))), ("wants", .array (b.wants.map (·.encode))),
  ("once", b.once.encode), ("requiredSigners", byteStrings b.requiredSigners), ("guards", byteStrings b.guards), ("consumedInputs", .array (b.consumedInputs.map (·.encode))),
  ("withdrawals", .array (b.withdrawals.map (·.encode))),
  ("readOnlyRefs", .array (b.readOnlyRefs.map (·.encode))), ("capabilityUses", .array (b.capabilityUses.map (·.encode))),
  ("revocations", .array (b.revocations.map (·.encode))), ("programs", byteStrings b.programs), ("definitions", .array (b.definitions.map (·.encode))),
  ("proposedOutputs", .array (b.proposedOutputs.map (·.encode))),
  ("resourceDeltas", .array (b.resourceDeltas.map (·.encode))),
  ("redeemersByTarget", .array (b.redeemersByTarget.map (·.encode))),
  ("declaredBounds", b.declaredBounds.encode)]

structure TransitionIntent where
  body : IntentBody
  signatures : List ByteArray

/-- Something principals signed outside the transaction; each signer signs `statementDigest`. -/
structure StatementCore where
  logId : Digest32
  domainId : String
  authorityCutMs : Nat
  typeId : Digest32
  signers : List PrincipalId
  payload : ByteArray

structure SignedStatement where
  core : StatementCore
  signatures : List ByteArray

def encodeStatementCore (s : StatementCore) := fields [
  ("logId", .bytes s.logId), ("domainId", .text s.domainId), ("authorityCutMs", .uint s.authorityCutMs),
  ("typeId", .bytes s.typeId), ("signers", byteStrings s.signers), ("payload", .bytes s.payload)]

def txId (b : IntentBody) := prefixedCbor "chronolog-ledger/tx/v2" (encodeIntentBody b)
/-- The transition without who signs it, what statements it relies on and which programs that takes, for someone to agree to
    in a statement. All of `once` is in it, so what they agreed to happens at most once. -/
def planId (b : IntentBody) := prefixedCbor "chronolog-ledger/plan/v1" (encodeIntentBody { b with
  requiredSigners := [], guards := [], readOnlyRefs := b.readOnlyRefs.filter fun | .statement _ => false | _ => true })
/-- Neither the signers nor the statements of a transition change its plan. -/
theorem planId_unsigned (b : IntentBody) (signers : List PrincipalId) (digests : List Digest32) :
    planId { b with requiredSigners := signers, readOnlyRefs := b.readOnlyRefs ++ digests.map .statement } = planId b := by
  have none (p : ReadOnlyRef → Bool) (h : ∀ d, p (.statement d) = false) : (digests.map ReadOnlyRef.statement).filter p = [] := by
    simp [List.filter_eq_nil_iff, h]
  simp [planId, List.filter_append, none]
def statementDigest (s : StatementCore) := prefixedCbor "chronolog-ledger/statement/v1" (encodeStatementCore s)
def statementType (name : String) : Digest32 := prefixedHash "chronolog-ledger/statement-type/v1" (framedString name)
/-- What a committee is hashed under. -/
def committeeTag : String := "chronolog-ledger/committee/v2"
/-- The most members a committee may have: as many as fit in the statement by which it hands over (`handoverTy`). -/
abbrev maxCommittee : Nat := 58
/-- The type of the statements nobody signs: what the ledger found itself. -/
def findingType : Digest32 := sha256 "chronolog-ledger/finding/v1".toUTF8

/-- What each required signer signs. -/
def sigPayload (logId : Digest32) (domainId : String) (tx : Digest32) : Digest32 :=
  prefixedHash "chronolog-ledger/tx-sig/v1" (logId ++ framedString domainId ++ tx)

/-! ## Strict readers

A record reader refuses extra fields as well as missing ones, so nothing a signer committed to can
be projected away (`packages/core/src/reader.ts`). -/

namespace Read

def invalid : String := "codec:invalid_cbor"

/-- The values of exactly the fields `names`, in that order. -/
def record (names : List String) (v : CborVal) : Result (List CborVal) := do
  let .map kvs := v | throw invalid
  unless kvs.length == names.length do throw invalid
  names.mapM fun name => match v.field? name with
    | some x => .ok x
    | none => .error invalid

def bytes : CborVal → Result ByteArray
  | .bytes b => .ok b
  | _ => .error invalid
def digest (v : CborVal) : Result Digest32 := do
  let b ← bytes v
  if b.size == 32 then return b else throw invalid
def text : CborVal → Result String
  | .text s => .ok s
  | _ => .error invalid
/-- The id of a domain, as Chronolog allows one: 1 to 128 characters. -/
def isDomainId (s : String) : Bool :=
  let plain (c : Char) := c.isAlphanum
  match s.toList with
  | [] => false
  | c :: cs => plain c && cs.length < 128 && cs.all fun c => plain c || c ∈ ['.', '_', ':', '-']
def domainId (v : CborVal) : Result String := do
  let s ← text v
  if isDomainId s then return s else throw invalid
def flag : CborVal → Result Bool
  | .bool b => .ok b
  | _ => .error invalid
def upTo (max : Nat) : CborVal → Result Nat
  | .uint n => if n ≤ max then .ok n else .error invalid
  | _ => .error invalid
def u64 := upTo (2^64 - 1)
def u32 := upTo (2^32 - 1)
def amount (v : CborVal) : Result U256 := do
  let some n := bytesToU256 (← bytes v) | throw invalid
  return n
def list {α : Type} (read : CborVal → Result α) : CborVal → Result (List α)
  | .array xs => xs.mapM read
  | _ => .error invalid
def opt {α : Type} (read : CborVal → Result α) : CborVal → Result (Option α)
  | .null => .ok none
  | v => (read v).map some
/-- Bytes that are themselves canonical ledger CBOR. -/
def canonical (v : CborVal) : Result ByteArray := do
  let b ← bytes v
  match decodeLedgerCbor b with
  | .ok _ => return b
  | .error _ => throw invalid
def cas : CborVal → Result Digest32
  | .array [.text "cas", d] => digest d
  | _ => .error invalid
def kind (v : CborVal) : Result String :=
  match v.field? "kind" with
  | some k => text k
  | none => .error invalid

def objectRef (v : CborVal) : Result ObjectRef := do
  let [i, n] ← record ["objectId", "version"] v | throw invalid
  return ⟨← digest i, ← u64 n⟩

def heldRef (v : CborVal) : Result HeldRef := do
  let [i, n, h] ← record ["objectId", "version", "holder"] v | throw invalid
  return ⟨⟨← digest i, ← u64 n⟩, ← opt digest h⟩
def capRef (v : CborVal) : Result CapRef := do
  let [i, n, g] ← record ["objectId", "version", "giver"] v | throw invalid
  return ⟨⟨← digest i, ← u64 n⟩, ← digest g⟩
def once (v : CborVal) : Result Once := do
  let [a, i] ← record ["at", "id"] v | throw invalid
  return ⟨← digest a, ← digest i⟩
def revocation (v : CborVal) : Result Revocation := do
  let [i, g] ← record ["id", "giver"] v | throw invalid
  return ⟨← digest i, ← digest g⟩

def entry (v : CborVal) : Result ResourceEntry := do
  if (v.field? "units").isSome then
    let [r, us] ← record ["resourceId", "units"] v | throw invalid
    return ⟨← digest r, .units (← list digest us)⟩
  let [r, n] ← record ["resourceId", "amount"] v | throw invalid
  return ⟨← digest r, .amount (← amount n)⟩

def ownership (v : CborVal) : Result OwnershipGuard := do
  match ← kind v with
  | "immutable" =>
    let _ ← record ["kind"] v
    return .immutable
  | "ownedByPrincipal" =>
    let [_, p] ← record ["kind", "principalId"] v | throw invalid
    return .ownedByPrincipal (← digest p)
  | "ownedByPredicate" =>
    let [_, r, d, c] ← record ["kind", "predicateRef", "paramsDigest", "checkOnInit"] v | throw invalid
    return .ownedByPredicate (← cas r) (← digest d) (← flag c)
  | "sharedByPredicate" =>
    let [_, dom, r, d] ← record ["kind", "domainId", "predicateRef", "paramsDigest"] v | throw invalid
    return .sharedByPredicate (← domainId dom) (← cas r) (← digest d)
  | _ => throw invalid

def spec (v : CborVal) : Result CapabilitySpec := do
  match ← kind v with
  | "MintCap" =>
    let [_, ids] ← record ["kind", "resourceIds"] v | throw invalid
    return .mint (← list digest ids)
  | "BurnCap" =>
    let [_, ids] ← record ["kind", "resourceIds"] v | throw invalid
    return .burn (← list digest ids)
  | "SpendCap" =>
    let [_, g, ids, rs] ← record ["kind", "grantor", "resourceIds", "allowedRecipients"] v | throw invalid
    return .spend (← digest g) (← list digest ids) (← opt (list digest) rs)
  | "ActCap" =>
    let [_, g, s, t, b] ← record ["kind", "grantor", "scope", "targetObjectId", "boundDigest"] v | throw invalid
    return .act (← digest g) (← text s) (← opt digest t) (← opt digest b)
  | _ => throw invalid

def limits (v : CborVal) : Result Limits := do
  let [t, x, p] ← record ["total", "perTx", "period"] v | throw invalid
  let period ← opt (fun q => do
    let [l, n] ← record ["lengthMs", "amount"] q | throw invalid
    return (⟨← u64 l, ← amount n⟩ : PeriodLimit)) p
  return ⟨← opt amount t, ← opt amount x, period⟩

def capability (v : CborVal) : Result Capability := do
  let [s, g, l, t, m, d, lin] ← record ["spec", "giver", "limits", "temporalBound", "minAuthorityCutMs", "delegationDepth", "lineage"] v
    | throw invalid
  let [f, e, a] ← record ["validFromMs", "expiresAtMs", "expiresAtAuthorityCutMs"] t | throw invalid
  return {
    spec := ← spec s, giver := ← digest g, limits := ← limits l, validFromMs := ← opt u64 f, expiresAtMs := ← opt u64 e,
    expiresAtAuthorityCutMs := ← opt u64 a, minAuthorityCutMs := ← u64 m, delegationDepth := ← upTo 8 d,
    lineage := ← list digest lin }

def versionedObject (v : CborVal) : Result VersionedObject := do
  let [i, n, dom, own, rs, dat, c, p] ← record
    ["objectId", "version", "domainId", "ownership", "resources", "datum", "capability", "provenance"] v | throw invalid
  let [l, d, t] ← record ["originLogId", "originDomainId", "createdTxId"] p | throw invalid
  return {
    ref := ⟨← digest i, ← u64 n⟩, domainId := ← domainId dom, ownership := ← ownership own, resources := ← list entry rs,
    datum := ← canonical dat, capability := ← opt capability c, originLogId := ← digest l, originDomainId := ← domainId d,
    createdTxId := ← digest t }

def identity (v : CborVal) : Result ProposedIdentity := do
  match ← kind v with
  | "fresh" =>
    let _ ← record ["kind"] v
    return .fresh
  | "successor" =>
    let [_, i] ← record ["kind", "inputIndex"] v | throw invalid
    return .successor (← u32 i)
  | "account" =>
    let _ ← record ["kind"] v
    return .account
  | _ => throw invalid

def proposedObject (v : CborVal) : Result ProposedObject := do
  let [i, own, rs, dat, c, a] ← record ["identity", "ownership", "resources", "datum", "capability", "allocatedTo"] v
    | throw invalid
  return {
    identity := ← identity i, ownership := ← ownership own, resources := ← list entry rs, datum := ← canonical dat,
    capability := ← opt capability c, allocatedTo := ← opt u32 a }

def target (v : CborVal) : Result PredicateTarget := do
  let [k, i] ← record ["kind", "index"] v | throw invalid
  let i ← u32 i
  match ← text k with
  | "input" => return .input i
  | "output" => return .output i
  | "resourceDelta" => return .resourceDelta i
  | "withdrawal" => return .withdrawal i
  | "grant" => return .grant i
  | "revocation" => return .revocation i
  | _ => throw invalid

def readOnlyRef (v : CborVal) : Result ReadOnlyRef := do
  match ← kind v with
  | "object" =>
    let [_, r] ← record ["kind", "objectRef"] v | throw invalid
    return .object (← heldRef r)
  | "import" =>
    let [_, d, t] ← record ["kind", "importId", "target"] v | throw invalid
    return .imported (← digest d) (← target t)
  | "statement" =>
    let [_, d] ← record ["kind", "digest"] v | throw invalid
    return .statement (← digest d)
  | _ => throw invalid

def capabilityUse (v : CborVal) : Result CapabilityUse := do
  let [r, u] ← record ["capRef", "use"] v | throw invalid
  let use ← match ← kind u with
    | "spend" =>
      let [_, i, res] ← record ["kind", "inputIndex", "resourceId"] u | throw invalid
      pure (NamedUse.spend (← u32 i) (← digest res))
    | "act" =>
      let [_, t, n] ← record ["kind", "target", "amount"] u | throw invalid
      pure (NamedUse.act (← target t) (← amount n))
    | "withdraw" =>
      let [_, i] ← record ["kind", "withdrawalIndex"] u | throw invalid
      pure (NamedUse.withdraw (← u32 i))
    | _ => throw invalid
  return ⟨← capRef r, use⟩

def withdrawal (v : CborVal) : Result Withdrawal := do
  let [p, r, n] ← record ["principalId", "resourceId", "amount"] v | throw invalid
  return ⟨← digest p, ← digest r, ← amount n⟩

def descriptor (v : CborVal) : Result ResourceDescriptor := do
  let [k, l, dom, iss, salt, dec, pol, mx, pred, about] ← record ["kind", "originLogId", "originDomainId",
    "issuerPrincipalId", "salt", "displayDecimals", "supplyPolicy", "maxSupply", "policyPredicateRef", "metadataDigest"] v
    | throw invalid
  let fungible ← match ← text k with
    | "fungible" => pure true
    | "non-fungible" => pure false
    | _ => throw invalid
  let supplyPolicy ← match ← text pol with
    | "fixed" => pure SupplyPolicy.fixed
    | "capability-controlled" => pure .capabilityControlled
    | "capped" => pure .capped
    | "predicate-controlled" => pure .predicateControlled
    | _ => throw invalid
  return {
    fungible, originLogId := ← digest l, originDomainId := ← domainId dom,
    issuerPrincipalId := ← digest iss, salt := ← digest salt, displayDecimals := ← u32 dec, supplyPolicy,
    maxSupply := ← opt amount mx, policyPredicateRef := ← opt cas pred, metadataDigest := ← digest about }

def delta (v : CborVal) : Result ResourceDelta := do
  let [e, d, r] ← record ["entry", "direction", "authorizingCapRef"] v | throw invalid
  let mint ← match ← text d with
    | "mint" => pure true
    | "burn" => pure false
    | _ => throw invalid
  return ⟨← entry e, mint, ← opt capRef r⟩

def redeemer (v : CborVal) : Result TargetedRedeemer := do
  let [t, r, f] ← record ["target", "redeemer", "fuelLimit"] v | throw invalid
  return ⟨← target t, ← canonical r, ← u64 f⟩

def bounds (v : CborVal) : Result DeclaredBounds := do
  let [f, o, d, a, z] ← record ["maxFuel", "maxOutputs", "maxDatumBytes", "validFromMs", "validUntilMs"] v | throw invalid
  return ⟨← u64 f, ← upTo 65535 o, ← u32 d, ← opt u64 a, ← opt u64 z⟩

def named (v : CborVal) : Result Rows.Place := do
  match ← kind v with
  | "layer" => let _ ← record ["kind"] v; return Rows.layer
  | "one" =>
    let [_, p] ← record ["kind", "principalId"] v | throw invalid
    return placeOf (← digest p)
  | _ => throw invalid
def positive (n : Nat) : Result Nat := if n = 0 then throw invalid else return n
/-- "At least 5 for each 0" would be a price of nothing, and "for 0 days" open to nobody: neither can be written. -/
def terms (v : CborVal) : Result Rows.Cond := do
  let [b, of_, l, p, o, f, u, w] ← record ["by", "of", "least", "per", "only", "from", "until", "bound"] v | throw invalid
  let [_, n] ← record ["kind", "number"] u | throw invalid
  let isDay := (← kind u) == "day"
  unless isDay || (← kind u) == "days" do throw invalid
  let number ← if isDay then u64 n else do positive (← upTo 36525 n)
  let piece ← opt (fun v => do positive (← amount v).val) p
  return {
    by_ := ← opt named b, pay := assetOf (← digest of_), least := (← amount l).val, per := piece.getD 0,
    only := ← opt named o, from_ := ← u64 f, until_ := if isDay then number else 0, days := if isDay then 0 else number, bound := ← flag w }
def laying (v : CborVal) : Result Laying := do
  let [t, f] ← record ["terms", "form"] v | throw invalid
  return ⟨← terms t, ← opt terms f⟩
def rowSource (v : CborVal) : Result RowSource := do
  match ← kind v with
  | "balance" =>
    let [_, o, r] ← record ["kind", "owner", "resourceId"] v | throw invalid
    return .balance (← digest o, ← digest r)
  | "row" =>
    let [_, i] ← record ["kind", "rowId"] v | throw invalid
    return .row (← digest i)
  | _ => throw invalid
def rowTake (v : CborVal) : Result RowTake := do
  let [r, n, b, t, l] ← record ["row", "amount", "by", "to", "laid"] v | throw invalid
  return ⟨← u32 r, ← amount n, ← digest b, ← digest t, ← opt laying l⟩
def rowWant (v : CborVal) : Result RowWant := do
  let [t, o, n, f] ← record ["to", "of", "amount", "form"] v | throw invalid
  return ⟨← digest t, ← digest o, ← amount n, ← opt terms f⟩

def intentBody (v : CborVal) : Result IntentBody := do
  let [rs, ts, ws, l, dom, cut, o, sig, gs, ins, takes, refs, uses, revs, progs, defs, outs, deltas, reds, bnd] ← record ["rows", "takes", "wants", "logId", "domainId",
    "authorityCutMs", "once", "requiredSigners", "guards", "consumedInputs", "withdrawals", "readOnlyRefs", "capabilityUses", "revocations", "programs", "definitions",
    "proposedOutputs", "resourceDeltas", "redeemersByTarget", "declaredBounds"] v | throw invalid
  return {
    sources := ← list rowSource rs, takes := ← list rowTake ts, wants := ← list rowWant ws,
    logId := ← digest l, domainId := ← domainId dom, authorityCutMs := ← u64 cut, once := ← once o, requiredSigners := ← list digest sig,
    guards := ← list digest gs, consumedInputs := ← list heldRef ins, withdrawals := ← list withdrawal takes, readOnlyRefs := ← list readOnlyRef refs, capabilityUses := ← list capabilityUse uses,
    revocations := ← list revocation revs, programs := ← list canonical progs, definitions := ← list descriptor defs, proposedOutputs := ← list proposedObject outs,
    resourceDeltas := ← list delta deltas, redeemersByTarget := ← list redeemer reds, declaredBounds := ← bounds bnd }

def signature (v : CborVal) : Result ByteArray := do
  let b ← bytes v
  if b.size == 3309 then return b else throw invalid

def statement (v : CborVal) : Result SignedStatement := do
  let [c, sigs] ← record ["core", "signatures"] v | throw invalid
  let [l, dom, cut, ty, who, pay] ← record ["logId", "domainId", "authorityCutMs", "typeId", "signers", "payload"] c
    | throw invalid
  return ⟨⟨← digest l, ← domainId dom, ← u64 cut, ← digest ty, ← list digest who, ← canonical pay⟩, ← list signature sigs⟩

def grant (v : CborVal) : Result GrantRecord := do
  let [l, lin, who, dead, n, p, m] ← record ["limits", "lineage", "revoker", "revoked", "used", "period", "usedInPeriod"] v
    | throw invalid
  return {
    limits := ← limits l, lineage := ← list digest lin, revoker := ← digest who, revoked := ← flag dead,
    used := (← amount n).val, period := ← u64 p, usedInPeriod := (← amount m).val }

/-- A transition as a fact carries it. -/
def transitionIntent (v : CborVal) : Result TransitionIntent := do
  let [b, sigs] ← record ["body", "signatures"] v | throw invalid
  return ⟨← intentBody b, ← list signature sigs⟩

def supply (resourceId : ResourceId) (v : CborVal) : Result SupplyRecord := do
  let [m, b, c] ← record ["totalMinted", "totalBurned", "circulating"] v | throw invalid
  return ⟨resourceId, (← amount m).val, (← amount b).val, (← amount c).val⟩

end Read

/-- Strict decoding of a whole value: any fault is `codec:invalid_cbor`. -/
def decodeAs {α : Type} (read : CborVal → Result α) (b : ByteArray) : Result α :=
  match decodeLedgerCbor b with
  | .ok v => read v
  | .error _ => .error Read.invalid
/-- The same for what has a size limit of its own: a transition, a statement, an import. -/
def decodePart {α : Type} (read : CborVal → Result α) (b : ByteArray) : Result α :=
  if b.size > maxPartBytes then .error Read.invalid else decodeAs read b

end ChronologLedger
