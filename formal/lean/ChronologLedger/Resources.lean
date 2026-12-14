import ChronologLedger.Frontiers
import ChronologLedger.Prolly
import ChronologLedger.CrlEval

namespace ChronologLedger

abbrev ResourceId := Digest32
abbrev ObjectId := Digest32
abbrev VerifySignature := ByteArray → Digest32 → ByteArray → Bool

structure ObjectRef where
  objectId : ObjectId
  version : Nat
  deriving DecidableEq

def ObjectRef.encode (r : ObjectRef) := fields [("objectId", .bytes r.objectId), ("version", .uint r.version)]

inductive OwnershipGuard where
  | immutable
  | ownedByPrincipal (principalId : PrincipalId)
  | ownedByPredicate (predicateRef paramsDigest : Digest32) (checkOnInit : Bool)
  | sharedByPredicate (domainId : String) (predicateRef paramsDigest : Digest32)
  deriving BEq, DecidableEq

def OwnershipGuard.encode : OwnershipGuard → CborVal
  | .immutable => fields [("kind", .text "immutable")]
  | .ownedByPrincipal p => fields [("kind", .text "ownedByPrincipal"), ("principalId", .bytes p)]
  | .ownedByPredicate r d check => fields [("kind", .text "ownedByPredicate"), ("predicateRef", casRef r),
      ("paramsDigest", .bytes d), ("checkOnInit", .bool check)]
  | .sharedByPredicate dom r d => fields [("kind", .text "sharedByPredicate"), ("domainId", .text dom),
      ("predicateRef", casRef r), ("paramsDigest", .bytes d)]

def OwnershipGuard.validFor (domain : String) : OwnershipGuard → Bool
  | .immutable => true
  | .ownedByPrincipal p => p.size == 32
  | .ownedByPredicate r d _ => r.size == 32 && d.size == 32
  | .sharedByPredicate dom r d => dom == domain && r.size == 32 && d.size == 32

structure ResourceEntry where
  resourceId : ResourceId
  fungibleAmount : U256
  deriving BEq

def amountBytes (a : U256) := CborVal.bytes (u256ToBytes a)

def ResourceEntry.encode (e : ResourceEntry) := fields [
  ("resourceId", .bytes e.resourceId), ("fungibleAmount", amountBytes e.fungibleAmount)]

inductive CapabilityKind where
  | mint (ids : List ResourceId)
  | burn (ids : List ResourceId)
  | spend (grantor : PrincipalId) (ids : List ResourceId) (recipients : Option (List PrincipalId))
  | release (target agreement : Root)
  deriving BEq

def CapabilityKind.encode : CapabilityKind → CborVal
  | .mint ids => fields [("kind", .text "MintCap"), ("resourceIds", byteStrings ids)]
  | .burn ids => fields [("kind", .text "BurnCap"), ("resourceIds", byteStrings ids)]
  | .spend p ids rs => fields [("kind", .text "SpendCap"), ("grantorPrincipalId", .bytes p),
      ("resourceIds", byteStrings ids), ("allowedRecipients", nullable byteStrings rs)]
  | .release t a => fields [("kind", .text "ReleaseCap"), ("targetObjectId", nullable .bytes t),
      ("boundAgreementDigest", nullable .bytes a)]

structure CapabilityPayload where
  capId : Digest32
  spec : CapabilityKind
  quantitativeCap : Option (U256 × U256)
  validFromMs : Option Nat := none
  expiresAtMs : Option Nat := none
  expiresAtAuthorityCutMs : Option Nat := none
  authorityLogId : Digest32
  revocationKey : Digest32
  minAuthorityCutMs : Nat
  delegationDepth : Nat := 0
  deriving BEq

def CapabilityPayload.encode (c : CapabilityPayload) := fields [
  ("capId", .bytes c.capId), ("spec", c.spec.encode),
  ("quantitativeCap", nullable (fun q : U256 × U256 =>
    fields [("remaining", amountBytes q.1), ("maxPerTx", amountBytes q.2)]) c.quantitativeCap),
  ("temporalBound", fields [("validFromMs", nullable .uint c.validFromMs),
    ("expiresAtMs", nullable .uint c.expiresAtMs),
    ("expiresAtAuthorityCutMs", nullable .uint c.expiresAtAuthorityCutMs)]),
  ("revocationAnchor", fields [("authorityLogId", .bytes c.authorityLogId),
    ("revocationKey", .bytes c.revocationKey), ("minAuthorityCutMs", .uint c.minAuthorityCutMs)]),
  ("delegationDepth", .uint c.delegationDepth)]

structure VersionedObject where
  ref : ObjectRef
  domainId : String
  ownership : OwnershipGuard
  resources : List ResourceEntry
  datum : ByteArray
  capability : Option CapabilityPayload := none
  originLogId : Digest32
  originDomainId : String
  createdTxId : Digest32

def VersionedObject.encode (o : VersionedObject) := fields [
  ("objectId", .bytes o.ref.objectId), ("version", .uint o.ref.version), ("domainId", .text o.domainId),
  ("ownership", o.ownership.encode), ("resources", .array (o.resources.map ResourceEntry.encode)),
  ("datum", .bytes o.datum), ("capability", nullable CapabilityPayload.encode o.capability),
  ("provenance", fields [("originLogId", .bytes o.originLogId), ("originDomainId", .text o.originDomainId),
    ("createdTxId", .bytes o.createdTxId)])]

inductive ProposedIdentity where
  | fresh
  | successor (inputIndex : Nat)
  deriving BEq

def ProposedIdentity.encode : ProposedIdentity → CborVal
  | .fresh => fields [("kind", .text "fresh")]
  | .successor i => fields [("kind", .text "successor"), ("inputIndex", .uint i)]

structure ProposedObject where
  identity : ProposedIdentity
  ownership : OwnershipGuard
  resources : List ResourceEntry
  datum : ByteArray
  capability : Option CapabilityPayload := none

def ProposedObject.encode (o : ProposedObject) := fields [
  ("identity", o.identity.encode), ("ownership", o.ownership.encode),
  ("resources", .array (o.resources.map ResourceEntry.encode)), ("datum", .bytes o.datum),
  ("capability", nullable CapabilityPayload.encode o.capability)]

inductive ReadOnlyRef where
  | object (ref : ObjectRef)
  | certifiedExport (id : Digest32)

def ReadOnlyRef.encode : ReadOnlyRef → CborVal
  | .object r => fields [("kind", .text "object"), ("objectRef", r.encode)]
  | .certifiedExport id => fields [("kind", .text "certified-export"), ("certifiedExportId", .bytes id)]

inductive Direction where
  | mint | burn
  deriving BEq

structure ResourceDelta where
  entry : ResourceEntry
  direction : Direction
  authorizingCapRef : ObjectRef

def ResourceDelta.encode (d : ResourceDelta) := fields [
  ("resourceId", .bytes d.entry.resourceId), ("fungibleAmount", amountBytes d.entry.fungibleAmount),
  ("direction", .text (if d.direction == .mint then "mint" else "burn")),
  ("authorizingCapRef", d.authorizingCapRef.encode)]

inductive PredicateTarget where
  | input (index : Nat)
  | output (index : Nat)
  | resourceDelta (index : Nat)
  deriving BEq

def PredicateTarget.encode (t : PredicateTarget) :=
  let (k, i) := match t with
    | .input i => ("input", i)
    | .output i => ("output", i)
    | .resourceDelta i => ("resourceDelta", i)
  fields [("kind", .text k), ("index", .uint i)]

structure TargetedRedeemer where
  target : PredicateTarget
  redeemer : ByteArray
  fuelLimit : Nat

def TargetedRedeemer.encode (r : TargetedRedeemer) := fields [
  ("target", r.target.encode), ("redeemer", .bytes r.redeemer), ("fuelLimit", .uint r.fuelLimit)]

structure DeclaredBounds where
  maxFuel : Nat
  maxOutputs : Nat := 32
  maxDatumBytes : Nat := 4096
  validFromMs : Option Nat := none
  validUntilMs : Option Nat := none

def DeclaredBounds.encode (b : DeclaredBounds) := fields [
  ("maxFuel", .uint b.maxFuel), ("maxOutputs", .uint b.maxOutputs), ("maxDatumBytes", .uint b.maxDatumBytes),
  ("validFromMs", nullable .uint b.validFromMs), ("validUntilMs", nullable .uint b.validUntilMs)]

structure IntentBody where
  logId : Digest32
  domainId : String
  authorityCutMs : Nat
  requiredSigners : List PrincipalId
  consumedInputs : List ObjectRef
  readOnlyRefs : List ReadOnlyRef := []
  proposedOutputs : List ProposedObject
  resourceDeltas : List ResourceDelta := []
  redeemersByTarget : List TargetedRedeemer := []
  declaredBounds : DeclaredBounds
  commandId : Root := none

def encodeIntentBody (b : IntentBody) := fields [
  ("logId", .bytes b.logId), ("domainId", .text b.domainId), ("authorityCutMs", .uint b.authorityCutMs),
  ("requiredSigners", byteStrings b.requiredSigners), ("consumedInputs", .array (b.consumedInputs.map ObjectRef.encode)),
  ("readOnlyRefs", .array (b.readOnlyRefs.map ReadOnlyRef.encode)),
  ("proposedOutputs", .array (b.proposedOutputs.map ProposedObject.encode)),
  ("resourceDeltas", .array (b.resourceDeltas.map ResourceDelta.encode)),
  ("redeemersByTarget", .array (b.redeemersByTarget.map TargetedRedeemer.encode)),
  ("declaredBounds", b.declaredBounds.encode), ("commandId", nullable .bytes b.commandId)]

def txId (b : IntentBody) := prefixedCbor "chronolog-ledger/tx/v1" (encodeIntentBody b)
def sigPayload (logId : Digest32) (domainId : String) (tx : Digest32) :=
  prefixedHash "chronolog-ledger/tx-sig/v1" (logId ++ framedString domainId ++ tx)

def requestKey (b : IntentBody) : Result Root := do
  let some cmd := b.commandId | return none
  let signers ← encodeLedgerCbor (byteStrings b.requiredSigners)
  return some (prefixedHash "chronolog-ledger/request/v1" (b.logId ++ framedString b.domainId ++ signers ++ cmd))

structure TransitionIntent where
  body : IntentBody
  signatures : List ByteArray

structure BilateralAgreementCore where
  documentDigest : Digest32
  documentRef : Root
  buyer : PrincipalId
  seller : PrincipalId
  arbiter : Root
  targetLogId : Digest32
  targetDomainId : String
  authorityCutMs : Nat
  resourceId : ResourceId
  amount : U256
  deadlineMs : Nat

def encodeAgreementCore (a : BilateralAgreementCore) := fields [
  ("documentDigest", .bytes a.documentDigest), ("documentRef", nullable casRef a.documentRef),
  ("buyer", .bytes a.buyer), ("seller", .bytes a.seller), ("arbiter", nullable .bytes a.arbiter),
  ("targetLogId", .bytes a.targetLogId), ("targetDomainId", .text a.targetDomainId),
  ("authorityCutMs", .uint a.authorityCutMs), ("resourceId", .bytes a.resourceId),
  ("amount", amountBytes a.amount), ("deadlineMs", .uint a.deadlineMs)]

def agreementDigest (a : BilateralAgreementCore) :=
  prefixedCbor "chronolog-ledger/agreement/v1" (encodeAgreementCore a)

structure SignedBilateralAgreement where
  core : BilateralAgreementCore
  agreementDigest : Digest32
  buyerSig : ByteArray
  sellerSig : ByteArray

structure EscrowDatum where
  agreementDigest : Digest32
  buyer : PrincipalId
  seller : PrincipalId
  arbiter : Root
  resourceId : ResourceId
  amount : U256
  deadlineMs : Nat

def EscrowDatum.entries (d : EscrowDatum) : List (String × CborVal) := [
  ("agreementDigest", .bytes d.agreementDigest), ("buyer", .bytes d.buyer), ("seller", .bytes d.seller),
  ("arbiter", nullable (fun p => .array [.uint 1, .bytes p]) d.arbiter), ("resourceId", .bytes d.resourceId),
  ("amount", amountBytes d.amount), ("deadlineMs", .uint d.deadlineMs)]

def EscrowDatum.encode (d : EscrowDatum) := fields d.entries

def SignedBilateralAgreement.datum (a : SignedBilateralAgreement) : EscrowDatum :=
  let c := a.core
  ⟨a.agreementDigest, c.buyer, c.seller, c.arbiter, c.resourceId, c.amount, c.deadlineMs⟩

def SignedBilateralAgreement.view (a : SignedBilateralAgreement) :=
  fields (a.datum.entries ++ [("domainIdHash", .bytes (sha256 a.core.targetDomainId.toUTF8)),
    ("logId", .bytes a.core.targetLogId), ("signedByBuyer", .bool true), ("signedBySeller", .bool true)])

inductive EscrowRedeemer where
  | init | release (agreementSignedByBoth : Bool) | refund

def EscrowRedeemer.encode : EscrowRedeemer → CborVal
  | .init => .array [.text "Init", fields [("_unit", .bool true)]]
  | .refund => .array [.text "Refund", fields [("_unit", .bool true)]]
  | .release both => .array [.text "Release", fields [("agreementSignedByBoth", .bool both)]]

/-! The escrow datum and redeemer codecs. The kernel decodes them for the arbiter grant in
    `authorize`; the escrow interpreter decodes them for the CRL context. -/

def escrowDatumTy : CRL.Ty := .record [
  ("agreementDigest", .bytes32), ("amount", .u256), ("arbiter", .option .bytes32),
  ("buyer", .bytes32), ("deadlineMs", .u64), ("resourceId", .bytes32), ("seller", .bytes32)]

def escrowRedeemerTy : CRL.Ty := .variant [("Init", CRL.unitTy), ("Refund", CRL.unitTy),
  ("Release", .record [("agreementSignedByBoth", .bool)])]

def parseDatum (v : CborVal) : Option EscrowDatum := do
  guard (CRL.conforms escrowDatumTy v)
  let .bytes digest ← v.field? "agreementDigest" | none
  let .bytes buyer ← v.field? "buyer" | none
  let .bytes seller ← v.field? "seller" | none
  let .bytes res ← v.field? "resourceId" | none
  let .bytes amt ← v.field? "amount" | none
  let .uint deadline ← v.field? "deadlineMs" | none
  let arb := match v.field? "arbiter" with
    | some (.array [.uint 1, .bytes p]) => some p
    | _ => none
  return ⟨digest, buyer, seller, arb, res, ← bytesToU256 amt, deadline⟩

def parseAction (v : CborVal) : Option EscrowRedeemer := do
  guard (CRL.conforms escrowRedeemerTy v)
  match v with
  | .array [.text "Init", _] => return .init
  | .array [.text "Refund", _] => return .refund
  | .array [.text "Release", x] =>
    let some (.bool b) := x.field? "agreementSignedByBoth" | none
    return .release b
  | _ => none

/-- An effect intention a transition writes, read by `chronolog/effects`. It is not part of the
    ledger tables: the page log's topic state carries it beside the tables root. `slot` names it
    as the kernel's `EffectIntent.slot` does; `payload` is the kernel's JSON map of strings, as
    ledger CBOR (`Effects.lean` digests it). -/
structure EffectIntent where
  slot : String
  topic : String
  payload : CborVal

structure ResourceDescriptor where
  resourceId : ResourceId
  originLogId : Digest32
  originDomainId : String
  issuerPrincipalId : PrincipalId
  salt : Digest32
  metadataDigest : Digest32
  displayDecimals : Nat := 0
  fixedGenesis : Bool := true
  maxSupply : Option U256 := none
  policyPredicateRef : Root := none

def ResourceDescriptor.encode (r : ResourceDescriptor) := fields [
  ("resourceId", .bytes r.resourceId), ("kind", .text "fungible"), ("originLogId", .bytes r.originLogId),
  ("originDomainId", .text r.originDomainId), ("issuerPrincipalId", .bytes r.issuerPrincipalId),
  ("salt", .bytes r.salt), ("displayDecimals", .uint r.displayDecimals),
  ("supplyPolicy", .text (if r.fixedGenesis then "fixed-genesis" else if r.maxSupply.isSome then "capped"
    else "capability-controlled")), ("maxSupply", nullable amountBytes r.maxSupply),
  ("policyPredicateRef", nullable casRef r.policyPredicateRef), ("metadataDigest", .bytes r.metadataDigest)]

structure SupplyRecord where
  resourceId : ResourceId
  totalMinted : U256
  totalBurned : U256
  circulating : U256

def SupplyRecord.encode (s : SupplyRecord) := fields [
  ("resourceId", .bytes s.resourceId), ("totalMinted", amountBytes s.totalMinted),
  ("totalBurned", amountBytes s.totalBurned), ("circulating", amountBytes s.circulating)]

/-- `requests` and `receipts` map a request key and a txId to the receipt bytes
    `{txId, outcomeDigest}`. -/
structure LedgerState where
  objects : List VersionedObject
  consumed : List (ObjectRef × ByteArray) := []
  definitions : List ResourceDescriptor
  supply : List SupplyRecord
  intentions : List EffectIntent := []
  requests : Table := []
  receipts : Table := []

/-- The ledger tables as entries of the one prolly tree (`Prolly.entry`). The kernel's seventh
    table, `consumed-exports`, is absent only because Lean models no export consumption: no
    transition here redeems a certified export, so that table is always empty. -/
def tableEntries (s : LedgerState) : Result (List (ByteArray × ByteArray)) := do
  let encoded := fun (table : String) {α : Type} (xs : List α) (key : α → ByteArray) (value : α → CborVal) =>
    xs.mapM fun x => do return Prolly.entry table (key x) (← encodeLedgerCbor (value x))
  let objects ← encoded "objects" s.objects (·.ref.objectId) VersionedObject.encode
  let consumed ← s.consumed.mapM fun (r, v) => do
    return Prolly.entry "consumed" (← encodeLedgerCbor (.array [.bytes r.objectId, .uint r.version])) v
  let definitions ← encoded "definitions" s.definitions (·.resourceId) ResourceDescriptor.encode
  let supply ← encoded "supply" s.supply (·.resourceId) SupplyRecord.encode
  let requests := s.requests.map fun (k, v) => Prolly.entry "requests" k v
  let receipts := s.receipts.map fun (k, v) => Prolly.entry "receipts" k v
  return objects ++ consumed ++ definitions ++ supply ++ requests ++ receipts

/-- The ledger's state commitment, `domainStateRoot` everywhere: the root of its tables' tree. -/
def tablesRoot (s : LedgerState) : Result Digest32 := do Prolly.root (← tableEntries s)

structure BatchContext where
  logId : Digest32
  domainId : String
  factId : Digest32
  effectiveTimeMs : Nat
  authority : AuthorityLink
  remainingFuel : Nat
  keys : Table
  verify : VerifySignature
  revoked : List Digest32 := []
  agreements : List (ObjectRef × SignedBilateralAgreement) := []
  caps : Table := []
  exports : List (Digest32 × CborVal) := []

def BatchContext.verifyFor (c : BatchContext) (p msg sig : ByteArray) : Bool :=
  match c.keys.lookup p with
  | none => false
  | some key => key.size == 1952 && principalId key == p && sig.size == 3309 && c.verify key msg sig

def verifyAgreement (c : BatchContext) (a : SignedBilateralAgreement) : Result Unit := do
  let h ← agreementDigest a.core
  unless a.agreementDigest == h && a.core.targetLogId == c.logId && a.core.targetDomainId == c.domainId &&
      a.core.authorityCutMs == c.authority.authorityCutMs &&
      c.verifyFor a.core.buyer h a.buyerSig && c.verifyFor a.core.seller h a.sellerSig do
    throw "escrow:agreement_unverified"

def outputRefs (b : IntentBody) (id : Digest32) : Result (List ObjectRef) := do
  b.proposedOutputs.zipIdx.mapM fun (o, j) => do
    match o.identity with
    | .fresh => return ⟨freshObjectId id j, 0⟩
    | .successor i =>
      let some r := b.consumedInputs[i]? | throw "intent:malformed_inputs"
      return ⟨r.objectId, r.version + 1⟩

private def resolveRefs (refs : List ObjectRef) : Nat → CborVal → Result CborVal
  | 0, _ => .error "codec:invalid_cbor"
  | d+1, v => do
    match v with
    | .map xs =>
      if let some (.text "outputOrdinal") := v.field? "kind" then
        let some (.uint i) := v.field? "index" | throw "intent:malformed_inputs"
        let some r := refs[i]? | throw "intent:malformed_inputs"
        unless xs.length == 2 do throw "intent:malformed_inputs"
        return fields [("kind", .text "existing"), ("objectRef", r.encode)]
      return .map (← xs.mapM fun (k, x) => do return (← resolveRefs refs d k, ← resolveRefs refs d x))
    | .array xs => return .array (← xs.mapM (resolveRefs refs d))
    | other => return other

def materialize (b : IntentBody) (id : Digest32) : Result (List VersionedObject) := do
  let refs ← outputRefs b id
  (refs.zip b.proposedOutputs).mapM fun (r, o) => do
    let v ← decodeLedgerCbor o.datum
    let datum ← encodeLedgerCbor (← resolveRefs refs 33 v)
    return {
      ref := r
      domainId := b.domainId
      ownership := o.ownership
      resources := o.resources
      datum
      capability := o.capability
      originLogId := b.logId
      originDomainId := b.domainId
      createdTxId := id
    }

structure Prepared where
  id : Digest32
  outputs : List VersionedObject
  request : Root

/-- Identifier sizes, strict signer and input order, and one signature per signer. -/
def intentWellFormed (c : BatchContext) (tx : TransitionIntent) : Bool :=
  let b := tx.body
  b.logId == c.logId && b.logId.size == 32 && b.domainId == c.domainId &&
    b.commandId.all (·.size == 32) && b.requiredSigners.all (·.size == 32) &&
    b.consumedInputs.all (·.objectId.size == 32) && strictlySorted bytesLT b.requiredSigners &&
    strictlySorted (fun (a z : ObjectRef) => if a.objectId == z.objectId then a.version < z.version
      else bytesLT a.objectId z.objectId) b.consumedInputs &&
    b.requiredSigners.length == tx.signatures.length

/-- The txId a receipt `{txId, outcomeDigest}` names. -/
def receiptTxId (receipt : ByteArray) : Option ByteArray :=
  match decodeLedgerCbor receipt with
  | .ok v => match v.field? "txId" with
    | some (.bytes t) => some t
    | _ => none
  | .error _ => none

def precheck (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) : Result Prepared := do
  let b := tx.body
  let lim := b.declaredBounds
  let .ok id := txId b | throw "codec:invalid_cbor"
  for o in b.proposedOutputs do
    let .ok _ := decodeLedgerCbor o.datum | throw "codec:invalid_cbor"
    unless o.ownership.validFor b.domainId do throw "intent:malformed_inputs"
    if o.capability.any (·.delegationDepth != 0) then throw "capability:delegation_deferred"
  for r in b.redeemersByTarget do
    if let .error _ := decodeLedgerCbor r.redeemer then throw "codec:invalid_cbor"
  if lim.validFromMs.any (· > c.effectiveTimeMs) || lim.validUntilMs.any (· < c.effectiveTimeMs) then
    throw "bounds:invalid_window"
  if b.proposedOutputs.length > min 32 lim.maxOutputs || lim.maxOutputs >= 65536 ||
      lim.maxDatumBytes >= 2^32 || b.consumedInputs.length > 32 || b.readOnlyRefs.length > 32 ||
      b.resourceDeltas.length > 16 || b.requiredSigners.length > 16 || lim.maxFuel > c.remainingFuel ||
      (b.redeemersByTarget.map (·.fuelLimit)).sum > lim.maxFuel ||
      b.proposedOutputs.any (fun o => o.datum.size > min 4096 lim.maxDatumBytes || o.resources.length > 16)
    then throw "bounds:exceeded"
  unless intentWellFormed c tx do throw "intent:malformed_inputs"
  let outputs ← materialize b id
  let ids := outputs.map (·.ref.objectId)
  if ids.eraseDups.length != ids.length then throw "intent:malformed_inputs"
  if outputs.any (fun o => o.datum.size > min 4096 lim.maxDatumBytes) then throw "bounds:exceeded"
  let request ← requestKey b
  if let some k := request then
    if let some prior := s.requests.lookup k then
      if receiptTxId prior == some id then throw "intent:duplicate_already_committed"
      throw "intent:command_id_conflict"
  return ⟨id, outputs, request⟩

def alreadyConsumed (s : LedgerState) (b : IntentBody) : Bool :=
  b.consumedInputs.any fun r => (s.consumed.map Prod.fst).contains r

structure Frozen where
  batch : BatchContext
  body : IntentBody
  prep : Prepared
  inputs : List VersionedObject
  refs : List VersionedObject

def loadObjects (c : BatchContext) (s : LedgerState) (b : IntentBody) (prep : Prepared) : Result Frozen := do
  let lookup := fun r => s.objects.find? (fun o => o.ref == r && o.domainId == b.domainId)
  let inputs ← b.consumedInputs.mapM fun r => do
    let some o := lookup r | throw "object:not_found"
    return o
  let mut refs : List VersionedObject := []
  for ref in b.readOnlyRefs do
    match ref with
    | .certifiedExport id =>
      unless (c.exports.lookup id).isSome do throw "export:invalid_ref"
    | .object r =>
      let some o := lookup r | throw "object:not_found"
      if b.consumedInputs.contains r then throw "intent:malformed_inputs"
      refs := o :: refs
  if inputs.any (·.ownership == .immutable) then throw "object:immutable_consumed"
  for obj in inputs ++ refs do
    unless obj.ownership.validFor b.domainId do throw "profile:unsupported_feature"
    if obj.capability.any (·.delegationDepth != 0) then throw "capability:delegation_deferred"
    if obj.resources.length > 16 || obj.datum.size > 4096 then throw "bounds:exceeded"
  for o in prep.outputs do
    if o.ref.version >= 2^64 then throw "object:version_overflow"
    if s.objects.any (fun x => x.ref.objectId == o.ref.objectId && !b.consumedInputs.contains x.ref) ||
        (s.consumed.map Prod.fst).contains o.ref then throw "object:identity_conflict"
    if o.ref.version == 0 && s.consumed.any (fun p => p.1.objectId == o.ref.objectId) then
      throw "object:identity_conflict"
  return ⟨c, b, prep, inputs, refs.reverse⟩

def sumFor (r : ResourceId) : List ResourceEntry → Nat
  | [] => 0
  | e :: es => (if e.resourceId = r then e.fungibleAmount.val else 0) + sumFor r es

structure Flows where
  consumed : List ResourceEntry
  created : List ResourceEntry
  mints : List ResourceEntry
  burns : List ResourceEntry

def flows (f : Frozen) : Flows :=
  let deltas := fun dir => (f.body.resourceDeltas.filter (·.direction == dir)).map (·.entry)
  ⟨f.inputs.flatMap (·.resources), f.prep.outputs.flatMap (·.resources), deltas .mint, deltas .burn⟩

def Flows.ids (f : Flows) :=
  (((f.consumed ++ f.created) ++ f.mints) ++ f.burns).map (·.resourceId)

def Flows.left (f : Flows) (r : ResourceId) := sumFor r f.consumed + sumFor r f.mints
def Flows.right (f : Flows) (r : ResourceId) := sumFor r f.created + sumFor r f.burns

def universalConservation (f : Flows) : Bool :=
  f.ids.all fun r => decide (f.left r = f.right r ∧ f.left r < 2^256)

private def updateSupply (s : LedgerState) (f : Frozen) : Result (List SupplyRecord) := do
  let a := flows f
  for o in f.inputs ++ f.prep.outputs do
    let ids := o.resources.map (·.resourceId)
    if o.resources.any (·.fungibleAmount.val == 0) then throw "conservation:zero_dust"
    if ids.eraseDups.length != ids.length then throw "conservation:duplicate_resource"
    unless strictlySorted bytesLT ids do throw "conservation:unsorted_resources"
  if f.body.resourceDeltas.any (·.entry.fungibleAmount.val == 0) then throw "conservation:zero_dust"
  for r in a.ids do
    unless r.size == 32 && s.definitions.any (·.resourceId == r) && s.supply.any (·.resourceId == r) do
      throw "conservation:unknown_resource"
    if a.left r >= 2^256 || a.right r >= 2^256 then throw "conservation:u256_overflow"
  s.supply.mapM fun old => do
    let r := old.resourceId
    let some desc := s.definitions.find? (·.resourceId == r) | throw "conservation:unknown_resource"
    let mint := sumFor r a.mints
    let burn := sumFor r a.burns
    if desc.fixedGenesis && mint + burn > 0 then throw "conservation:cap_exceeded"
    let some m := checkedU256 (old.totalMinted.val + mint) | throw "conservation:u256_overflow"
    let some b := checkedU256 (old.totalBurned.val + burn) | throw "conservation:u256_overflow"
    let some total := subU256 m b | throw "conservation:fungible_mismatch"
    if desc.maxSupply.any (· < total) then throw "conservation:cap_exceeded"
    return ⟨r, m, b, total⟩


/-- The capability object is `ownedByPrincipal` by a required signer. -/
private def heldBy (f : Frozen) (o : VersionedObject) : Bool :=
  match o.ownership with
  | .ownedByPrincipal who => f.body.requiredSigners.contains who
  | _ => false

/-- A SpendCap that authorizes spending `resource` of `owner`'s input (Spec 03 §1.4): held, granted
    by the owner, naming the resource, and, with `allowedRecipients`, no delta names the resource
    and every output carrying it goes to an allowed principal. -/
private def spendScope (f : Frozen) (owner : PrincipalId) (resource : ResourceId)
    (x : VersionedObject × CapabilityPayload) : Bool :=
  heldBy f x.1 && match x.2.spec with
  | .spend grantor ids recipients =>
    grantor == owner && ids.contains resource &&
      recipients.all (fun rs => !f.body.resourceDeltas.any (·.entry.resourceId == resource) &&
        f.prep.outputs.all fun out => !out.resources.any (·.resourceId == resource) ||
          match out.ownership with
          | .ownedByPrincipal who => rs.contains who
          | _ => false)
  | _ => false

/-- One exercise of a capability (Spec 03 §1.5), in the kernel's order: held
    (`capability:scope_violation`), expired, stale, revoked, a zero amount, then the aggregate rule
    over the cap's uses so far. Returns the uses with this one added. -/
private def exercise (f : Frozen) (uses : List (Digest32 × Nat)) (o : VersionedObject)
    (cap : CapabilityPayload) (amount : Nat) : Result (List (Digest32 × Nat)) := do
  let c := f.batch
  let cut := f.body.authorityCutMs
  unless heldBy f o do throw "capability:scope_violation"
  if cap.validFromMs.any (· > c.effectiveTimeMs) || cap.expiresAtMs.any (· < c.effectiveTimeMs) ||
      cap.expiresAtAuthorityCutMs.any (· < cut) then throw "capability:expired"
  if cut < cap.minAuthorityCutMs || cap.authorityLogId != c.logId then throw "capability:stale_authority"
  if c.revoked.contains cap.revocationKey then throw "capability:revoked"
  if amount == 0 then throw "capability:zero_amount"
  let used := ((uses.filter (·.1 == cap.capId)).map Prod.snd).sum + amount
  if used >= 2^256 then throw "conservation:u256_overflow"
  if let some (remaining, limit) := cap.quantitativeCap then
    if !f.body.consumedInputs.contains o.ref then throw "capability:missing_consumed_cap"
    if used > remaining.val || used > limit.val then throw "capability:quantitative_exceeded"
  return (cap.capId, amount) :: uses

def arbiterTag : ByteArray := "scope:arbiter".toUTF8

/-- A scoped ReleaseCap can establish the arbiter capability for one escrow Release. It cannot
    supply the arbiter's signature or the bilateral agreement. The upgrade applies when the
    only input is predicate-guarded and its input-0 redeemer decodes as `Release`; the datum
    names an arbiter who signs while the buyer does not, and the batch does not already grant
    `(arbiter, "scope:arbiter")`. The grant is the first ReleaseCap in input-then-reference order
    owned by the arbiter whose target and agreement bindings are absent or match. It returns
    the granting cap, the arbiter, and the amount exercised against the cap. -/
def arbiterGrant (f : Frozen) (caps : List (VersionedObject × CapabilityPayload)) :
    Result (Option (CapabilityPayload × PrincipalId × Nat)) := do
  let b := f.body
  let [escrow] := f.inputs | return none
  match escrow.ownership with
  | .ownedByPredicate .. | .sharedByPredicate .. => pure ()
  | _ => return none
  let some r := b.redeemersByTarget.find? (·.target == .input 0) | return none
  let some action := (decodeLedgerCbor r.redeemer).toOption.bind parseAction
    | throw "predicate:bad_redeemer"
  let .release _ := action | return none
  let some d := (decodeLedgerCbor escrow.datum).toOption.bind parseDatum | throw "predicate:bad_datum"
  let some arb := d.arbiter | return none
  unless b.requiredSigners.contains arb && !b.requiredSigners.contains d.buyer &&
      !f.batch.caps.contains (arb, arbiterTag) do return none
  let grant := caps.find? fun (o, cap) => match cap.spec with
    | .release target agreement => o.ownership == .ownedByPrincipal arb &&
        target.all (· == escrow.ref.objectId) && agreement.all (· == d.agreementDigest)
    | _ => false
  return grant.map fun (_, cap) => (cap, arb, d.amount.val)

/-- Returns every capability use `(capId, amount)` and the extra `(principal, tag)` caps the
    transition's predicates see. -/
private def authorize (f : Frozen) (sigs : List ByteArray) :
    Result (List (Digest32 × Nat) × Table) := do
  let c := f.batch
  let b := f.body
  if b.authorityCutMs != c.authority.authorityCutMs then throw "auth:authority_cut_mismatch"
  unless b.requiredSigners.all (fun p => (c.keys.lookup p).isSome) do throw "auth:unknown_principal"
  let msg := sigPayload c.logId c.domainId f.prep.id
  unless (b.requiredSigners.zip sigs).all (fun (p, sig) => c.verifyFor p msg sig) do
    throw "auth:invalid_signature"
  for o in f.refs do
    if let some a := c.agreements.lookup o.ref then
      verifyAgreement c a
      unless o.ownership == .immutable && o.datum == (← encodeLedgerCbor a.view) do
        throw "escrow:agreement_unverified"
  let caps := (f.inputs ++ f.refs).filterMap fun o => o.capability.map (fun cap => (o, cap))
  let ids := caps.map (·.2.capId)
  if ids.eraseDups.length != ids.length then throw "capability:scope_violation"
  -- Every use is exercised as it is met, as the kernel does: each resource of an owner's input
  -- spent through a SpendCap, then each delta, then the arbiter grant.
  let mut uses : List (Digest32 × Nat) := []
  for o in f.inputs do
    if let .ownedByPrincipal owner := o.ownership then
      if !b.requiredSigners.contains owner then
        if o.resources.isEmpty || o.capability.isSome then throw "auth:missing_owner_signature"
        for e in o.resources do
          let some (capObj, cap) := caps.find? (spendScope f owner e.resourceId)
            | throw "auth:missing_owner_signature"
          uses ← exercise f uses capObj cap e.fungibleAmount.val
  for d in b.resourceDeltas do
    let some (capObj, cap) := caps.find? (fun x => x.1.ref == d.authorizingCapRef)
      | throw "capability:scope_violation"
    let valid := match d.direction, cap.spec with
      | .mint, .mint rs | .burn, .burn rs => rs.contains d.entry.resourceId
      | _, _ => false
    unless valid do throw "capability:scope_violation"
    uses ← exercise f uses capObj cap d.entry.fungibleAmount.val
  -- Authorization precedes the upgrade's redeemer and datum decode.
  let grant ← arbiterGrant f caps
  if let some (cap, _, amount) := grant then
    let some (capObj, _) := caps.find? (·.2.capId == cap.capId) | throw "capability:scope_violation"
    uses ← exercise f uses capObj cap amount
  return (uses, (grant.map fun (_, arb, _) => (arb, arbiterTag)).toList)

structure CheckedTransition where
  frozen : Frozen
  supply : List SupplyRecord
  /-- Every capability use `(capId, amount)` authorization exercised. -/
  uses : List (Digest32 × Nat) := []
  /-- Caps established during authorization (the arbiter grant), appended to the batch caps. -/
  grantedCaps : Table := []

/-- The frozen view the predicates run on: the batch caps extended by the granted caps. -/
def CheckedTransition.invocation (t : CheckedTransition) : Frozen :=
  { t.frozen with batch := { t.frozen.batch with caps := t.frozen.batch.caps ++ t.grantedCaps } }

def prepareTransition (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) (p : Prepared) :
    Result CheckedTransition := do
  let f ← loadObjects c s tx.body p
  let (uses, granted) ← authorize f tx.signatures
  let supply ← updateSupply s f
  return ⟨f, supply, uses, granted⟩

def requiredPredicates (s : LedgerState) (f : Frozen) : List (PredicateTarget × Digest32) :=
  let ins := f.inputs.zipIdx.filterMap fun (o, i) => match o.ownership with
    | .ownedByPredicate r _ _ | .sharedByPredicate _ r _ => some (PredicateTarget.input i, r)
    | _ => none
  let outs := f.prep.outputs.zipIdx.filterMap fun (o, i) => match o.ownership with
    | .ownedByPredicate r _ true | .sharedByPredicate _ r _ => some (PredicateTarget.output i, r)
    | _ => none
  let ds := f.body.resourceDeltas.zipIdx.filterMap fun (d, i) => do
    let desc ← s.definitions.find? (·.resourceId == d.entry.resourceId)
    let ref ← desc.policyPredicateRef
    return (PredicateTarget.resourceDelta i, ref)
  ins ++ outs ++ ds

structure Payout where
  kind : String
  escrowObjectId : ObjectId
  beneficiary : PrincipalId
  datum : EscrowDatum

structure PredicateDecision where
  steps : Nat
  result : Result (Option Payout)

abbrev PredicateInterpreter := Frozen → Digest32 → TargetedRedeemer → PredicateDecision

def checkTargets (required : List (PredicateTarget × Digest32)) (rs : List TargetedRedeemer) :
    Result Unit := do
  let targets := rs.map (·.target)
  let wanted := required.map Prod.fst
  if wanted.any (fun t => !targets.contains t) then throw "predicate:missing_redeemer"
  if targets.eraseDups.length != targets.length then throw "predicate:duplicate_redeemer"
  if targets != wanted then throw "predicate:unexpected_redeemer"

private def makeEffect (f : Frozen) (p : Payout) : Result EffectIntent := do
  let some escrow := f.inputs.find? (·.ref.objectId == p.escrowObjectId) | throw "escrow:missing_input"
  let hex := Prolly.lowerHex
  let payload := fields [("kind", .text p.kind), ("txId", .text (hex f.prep.id)),
    ("escrowObjectId", .text (hex p.escrowObjectId)), ("agreementDigest", .text (hex p.datum.agreementDigest)),
    ("beneficiary", .text (hex p.beneficiary)), ("resourceId", .text (hex p.datum.resourceId)),
    ("amount", .text (toString p.datum.amount.val))]
  return ⟨"escrow:" ++ hex p.escrowObjectId ++ ":" ++ toString escrow.ref.version, p.kind, payload⟩

/-- The receipt `{txId, outcomeDigest}`, with `outcomeDigest = sha256 (CBOR ["accepted", txId])`. -/
def receiptBytes (id : Digest32) : Result ByteArray := do
  let outcome ← encodeLedgerCbor (.array [.text "accepted", .bytes id])
  encodeLedgerCbor (fields [("txId", .bytes id), ("outcomeDigest", .bytes (sha256 outcome))])

def commit (s : LedgerState) (t : CheckedTransition) (effects : List Payout) : Result LedgerState := do
  let f := t.frozen
  let c := f.batch
  let marker ← encodeLedgerCbor (fields [("txId", .bytes f.prep.id), ("factId", .bytes c.factId),
    ("authorTimeMs", .uint c.effectiveTimeMs)])
  let intentions ← effects.mapM (makeEffect f)
  let receipt ← receiptBytes f.prep.id
  -- A request key commits the request and its receipt, so a retry is recognised.
  let (requests, receipts) := match f.prep.request with
    | some k => ((k, receipt) :: s.requests, (f.prep.id, receipt) :: s.receipts)
    | none => (s.requests, s.receipts)
  let kept := s.objects.filter fun o => !f.body.consumedInputs.contains o.ref
  return { s with
    objects := f.prep.outputs ++ kept
    supply := t.supply
    requests
    consumed := (f.body.consumedInputs.map (fun r => (r, marker))) ++ s.consumed
    receipts
    intentions := intentions ++ s.intentions
  }

inductive TransitionResult where
  | accepted (state : LedgerState) (accounting : Flows) (fuel : Nat)
  | rejected (state : LedgerState) (code : String) (fuel : Nat)

def TransitionResult.state : TransitionResult → LedgerState
  | .accepted s _ _ | .rejected s _ _ => s

def TransitionResult.fuel : TransitionResult → Nat
  | .accepted _ _ n | .rejected _ _ n => n

def TransitionResult.code : TransitionResult → String
  | .accepted .. => "accepted"
  | .rejected _ msg _ => msg

/-- Run the required predicates in target order. Each invocation is charged at most its
    own fuel limit; the first failure stops the loop and fixes the charged fuel. -/
def runPredicates (run : PredicateInterpreter) (f : Frozen) :
    Nat → List Payout → List ((PredicateTarget × Digest32) × TargetedRedeemer) → Nat × Result (List Payout)
  | used, effects, [] => (used, .ok effects.reverse)
  | used, effects, ((_, ref), r) :: rest =>
    let decision := run f ref r
    let used := used + min decision.steps r.fuelLimit
    if decision.steps > r.fuelLimit then (used, .error "predicate:fuel_exhausted")
    else match decision.result with
    | .error msg => (used, .error msg)
    | .ok none => runPredicates run f used effects rest
    | .ok (some p) => runPredicates run f used (p :: effects) rest

def finishTransition (run : PredicateInterpreter) (s : LedgerState) (t : CheckedTransition) :
    Nat × Result LedgerState :=
  let f := t.frozen
  let required := requiredPredicates s f
  match checkTargets required f.body.redeemersByTarget with
  | .error e => (0, .error e)
  | .ok () =>
    match runPredicates run t.invocation 0 [] (required.zip f.body.redeemersByTarget) with
    | (n, .error e) => (n, .error e)
    | (n, .ok effects) => (n, commit s t effects)

/-- Stage 4's last check (Spec 03 §1.5 aggregate rule, after fungible conservation): an output may
    carry a capability only as the successor of a consumed capability input with the same `capId`,
    `spec`, temporal bound and revocation anchor. An uncapped parent's successor stays uncapped; a
    capped parent's has `0 < remaining`, `maxPerTx` at most the parent's, and `remaining` plus the
    transition's uses at most the parent's `remaining`. A consumed capability without a successor
    retires. -/
def checkCapabilityOutputs (t : CheckedTransition) : Result Unit := do
  let f := t.frozen
  for o in f.body.proposedOutputs do
    let some c := o.capability | continue
    let parent := match o.identity with
      | .successor i => (f.inputs[i]?).bind (·.capability)
      | .fresh => none
    let some p := parent | throw "conservation:capability_mismatch"
    unless p.capId == c.capId && p.spec == c.spec && p.validFromMs == c.validFromMs &&
        p.expiresAtMs == c.expiresAtMs && p.expiresAtAuthorityCutMs == c.expiresAtAuthorityCutMs &&
        p.authorityLogId == c.authorityLogId && p.revocationKey == c.revocationKey &&
        p.minAuthorityCutMs == c.minAuthorityCutMs do throw "conservation:capability_mismatch"
    match p.quantitativeCap, c.quantitativeCap with
    | none, none => pure ()
    | some (remaining, limit), some (left, perTx) =>
      let used := ((t.uses.filter (·.1 == p.capId)).map Prod.snd).sum
      unless left.val > 0 && perTx.val ≤ limit.val do throw "conservation:capability_mismatch"
      if left.val + used >= 2^256 then throw "conservation:u256_overflow"
      unless left.val + used ≤ remaining.val do throw "conservation:capability_mismatch"
    | _, _ => throw "conservation:capability_mismatch"

/-- Stages 1–5 never publish writes. Only the successful stage 6 result replaces the state. -/
def transition (run : PredicateInterpreter) (c : BatchContext) (s : LedgerState)
    (tx : TransitionIntent) : TransitionResult :=
  match precheck c s tx with
  | .error e => .rejected s e 0
  | .ok p =>
    if alreadyConsumed s tx.body then .rejected s "object:already_consumed" 0
    else match prepareTransition c s tx p with
    | .error e => .rejected s e 0
    | .ok t =>
      if universalConservation (flows t.frozen) then
        match checkCapabilityOutputs t with
        | .error e => .rejected s e 0
        | .ok () =>
          match finishTransition run s t with
          | (n, .error e) => .rejected s e n
          | (n, .ok next) => .accepted next (flows t.frozen) n
      else .rejected s "conservation:fungible_mismatch" 0

end ChronologLedger
