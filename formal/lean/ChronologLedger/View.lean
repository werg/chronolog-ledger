import ChronologLedger.Accounts
import ChronologLedger.CrlCodec
import ChronologLedger.Imports

/-!
# What a predicate sees of a transition (Spec 04, `view.ts`)

Everything the kernel has checked, nothing it has not.
-/

namespace ChronologLedger

open CRL

structure CheckedTx where
  body : IntentBody
  txId : Digest32
  effectiveTimeMs : Nat
  loaded : Loaded
  statements : List (Digest32 × StatementCore)
  /-- Objects of other ledgers, each under its `importId`. -/
  imports : List (Digest32 × ObjectImport)
  acts : List Act
  /-- Balances before the transition. -/
  accounts : Accounts
  /-- Roles the log's authority grants: `(principal, tag)`. -/
  caps : Table

def unitVal : Val := fields [("_unit", .bool true)]
def hashText (s : String) : Digest32 := sha256 s.toUTF8
def optVal {α : Type} (f : α → Val) (x : Option α) : Val := (x.map fun a => someVal (f a)).getD .null

def entryView (e : ResourceEntry) : Val := fields [
  ("amount", amountBytes e.quantity), ("resourceId", .bytes e.resourceId), ("units", byteStrings e.unitIds)]

def ownershipView : OwnershipGuard → Val
  | .immutable => variantVal "Immutable" unitVal
  | .ownedByPrincipal p => variantVal "OwnedByPrincipal" (.bytes p)
  | .ownedByPredicate r d check => variantVal "OwnedByPredicate" (fields [
      ("checkOnInit", .bool check), ("paramsDigest", .bytes d), ("predicateRef", .bytes r)])
  | .sharedByPredicate dom r d => variantVal "SharedByPredicate" (fields [
      ("domainIdHash", .bytes (hashText dom)), ("paramsDigest", .bytes d), ("predicateRef", .bytes r)])

def objectView (o : VersionedObject) : Val := fields [
  ("datumBytes", .bytes o.datum), ("datumHash", .bytes (sha256 o.datum)), ("hasCapability", .bool o.capability.isSome),
  ("objectId", .bytes o.ref.objectId), ("ownership", ownershipView o.ownership),
  ("provenance", fields [("createdTxId", .bytes o.createdTxId), ("originDomainIdHash", .bytes (hashText o.originDomainId)),
    ("originLogId", .bytes o.originLogId)]),
  ("resources", .array (o.resources.map entryView)), ("version", .uint o.ref.version)]

/-- A payment into an account looks like a fresh object. -/
def identityView : ProposedIdentity → Val
  | .fresh | .account => variantVal "Fresh" unitVal
  | .successor i => variantVal "Successor" (.uint i)

def outputView (o : VersionedObject) (p : ProposedObject) : Val := fields [
  ("allocatedTo", optVal .uint p.allocatedTo),
  ("datumBytes", .bytes o.datum), ("datumHash", .bytes (sha256 o.datum)), ("hasCapability", .bool o.capability.isSome),
  ("identity", identityView p.identity), ("objectId", .bytes o.ref.objectId), ("ownership", ownershipView o.ownership),
  ("resources", .array (o.resources.map entryView)), ("version", .uint o.ref.version)]

def deltaView (d : ResourceDelta) : Val := fields [
  ("authorizingCapObjectId", optVal (fun r : ObjectRef => .bytes r.objectId) d.authorizingCapRef),
  ("direction", variantVal (if d.mint then "Mint" else "Burn") unitVal), ("entry", entryView d.entry)]

def targetView : PredicateTarget → Val
  | .input i => variantVal "Input" (.uint i)
  | .output i => variantVal "OutputInit" (.uint i)
  | .resourceDelta i => variantVal "ResourceDelta" (.uint i)

def statementView (s : Digest32 × StatementCore) : Val := fields [
  ("digest", .bytes s.1), ("payload", .bytes s.2.payload), ("signers", byteStrings s.2.signers), ("typeId", .bytes s.2.typeId)]

def actView (a : Act) : Val := fields [
  ("amount", amountBytes a.amount.val), ("boundDigest", optVal .bytes a.boundDigest), ("grantor", .bytes a.grantor),
  ("holder", optVal .bytes a.holder), ("scope", .bytes a.scope.toUTF8), ("target", targetView a.target),
  ("targetObjectId", optVal .bytes a.targetObjectId)]

def withdrawalView (t : CheckedTx) (w : Withdrawal) : Val := fields [
  ("amount", amountBytes w.amount.val), ("balance", amountBytes (balanceOf t.accounts w.account)),
  ("input", optVal .uint (owningInput t.loaded w.principalId)), ("owner", .bytes w.principalId), ("resourceId", .bytes w.resourceId)]

/-- An object of another ledger, under the id of its import. -/
def importView (x : Digest32 × ObjectImport) : Val :=
  let o := x.2.object
  let a := x.2.attestation
  fields [
  ("datumBytes", .bytes o.datum), ("datumHash", .bytes (sha256 o.datum)), ("hasCapability", .bool o.capability.isSome),
  ("importId", .bytes x.1), ("objectId", .bytes o.ref.objectId), ("ownership", ownershipView o.ownership),
  ("resources", .array (o.resources.map entryView)), ("sourceDomainIdHash", .bytes (hashText a.domainId)),
  ("sourceLogId", .bytes a.logId), ("throughMs", .uint a.executedThroughMs), ("version", .uint o.ref.version)]

/-- A datum or redeemer as a value of the program's type, or a refusal. -/
def typedDatum (t : Ty) (raw : ByteArray) (code : String) : Result Val := do
  let v ← recode code (decodeLedgerCbor raw)
  require (raw.size ≤ 4096 ∧ conforms t v = true) code
  return v

/-- The datum a target's predicate judges: its object's, or the unit for a supply change. -/
def targetDatum (t : CheckedTx) : PredicateTarget → Result ByteArray
  | .input i => match t.loaded.inputs[i]? with
    | some o => .ok o.datum
    | none => .error "predicate:bad_datum"
  | .output i => match t.loaded.outputs[i]? with
    | some o => .ok o.datum
    | none => .error "predicate:bad_datum"
  | .resourceDelta _ => encodeLedgerCbor unitVal

/-- The context one predicate invocation runs on; `ref` is the digest of `p`. -/
def predicateContext (t : CheckedTx) (target : PredicateTarget) (p : Program) (ref : Digest32) (redeemer : ByteArray) :
    Result TransitionContext := do
  let datum ← targetDatum t target
  let targetDatumVal ← typedDatum p.datumTy datum "predicate:bad_datum"
  let redeemerVal ← typedDatum p.redeemerTy redeemer "predicate:bad_redeemer"
  let plan ← planId t.body
  let c : TransitionContext := {
    target := targetView target, redeemerVal, targetDatumVal, logId := t.body.logId, domainIdHash := hashText t.body.domainId,
    txId := t.txId, planId := plan, programRef := ref, authorityCutMs := t.body.authorityCutMs, effectiveTimeMs := t.effectiveTimeMs,
    inputs := t.loaded.inputs.map objectView, refInputs := t.loaded.refs.map objectView,
    outputs := (t.loaded.outputs.zip t.body.proposedOutputs).map fun (o, q) => outputView o q,
    resourceDeltas := t.body.resourceDeltas.map deltaView, signers := t.body.requiredSigners, caps := t.caps, imports := t.imports.map importView,
    statements := t.statements.map statementView, acts := t.acts.map actView,
    withdrawals := t.body.withdrawals.map (withdrawalView t) }
  require (checkContext p c = true) "bounds:exceeded"
  return c

end ChronologLedger
