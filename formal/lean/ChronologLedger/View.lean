import ChronologLedger.Accounts
import ChronologLedger.CrlCodec
import ChronologLedger.Imports
import ChronologLedger.Topics

/-!
# What a predicate sees of a transition (Spec 04, `view.ts`)

Everything the kernel has checked, nothing it has not.
-/

namespace ChronologLedger

open CRL

/-- An import a transition uses: for whom it is used up and in which topic, its `importId`, and the predicate that acts
    on it. -/
structure ImportUse where
  topic : Topic
  actor : Digest32
  id : Digest32
  target : PredicateTarget
  carried : LedgerImport

structure CheckedTx where
  body : IntentBody
  txId : Digest32
  effectiveTimeMs : Nat
  loaded : Loaded
  statements : List (Digest32 × StatementCore)
  /-- What it uses of other ledgers. -/
  imports : List ImportUse
  /-- The ledgers and committees the log's authority believes. -/
  sources : List ImportSource
  acts : List Act
  /-- Balances before the transition. -/
  accounts : Accounts
  /-- The rows it takes from, as they were, and its takes with everybody they name. -/
  rows : Rows.State
  takes : List Go
  /-- Roles the log's authority grants: `(principal, tag)`. -/
  caps : Table
  /-- Capability rows before the transition: who can revoke what. -/
  grants : Grants

def unitVal : Val := fields [("_unit", .bool true)]
def hashText (s : String) : Digest32 := sha256 s.toUTF8
def optVal {α : Type} (f : α → Val) (x : Option α) : Val := (x.map fun a => someVal (f a)).getD .null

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
    ("originLogId", .bytes o.originLogId)]), ("version", .uint o.ref.version)]

def identityView : ProposedIdentity → Val
  | .fresh => variantVal "Fresh" unitVal
  | .successor i => variantVal "Successor" (.uint i)

def outputView (o : VersionedObject) (p : ProposedObject) : Val := fields [
  ("datumBytes", .bytes o.datum), ("datumHash", .bytes (sha256 o.datum)), ("hasCapability", .bool o.capability.isSome),
  ("identity", identityView p.identity), ("objectId", .bytes o.ref.objectId), ("ownership", ownershipView o.ownership),
  ("version", .uint o.ref.version)]

def supplyView (x : SupplyOf) : Val := fields [("resourceId", .bytes x.resourceId), ("unit", optVal .bytes x.unit)]
/-- A take as it was written, with everybody it names, from the row it takes from. -/
def takeView (sources : List RowSource) (rows : Rows.State) (x : RowTake × Go) : Val :=
  let (t, g) := x
  let r := (rows[g.row]?).getD (Rows.plain 0 0 0)
  fields [
  ("amount", amountBytes g.amount.val), ("by", .bytes g.by_),
  ("from", match sources[g.row]? with
    | some (.balance k) => variantVal "Balance" (.bytes k.1)
    | some (.row id) => variantVal "Row" (fields [("owner", .bytes (principalOf r.owner)), ("rowId", .bytes id)])
    | some (.supply s) => variantVal "Supply" (supplyView s)
    | none => .null),
  ("laidHash", optVal (fun l : Laying => .bytes (match encodeLedgerCbor l.encode with | .ok b => sha256 b | .error _ => ByteArray.empty)) t.laid),
  ("resourceId", .bytes (resourceOf r.what)),
  ("to", match g.to_ with | .one p => variantVal "One" (.bytes p) | .supply s => variantVal "Supply" (supplyView s))]

def targetView : PredicateTarget → Val
  | .input i => variantVal "Input" (.uint i)
  | .output i => variantVal "OutputInit" (.uint i)
  | .take i => variantVal "Take" (.uint i)
  | .supply i => variantVal "Supply" (.uint i)
  | .grant i => variantVal "Grant" (.uint i)
  | .revocation i => variantVal "Revocation" (.uint i)

def statementView (s : Digest32 × StatementCore) : Val := fields [
  ("digest", .bytes s.1), ("payload", .bytes s.2.payload), ("signers", byteStrings s.2.signers), ("typeId", .bytes s.2.typeId)]

def actView (a : Act) : Val := fields [
  ("amount", amountBytes a.amount.val), ("boundDigest", optVal .bytes a.boundDigest), ("grantor", .bytes a.grantor),
  ("holder", optVal .bytes a.holder), ("scope", .bytes a.scope.toUTF8), ("target", targetView a.target),
  ("targetObjectId", optVal .bytes a.targetObjectId)]

/-- The balance is shown only where money goes out, or where the account is that of an object that takes part. If a contract
    saw what others have, each payment to them would rest on all payments before (Spec 14 §3). -/
def accountView (t : CheckedTx) (k : AccountKey) : Val :=
  let shown := (owningObject t.loaded k.1).isSome || 0 < takenOut t.body t.takes k
  fields [
  ("balance", if shown then someVal (amountBytes (balanceOf t.accounts k)) else .null), ("object", optVal (fun o : VersionedObject => .bytes o.ref.objectId) (owningObject t.loaded k.1)),
  ("owner", .bytes k.1), ("paidIn", amountBytes (paidIn t.rows t.takes k)), ("resourceId", .bytes k.2),
  ("takenOut", amountBytes (takenOut t.body t.takes k))]

def rowView : ImportedRow → Val
  | .object o => variantVal "Object" (fields [
      ("datumBytes", .bytes o.datum), ("datumHash", .bytes (sha256 o.datum)), ("hasCapability", .bool o.capability.isSome),
      ("objectId", .bytes o.ref.objectId), ("ownership", ownershipView o.ownership), ("version", .uint o.ref.version)])
  | .account k n => variantVal "Account" (fields [("balance", amountBytes n), ("owner", .bytes k.1), ("resourceId", .bytes k.2)])
  | .unused a i => variantVal "Unused" (fields [("actor", .bytes a), ("importId", .bytes i)])

def importView (sources : List ImportSource) (x : ImportUse) : Val :=
  let a := x.carried.attestation
  fields [
  ("committee", .bytes a.committeeConfigHash), ("configured", .bool (x.carried.configured sources)), ("importId", .bytes x.id),
  ("row", rowView x.carried.row), ("sourceDomainIdHash", .bytes (hashText a.domainId)), ("sourceLogId", .bytes a.logId),
  ("stateRoot", .bytes a.domainStateRoot), ("target", targetView x.target), ("throughMs", .uint a.executedThroughMs)]

/-- A datum or redeemer as a value of the program's type, or a refusal. -/
def typedDatum (t : Ty) (raw : ByteArray) (code : String) : Result Val := do
  let v ← recode code (decodeLedgerCbor raw)
  require (raw.size ≤ 4096 ∧ conforms t v = true) code
  return v

/-- The datum a target's predicate judges: its object's, that of the object in whose name something is done, or the unit for a
    supply. -/
def targetDatum (t : CheckedTx) : PredicateTarget → Result ByteArray
  | .input i => match t.loaded.inputs[i]? with
    | some o => .ok o.datum
    | none => .error "predicate:bad_datum"
  | .output i => match t.loaded.outputs[i]? with
    | some o => .ok o.datum
    | none => .error "predicate:bad_datum"
  | .supply _ => encodeLedgerCbor unitVal
  | .take i => match t.takes[i]?.bind fun g => owningObject t.loaded g.by_ with
    | some o => .ok o.datum
    | none => .error "predicate:bad_datum"
  | .grant i => match t.body.proposedOutputs[i]?.bind (grantingObject t.loaded) with
    | some o => .ok o.datum
    | none => .error "predicate:bad_datum"
  | .revocation i => match t.body.revocations[i]?.bind (revokingObject t.grants t.body.requiredSigners t.loaded) with
    | some o => .ok o.datum
    | none => .error "predicate:bad_datum"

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
    takes := (t.body.takes.zip t.takes).map (takeView t.body.sources t.rows), signers := t.body.requiredSigners, caps := t.caps, imports := t.imports.map (importView t.sources),
    statements := t.statements.map statementView, acts := t.acts.map actView,
    accounts := (touchedAccounts t.body t.rows t.takes).map (accountView t) }
  require (checkContext p c = true) "bounds:exceeded"
  return c

end ChronologLedger
