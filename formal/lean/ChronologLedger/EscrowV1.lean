import ChronologLedger.Resources
import ChronologLedger.CrlEval

namespace ChronologLedger

open CRL

def agreementTy : Ty := .record [
  ("agreementDigest", .bytes32), ("amount", .u256), ("arbiter", .option .bytes32),
  ("buyer", .bytes32), ("deadlineMs", .u64), ("domainIdHash", .bytes32), ("logId", .bytes32),
  ("resourceId", .bytes32), ("seller", .bytes32), ("signedByBuyer", .bool), ("signedBySeller", .bool)]

namespace EscrowAst

/-! The same tree as crl-ref's `escrow_v1` (packages/ledger-program/src/escrow.ts), node for node,
    so `escrow_v1.ref` is the `ESCROW_V1_REF` an escrow guard names. -/

private def field (v i : Nat) : Expr := .getField (.var v) i

/-- `all(a, b, …, z)`: `a ∧ (b ∧ (… ∧ z))`, with no trailing literal. -/
private def all : List Expr → Expr
  | [] => .litBool true
  | [x] => x
  | x :: xs => .and x (all xs)

private def lengthIs (v : Expr) (n : UInt64) : Expr := .eq (.vecLen v) (.litU64 n)

/-- The fold binds [signer, accumulator]; the caller supplies the principal under those binders. -/
private def signed (shiftedPrincipal : Expr) : Expr :=
  .fold .ctxSigners (.litBool false) (.or (.var 1) (.eq (.var 0) shiftedPrincipal))

private def exact (resources : Expr) (datumIndex : Nat) : Expr :=
  all [lengthIs resources 1, .matchOption (.vecGet resources (.litU64 0)) (.litBool false)
    (all [.eq (field 0 1) (field (datumIndex+1) 5), .eq (field 0 0) (field (datumIndex+1) 1)])]

/-- An immutable reference input holding the signed agreement this escrow's datum names.
    Under [agreement, immutable payload, object, accumulator, …outer] the datum is slot
    `datumIndex + 4`. -/
private def verifiedAgreement (datumIndex : Nat) : Expr :=
  let d := datumIndex + 4
  let no := Expr.litBool false
  let fieldsMatch := all [
    .eq (field 0 0) (field d 0), .eq (field 0 6) .ctxLogId, .eq (field 0 5) .ctxDomainIdHash,
    .eq (field 0 3) (field d 3), .eq (field 0 8) (field d 6), .eq (field 0 2) (field d 2),
    .eq (field 0 7) (field d 5), .eq (field 0 1) (field d 1), .eq (field 0 4) (field d 4),
    field 0 9, field 0 10]
  let decoded := Expr.decodeDatum agreementTy (field 1 0)
  .fold .ctxRefInputs no (.or (.var 1) (.matchVariant (field 0 4) [.matchOption decoded no fieldsMatch, no, no, no]))

/-- All three target branches start with [target index, redeemer payload, redeemer, datum]. -/
private def payout (beneficiary : Nat) : Expr :=
  let shape := all [lengthIs .ctxInputs 1, lengthIs .ctxResourceDeltas 0, lengthIs .ctxOutputs 1]
  let locked := Expr.reject 1009
  -- [owner, output, target index, redeemer payload, redeemer, datum]
  let owner := Expr.ite (all [.eq (.var 0) (field 5 beneficiary), .not (field 1 2)])
    (.ite (exact (field 1 6) 5) .accept (.reject 1010)) locked
  .ite shape (.matchOption (.vecGet .ctxOutputs (.litU64 0)) (.reject 1008)
    (.matchVariant (field 0 5) [locked, locked, owner, locked])) (.reject 1008)

private def initBranch : Expr :=
  let valid := all [.not (.eq (field 3 1) (.litU256 0)), .not (.eq (field 3 3) (field 3 6)),
    .lt .ctxEffectiveTimeMs (field 3 4), signed (field 5 3)]
  let bad := Expr.reject 1004
  let shared := Expr.ite (all [.eq (field 0 0) .ctxDomainIdHash, .not (field 1 2), exact (field 1 6) 5])
    .accept bad
  let output := Expr.matchOption (.vecGet .ctxOutputs (.var 0)) bad
    (.matchVariant (field 0 5) [bad, bad, bad, shared])
  .ite valid (.ite (verifiedAgreement 3) output (.reject 1003)) (.reject 1002)

private def releaseBranch : Expr :=
  let buyer := all [signed (field 5 3), .or (.not (field 1 0)) (.or (signed (field 5 6)) (verifiedAgreement 3))]
  let arbiter := Expr.matchOption (field 3 2) (.litBool false) (all [field 2 0, signed (.var 2),
    .ctxHasCap (.var 0) (.litBytes "scope:arbiter".toUTF8 64), verifiedAgreement 4])
  .ite (.lt .ctxEffectiveTimeMs (field 3 4))
    (.ite (.or buyer arbiter) (payout 6) (.reject 1006)) (.reject 1005)

private def refundBranch : Expr :=
  .ite (.or (.le (field 3 4) .ctxEffectiveTimeMs) (signed (field 5 6))) (payout 3) (.reject 1007)

def body : Expr :=
  let wrong := Expr.reject 1001
  .matchVariant .ctxRedeemer [
    .matchVariant .ctxTarget [wrong, initBranch, wrong],
    .matchVariant .ctxTarget [refundBranch, wrong, wrong],
    .matchVariant .ctxTarget [releaseBranch, wrong, wrong]]

end EscrowAst

def escrow_v1 : Program :=
  { datumTy := escrowDatumTy, redeemerTy := escrowRedeemerTy, body := EscrowAst.body }

private def unitVal := fields [("_unit", .bool true)]

private def ownershipView : OwnershipGuard → Val
  | .immutable => variantVal "Immutable" unitVal
  | .ownedByPrincipal p => variantVal "OwnedByPrincipal" (.bytes p)
  | .ownedByPredicate r d check => variantVal "OwnedByPredicate" (fields [
      ("predicateRef", .bytes r), ("paramsDigest", .bytes d), ("checkOnInit", .bool check)])
  | .sharedByPredicate dom r d => variantVal "SharedByPredicate" (fields [
      ("domainIdHash", .bytes (sha256 dom.toUTF8)), ("paramsDigest", .bytes d), ("predicateRef", .bytes r)])

private def objectView (o : VersionedObject) (identity : Option ProposedIdentity) : Val :=
  let extra := match identity with
    | none => ("provenance", fields [("createdTxId", .bytes o.createdTxId),
        ("originDomainIdHash", .bytes (sha256 o.originDomainId.toUTF8)), ("originLogId", .bytes o.originLogId)])
    | some .fresh => ("identity", variantVal "Fresh" unitVal)
    | some (.successor i) => ("identity", variantVal "Successor" (.uint i))
  let resources := o.resources.map fun r => fields [
    ("amount", amountBytes r.fungibleAmount), ("resourceId", .bytes r.resourceId)]
  fields [extra, ("datumBytes", .bytes o.datum), ("datumHash", .bytes (sha256 o.datum)),
    ("hasCapability", .bool o.capability.isSome), ("objectId", .bytes o.ref.objectId),
    ("ownership", ownershipView o.ownership), ("resources", .array resources), ("version", .uint o.ref.version)]

private def deltaView (d : ResourceDelta) : Val := fields [
  ("amount", amountBytes d.entry.fungibleAmount), ("authorizingCapObjectId", .bytes d.authorizingCapRef.objectId),
  ("direction", variantVal (if d.direction == .mint then "Mint" else "Burn") unitVal),
  ("resourceId", .bytes d.entry.resourceId)]

def contextFor (f : Frozen) (r : TargetedRedeemer) :
    Result (TransitionContext × EscrowDatum × EscrowRedeemer × ObjectId) := do
  let (target, obj) ← match r.target with
    | .input i => pure (variantVal "Input" (.uint i), f.inputs[i]?)
    | .output i => pure (variantVal "OutputInit" (.uint i), f.prep.outputs[i]?)
    | .resourceDelta _ => throw "escrow:wrong_target_mode"
  let some o := obj | throw "escrow:wrong_target_mode"
  let .sharedByPredicate dom _ _ := o.ownership | throw "escrow:wrong_target_mode"
  unless dom == f.batch.domainId do throw "escrow:wrong_target_mode"
  let datum ← decodeLedgerCbor o.datum
  let action ← decodeLedgerCbor r.redeemer
  let some d := parseDatum datum | throw "predicate:bad_datum"
  let some a := parseAction action | throw "predicate:bad_redeemer"
  -- Immutable records claiming bilateral signatures require independent verification at stage 3.
  for ref in f.refs do
    if ref.ownership == .immutable then
      if let .ok v := decodeLedgerCbor ref.datum then
        if conforms agreementTy v && (f.batch.agreements.lookup ref.ref).isNone then
          throw "escrow:agreement_unverified"
  let outs := (f.prep.outputs.zip f.body.proposedOutputs).map fun (x,p) => objectView x (some p.identity)
  let exports := f.body.readOnlyRefs.filterMap fun
    | .certifiedExport id => f.batch.exports.lookup id
    | _ => none
  let c : TransitionContext := {
    target, redeemerVal := action, targetDatumVal := datum, logId := f.body.logId,
    domainIdHash := sha256 f.body.domainId.toUTF8, txId := f.prep.id,
    authorityHeight := f.body.authorityHeight, effectiveTimeMs := f.batch.effectiveTimeMs,
    inputs := f.inputs.map (objectView · none), refInputs := f.refs.map (objectView · none),
    outputs := outs, resourceDeltas := f.body.resourceDeltas.map deltaView,
    signers := f.body.requiredSigners, caps := f.batch.caps, certifiedExports := exports }
  unless checkContext escrow_v1 c do throw "bounds:exceeded"
  return (c,d,a,o.ref.objectId)

/-- Independent kernel payout check. No predicate can allocate the same output twice. -/
def restrictedPayout (b : IntentBody) (d : EscrowDatum) (who : PrincipalId) (id : ObjectId)
    (kind : String) : Result (Option Payout) :=
  if b.consumedInputs.length ≠ 1 ∨ b.resourceDeltas.length ≠ 0 ∨ b.proposedOutputs.length ≠ 1 then
    .error "escrow:restricted_shape_violation"
  else if b.proposedOutputs.map (·.ownership) ≠ [.ownedByPrincipal who] then
    .error "escrow:encumbered_payout_rejected"
  else match b.proposedOutputs with
    | [o] =>
      if o.capability.isSome then .error "escrow:encumbered_payout_rejected"
      else if o.resources == [⟨d.resourceId, d.amount⟩] then .ok (some ⟨kind,id,who,d⟩)
      else .error "escrow:exact_payout_mismatch"
    | _ => .error "escrow:restricted_shape_violation"

def escrowAllocation (b : IntentBody) (d : EscrowDatum) (now : Nat) (id : ObjectId) :
    EscrowRedeemer → Result (Option Payout)
  | .init => .ok none
  | .release _ =>
    if d.deadlineMs ≤ now then .error "escrow:expired"
    else restrictedPayout b d d.seller id "escrow.released"
  | .refund =>
    if now < d.deadlineMs ∧ d.seller ∉ b.requiredSigners then .error "escrow:refund_unauthorized_or_early"
    else restrictedPayout b d d.buyer id "escrow.refunded"

def escrowCode : UInt32 → String
  | 1001 => "escrow:wrong_target_mode"
  | 1002 => "escrow:invalid_init_params"
  | 1003 => "escrow:agreement_unverified"
  | 1004 => "escrow:invalid_escrow_output"
  | 1005 => "escrow:expired"
  | 1006 => "escrow:release_unauthorized"
  | 1007 => "escrow:refund_unauthorized_or_early"
  | 1008 => "escrow:restricted_shape_violation"
  | 1009 => "escrow:encumbered_payout_rejected"
  | 1010 => "escrow:exact_payout_mismatch"
  | code => "predicate:rejected(" ++ toString code ++ ")"

def escrowDecision (b : IntentBody) (d : EscrowDatum) (now : Nat) (id : ObjectId)
    (a : EscrowRedeemer) (result : EvalResult) : Result (Option Payout) :=
  match result with
  | .done .accept => escrowAllocation b d now id a
  | .done (.reject code) => .error (escrowCode code)
  | _ => .error "predicate:type_error"

/-- The caller pins the CAS node digest of the program in the domain configuration. -/
def escrowInterpreter (pinnedRef : Digest32) : PredicateInterpreter := fun f ref r =>
  if ref != pinnedRef then ⟨0, .error "predicate:unknown_program"⟩
  else match contextFor f r, checkProgram escrow_v1 with
  | .error msg, _ => ⟨0, .error msg⟩
  | _, none => ⟨0, .error "predicate:invalid_program"⟩
  | .ok (ctx, d, a, id), some e =>
    let run := (plan e).run ctx [ctx.redeemerVal, ctx.targetDatumVal]
    ⟨run.steps, escrowDecision f.body d ctx.effectiveTimeMs id a run.value⟩

end ChronologLedger
