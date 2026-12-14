import ChronologLedger

open ChronologLedger

namespace Oracle

abbrev JsonFields := List (String × String)

-- The only string outputs are fixed protocol labels, hex, and decimal digits.
def quote (s : String) : String := "\"" ++ s ++ "\""
def json (xs : JsonFields) : String :=
  "{" ++ String.intercalate "," (xs.map fun (k, v) => quote k ++ ":" ++ v) ++ "}"
def array (xs : List String) := "[" ++ String.intercalate "," xs ++ "]"

def hexDigit (n : Nat) : Char := Char.ofNat (if n < 10 then 48+n else 87+n)
def hex (b : ByteArray) : String := String.ofList (b.toList.flatMap fun x =>
  [hexDigit (x.toNat / 16), hexDigit (x.toNat % 16)])
def hx (b : ByteArray) := quote (hex b)
def hxRoot (b : Root) := (b.map hx).getD "null"
def hexList (bs : List ByteArray) := array (bs.map hx)

def digit (c : Char) : Result Nat :=
  let n := c.toLower.toNat
  if 48 ≤ n && n ≤ 57 then .ok (n-48)
  else if 97 ≤ n && n ≤ 102 then .ok (n-87)
  else .error "invalid_hex"

def fromHex (s : String) : Result ByteArray := do
  let chars := (if s.startsWith "0x" then (s.drop 2).toString else s).toList
  if chars.length % 2 != 0 then throw "invalid_hex"
  let mut out := ByteArray.empty
  let mut high : Option Nat := none
  for c in chars do
    let d ← digit c
    match high with
    | none => high := some d
    | some h =>
      out := out.push (h * 16 + d).toUInt8
      high := none
  return out

def number (s : String) : Result Nat := do
  let some n := s.toNat? | throw "invalid_number"
  return n

def repeated (n : Nat) (x : UInt8) : ByteArray := ⟨Array.replicate n x⟩
def fixed (x : UInt8) := repeated 32 x
def key (x : UInt8) := repeated 1952 x

/-- Deterministic symbolic signature relation used only by the built-in scenarios.
    The verifier in the library takes an independent ML-DSA-65 verification function. -/
def fixtureSignature (pk msg : ByteArray) := sha256 (pk ++ msg) ++ repeated (3309-32) 0
def fixtureVerify : VerifySignature := fun pk msg sig => fixtureSignature pk msg == sig

def logId := fixed 1
def alice := principalId (key 1)
def bob := principalId (key 2)
def usd := resourceId logId "escrow" alice (fixed 9)
def escrowRef := fixed 10
def shared := OwnershipGuard.sharedByPredicate "escrow" escrowRef (fixed 11)
def aliceRef : ObjectRef := ⟨fixed 12, 0⟩
def agreementRef : ObjectRef := ⟨fixed 13, 0⟩
def auth : AuthorityLink := ⟨1, fixed 14, fixed 15⟩
def base : DomainHeader := { logId, domainId := "escrow" }
def runPredicate := escrowInterpreter escrowRef
def hundred : U256 := ⟨100, by decide⟩
def money (q : U256) : List ResourceEntry := [⟨usd,q⟩]

def agreement (deadline : Nat) : Result SignedBilateralAgreement := do
  let core : BilateralAgreementCore := ⟨sha256 "doc_v1".toUTF8, none, alice, bob, none,
    logId, "escrow", 1, usd, hundred, deadline⟩
  let id ← agreementDigest core
  return ⟨core, id, fixtureSignature (key 1) id, fixtureSignature (key 2) id⟩

def config (a : SignedBilateralAgreement) (time : Nat) : BatchContext :=
  { logId, domainId := "escrow", height := 1, batchIndex := 0, factId := fixed 16,
    effectiveTimeMs := time, authority := auth, remainingFuel := 120000,
    keys := [(alice,key 1), (bob,key 2)], verify := fixtureVerify, agreements := [(agreementRef,a)] }

def genesis (a : SignedBilateralAgreement) : Result LedgerState := do
  let cashDatum ← encodeLedgerCbor .null
  let agDatum ← encodeLedgerCbor a.view
  let cash : VersionedObject := {
    ref := aliceRef
    domainId := "escrow"
    ownership := .ownedByPrincipal alice
    resources := money hundred
    datum := cashDatum
    originLogId := logId
    originDomainId := "escrow"
    createdTxId := fixed 0
  }
  let ag := { cash with
    ref := agreementRef
    ownership := .immutable
    resources := []
    datum := agDatum
  }
  let desc : ResourceDescriptor := {
    resourceId := usd
    originLogId := logId
    originDomainId := "escrow"
    issuerPrincipalId := alice
    salt := fixed 9
    metadataDigest := fixed 8
  }
  return { objects := [cash, ag], definitions := [desc], supply := [⟨usd, hundred, ⟨0, by decide⟩, hundred⟩] }

def output (who : OwnershipGuard) (amount : U256) (identity : ProposedIdentity := .fresh) :
    ProposedObject :=
  { identity, ownership := who, resources := money amount, datum := ByteArray.empty.push 0xf6 }

def body (input : ObjectRef) (outs : List ProposedObject) : IntentBody :=
  { logId, domainId := "escrow", authorityHeight := 1, requiredSigners := [alice],
    consumedInputs := [input], proposedOutputs := outs, declaredBounds := { maxFuel := 0 } }

def sign (b : IntentBody) : Result TransitionIntent := do
  let msg := sigPayload b.logId b.domainId (← txId b)
  let sigs := b.requiredSigners.map fun p => fixtureSignature (if p == alice then key 1 else key 2) msg
  return ⟨b, sigs⟩

def transfer (withReceipt : Bool := false) : Result TransitionIntent := do
  let outs := [output (.ownedByPrincipal bob) ⟨70, by decide⟩,
               output (.ownedByPrincipal alice) ⟨30, by decide⟩ (.successor 0)]
  if !withReceipt then return ← sign (body aliceRef outs)
  let link ← encodeLedgerCbor (fields [("payment", fields [("kind", .text "outputOrdinal"), ("index", .uint 0)])])
  let receipt : ProposedObject := { identity := .fresh, ownership := .immutable, resources := [], datum := link }
  sign (body aliceRef (outs ++ [receipt]))

def fund (a : SignedBilateralAgreement) (input : ObjectRef := aliceRef) : Result TransitionIntent := do
  let lockedDatum ← encodeLedgerCbor a.datum.encode
  let locked := { output shared hundred with datum := lockedDatum }
  let redeemer ← encodeLedgerCbor EscrowRedeemer.init.encode
  sign { body input [locked] with
    readOnlyRefs := [.object agreementRef]
    redeemersByTarget := [⟨.output 0, redeemer, 20000⟩]
    declaredBounds := { maxFuel := 20000 }
  }

def spend (input : ObjectRef) (action : EscrowRedeemer) (payee : OwnershipGuard)
    (seller : Bool := false) (second : Option ObjectRef := none) : Result TransitionIntent := do
  let inputs := (input :: second.toList).mergeSort (fun a b => !bytesLT b.objectId a.objectId)
  let outs := [output payee hundred] ++ (if second.isSome then [output (.ownedByPrincipal (fixed 99)) hundred] else [])
  let data ← encodeLedgerCbor action.encode
  let consumes := (List.range inputs.length).map fun i => TargetedRedeemer.mk (.input i) data 20000
  let rs ← if payee == shared then do
      let init ← encodeLedgerCbor EscrowRedeemer.init.encode
      pure (consumes ++ [⟨.output 0, init, 20000⟩])
    else pure consumes
  let signers := if seller then [bob] else [alice]
  sign { body input outs with
    consumedInputs := inputs
    requiredSigners := signers
    redeemersByTarget := rs
    declaredBounds := { maxFuel := 20000 * rs.length }
  }

def firstRef (tx : TransitionIntent) : Result ObjectRef := do
  let refs ← outputRefs tx.body (← txId tx.body)
  let some r := refs.head? | throw "missing_output"
  return r

def principal (pk : ByteArray) : Result JsonFields := do
  if pk.size != 1952 then throw "invalid_public_key_length"
  return [("principalId", hx (principalId pk))]

private def validateEntry (v : CborVal) : Result Unit := do
  let some (.bytes r) := v.field? "resourceId" | throw "invalid_resource_id"
  let some (.bytes amt) := v.field? "fungibleAmount" | throw "invalid_amount"
  if r.size != 32 then throw "invalid_resource_id"
  let some n := bytesToU256 amt | throw "invalid_amount"
  if n.val == 0 then throw "conservation:zero_dust"

def describeTx (bytes : ByteArray) : Result JsonFields := do
  let v ← decodeLedgerCbor bytes
  let some (.bytes log) := v.field? "logId" | throw "invalid_log_id"
  let some (.text domain) := v.field? "domainId" | throw "invalid_domain"
  let some (.array ins) := v.field? "consumedInputs" | throw "invalid_inputs"
  let some (.array outs) := v.field? "proposedOutputs" | throw "invalid_outputs"
  let some (.array signers) := v.field? "requiredSigners" | throw "invalid_signers"
  let some (.array deltas) := v.field? "resourceDeltas" | throw "invalid_deltas"
  unless log.size == 32 do throw "invalid_log_id"
  let principals ← signers.mapM fun x => do
    let .bytes p := x | throw "invalid_signers"
    if p.size != 32 then throw "invalid_signers"
    return p
  unless strictlySorted bytesLT principals do throw "invalid_signers"
  for d in deltas do validateEntry d
  for input in ins do
    let some (.bytes oid) := input.field? "objectId" | throw "invalid_identity"
    if oid.size != 32 then throw "invalid_identity"
    if let some (.uint _) := input.field? "version" then pure () else throw "invalid_version"
  let id := prefixedHash "chronolog-ledger/tx/v1" bytes
  let mut ids : List Digest32 := []
  let mut versions : List String := []
  for (out, j) in outs.zipIdx do
    let some (.array resources) := out.field? "resources" | throw "invalid_resources"
    for entry in resources do validateEntry entry
    let some (.bytes datum) := out.field? "datum" | throw "invalid_datum"
    if let .error _ := decodeLedgerCbor datum then throw "invalid_datum"
    let some identity := out.field? "identity" | throw "invalid_identity"
    match identity.field? "kind" with
    | some (.text "fresh") =>
      ids := freshObjectId id j :: ids
      versions := "0" :: versions
    | some (.text "successor") =>
      let some (.uint i) := identity.field? "inputIndex" | throw "invalid_identity"
      let some obj := ins[i]? | throw "invalid_identity"
      let some (.bytes oid) := obj.field? "objectId" | throw "invalid_identity"
      let some (.uint n) := obj.field? "version" | throw "invalid_version"
      if ids.contains oid then throw "invalid_identity"
      if n+1 >= 2^64 then throw "object:version_overflow"
      ids := oid :: ids
      versions := toString (n+1) :: versions
    | _ => throw "invalid_identity"
  return [("cbor", hx bytes), ("txId", hx id), ("sigPayload", hx (sigPayload log domain id)),
    ("objectIds", hexList ids.reverse), ("versions", array (versions.reverse.map quote))]

def tie (facts : List AuthorKey) : JsonFields :=
  [("order", hexList ((authoredOrder facts).map (·.factId)))]

/-- Two facts tie on time, and a third is earlier. Authors play no part in the order. -/
def tieExample := tie [⟨100, fixed 2⟩, ⟨100, fixed 1⟩, ⟨50, fixed 3⟩]

def qcFields (weights bitmap : List Nat) : JsonFields :=
  let ok := weightedQuorum weights bitmap
  let code := if bitmap.length != (weights.length + 7) / 8 then "qc:bitmap_length"
    else if !canonicalBitmap weights.length bitmap then "qc:nonzero_bitmap_padding"
    else if !ok then "qc:insufficient_weight" else "accepted"
  [("signedWeight", toString (signedWeight weights bitmap)), ("totalWeight", toString weights.sum),
    ("accepted", toString ok), ("code", quote code)]

def resultFields (res : TransitionResult) : Result JsonFields := do
  let roots ← topicState res.state
  let digest ← ledgerTopicDigest roots
  let records ← res.state.outbox.mapM fun effect => encodeLedgerCbor effect.encode
  return [("accepted", toString (res.code == "accepted")), ("code", quote res.code),
    ("fuel", toString res.fuel), ("objectsRoot", hxRoot roots.objectsRoot),
    ("consumedRoot", hxRoot roots.consumedRoot), ("outboxRoot", hxRoot roots.outboxRoot),
    ("ledgerTopicDigest", hx digest), ("effects", array (res.state.outbox.map fun e => quote e.effectKind)),
    ("outboxRecords", hexList records)]

def requireAccepted (res : TransitionResult) : Result LedgerState := do
  match res with
  | .accepted s _ _ => return s
  | .rejected _ e _ => throw e

def escrowCheck (action : String) (now deadline : Nat) (options : List String) : Result JsonFields := do
  let a ← agreement deadline
  let s ← genesis a
  let init ← fund a
  let c := config a (if action == "Init" then now else 0)
  let funded := transition runPredicate c s init
  if action == "Init" then return ← resultFields funded
  let mut pre ← requireAccepted funded
  let r ← firstRef init
  let mut second : Option ObjectRef := none
  if options.contains "double" then
    let some obj := pre.objects.find? (·.ref == r) | throw "missing_escrow"
    let r2 : ObjectRef := ⟨fixed 50, 0⟩
    let twice : U256 := ⟨200, by decide⟩
    pre := { pre with
      objects := { obj with ref := r2 } :: pre.objects
      supply := [⟨usd, twice, ⟨0, by decide⟩, twice⟩]
    }
    second := some r2
  let release := action == "Release"
  unless release || action == "Refund" do throw "invalid_action"
  let redeem := if release then EscrowRedeemer.release false else .refund
  let owner := if options.contains "locked" then OwnershipGuard.ownedByPredicate (fixed 7) (fixed 8) false
    else if options.contains "shared" then shared
    else if options.contains "immutable" then .immutable
    else .ownedByPrincipal (if release then bob else alice)
  let tx ← spend r redeem owner (options.contains "seller") second
  let ctx := { c with height := 2, effectiveTimeMs := now, factId := fixed 17 }
  let post := transition runPredicate ctx pre tx
  let old ← ledgerTopicDigest (← topicState pre)
  return [("before", hx old), ("txId", hx (← txId tx.body))] ++ (← resultFields post)

/-! Arbiter release through a ReleaseCap (`authorize`'s arbiter grant). Carol arbitrates;
    the cap object at `fixed 70` is a read-only reference owned by her. -/

def carol := principalId (key 3)
def releaseCapRef : ObjectRef := ⟨fixed 70, 0⟩

def arbiterAgreement : Result SignedBilateralAgreement := do
  let core : BilateralAgreementCore := ⟨sha256 "doc_v1".toUTF8, none, alice, bob, some carol,
    logId, "escrow", 1, usd, hundred, 500⟩
  let id ← agreementDigest core
  return ⟨core, id, fixtureSignature (key 1) id, fixtureSignature (key 2) id⟩

def releaseCap (target agreement : Root) (quantity : Option (U256 × U256)) : CapabilityPayload :=
  { capId := fixed 71, spec := .release target agreement, quantitativeCap := quantity,
    authorityLogId := logId, revocationKey := fixed 72, minAuthorityHeight := 1 }

def signAs (b : IntentBody) : Result TransitionIntent := do
  let msg := sigPayload b.logId b.domainId (← txId b)
  let keyOf := fun p => if p == alice then key 1 else if p == bob then key 2 else key 3
  return ⟨b, b.requiredSigners.map fun p => fixtureSignature (keyOf p) msg⟩

/-- Cases: `granted` (cap bound to this escrow and agreement), `unbound` (no bindings),
    `no-cap`, `other-target`, `other-agreement`, `quantitative` (a 50-unit quantitative cap),
    `buyer` and `buyer-quantitative` (the buyer also signs, so no grant applies). -/
def arbiterCheck (name : String) : Result JsonFields := do
  let a ← arbiterAgreement
  let s ← genesis a
  let c := { config a 200 with keys := [(alice, key 1), (bob, key 2), (carol, key 3)] }
  let init ← fund a
  let funded ← requireAccepted (transition runPredicate c s init)
  let escrow ← firstRef init
  let fifty : U256 := ⟨50, by decide⟩
  let cap ← match name with
    | "granted" | "buyer" => pure (some (releaseCap (some escrow.objectId) (some a.agreementDigest) none))
    | "unbound" => pure (some (releaseCap none none none))
    | "no-cap" => pure none
    | "other-target" => pure (some (releaseCap (some (fixed 77)) none none))
    | "other-agreement" => pure (some (releaseCap none (some (fixed 78)) none))
    | "quantitative" | "buyer-quantitative" => pure (some (releaseCap none none (some (fifty, fifty))))
    | _ => throw "invalid_case"
  let capObject : VersionedObject := {
    ref := releaseCapRef, domainId := "escrow", ownership := .ownedByPrincipal carol, resources := [],
    datum := ByteArray.empty.push 0xf6, capability := cap, originLogId := logId,
    originDomainId := "escrow", createdTxId := fixed 0 }
  let pre := if cap.isSome then { funded with objects := capObject :: funded.objects } else funded
  let buyerSigns := name == "buyer" || name == "buyer-quantitative"
  let signers := ([carol] ++ if buyerSigns then [alice] else []).mergeSort (fun x y => !bytesLT y x)
  let data ← encodeLedgerCbor (EscrowRedeemer.release true).encode
  let tx ← signAs { body escrow [output (.ownedByPrincipal bob) hundred] with
    requiredSigners := signers
    readOnlyRefs := [.object agreementRef] ++ (if cap.isSome then [.object releaseCapRef] else [])
    redeemersByTarget := [⟨.input 0, data, 20000⟩]
    declaredBounds := { maxFuel := 20000 } }
  let ctx := { c with height := 2, effectiveTimeMs := 300, factId := fixed 17 }
  return [("case", quote name), ("carol", hx carol), ("txId", hx (← txId tx.body))] ++
    (← resultFields (transition runPredicate ctx pre tx))

def fact (tx : TransitionIntent) (authorTime : Nat) (nodes : List Digest32 := []) :
    Result (VerifiedFact TransitionIntent) := do
  let raw ← encodeLedgerCbor (.array [encodeIntentBody tx.body, byteStrings tx.signatures])
  return ⟨sha256 raw, some authorTime, tx.body.requiredSigners.head?.getD alice, tx, nodes⟩

def batch (facts : List (VerifiedFact TransitionIntent)) (h time : Nat) (prev : Root := none)
    (link : AuthorityLink := auth) : Result (VerifiedSettlementBatch TransitionIntent) := do
  let commitment ← inputCommitment (facts.map (·.factId))
  let stmt := sha256 (bigEndian 8 h ++ bigEndian 8 time ++ commitment ++ link.authorityRoot ++ prev.getD ByteArray.empty)
  let cut : SettlementCut := {
    contractHash := fixed 21
    epoch := 1
    height := h
    statementHash := stmt
    predecessorHash := prev
    effectiveTimeMs := time
  }
  let i : InputFrontier := {
    kind := .settlementBatch cut
    logId
    domainId := "escrow"
    orderingMode := .settledSequence
    inputCommitment := commitment
    factCount := facts.length
    authorityLink := link
  }
  return ⟨i, facts, link⟩

def complete (s : LedgerState) (c : BatchContext) (b : VerifiedSettlementBatch TransitionIntent)
    (nodes : List Digest32 := []) (resume : Option BatchInterruptionCursor := none) : Result CompletedBatch := do
  let .completed done ← foldBatch runPredicate base s c (.settlementBatch b) nodes resume
    | throw "missing-content"
  return done

def status {α : Type} : Result α → String
  | .error msg => msg
  | .ok _ => "accepted"

def batchFields (b : CompletedBatch) : Result JsonFields := do
  let e := b.execution
  return [("outcomes", array (b.outcomes.map quote)), ("settledHeight", toString b.settledHeight),
    ("domainHeader", hx (← encodeLedgerCbor (encodeDomainHeader b.header))),
    ("inputFrontierHash", hx e.inputFrontierHash), ("domainStateRoot", hx e.domainStateRoot),
    ("executionFrontierHash", hx (← executionFrontierHash e)), ("statementFuelUsed", toString e.statementFuelUsed)]

def interruptedExample (a : SignedBilateralAgreement) (s : LedgerState) (c : BatchContext)
    (single : Bool) : Result JsonFields := do
  let c := { c with remainingFuel := 27000 }
  let missing := fixed 22
  let mut input := aliceRef
  let mut fs : List (VerifiedFact TransitionIntent) := []
  for i in [:3] do
    let init ← fund a input
    let refund ← spend (← firstRef init) .refund (.ownedByPrincipal alice) true
    let f ← fact init 100 (if single && i == 0 then [missing] else [])
    let g ← fact refund 101 (if !single && i == 1 then [missing] else [])
    fs := fs ++ [f,g]
    input ← firstRef refund
  let b ← batch (if single then fs.take 1 else fs) 1 200
  let .interrupted err ← foldBatch runPredicate base s c (.settlementBatch b) []
    | throw "expected_interruption"
  let k := err.cursor
  let interrupted := [("reason", quote err.reason), ("missing", hexList err.missing),
    ("batchOffset", toString k.batchOffset), ("stagedFuel", toString k.statementFuelUsed),
    ("settledHeightDuringFault", "0")]
  if single then return interrupted
  let resumed ← complete s c b [missing] (some k)
  let full ← complete s c b [missing]
  return interrupted ++ [("matchesUninterrupted", toString (resumed.execution == full.execution)),
    ("uninterruptedHash", hx (← executionFrontierHash full.execution))] ++ (← batchFields resumed)

def checkpointExample (a : SignedBilateralAgreement) (s : LedgerState) (c : BatchContext) :
    Result JsonFields := do
  let init ← fund a
  let first ← batch [← fact init 100] 1 200
  let cut ← settlementCut first
  let pay ← spend (← firstRef init) (.release false) (.ownedByPrincipal bob)
  let tail ← batch [← fact pay 80] 2 300 (some cut.statementHash)
  let funded ← complete s c first
  let cp : CheckpointHeaderV3 := {
    logId, domainId := "escrow", orderingMode := .settledSequence, inputFrontier := first.frontier,
    executionFrontier := funded.execution, domainHeader := funded.header, entryCount := 1,
    trackerSnapshot := fields [("height", .uint 1), ("statementHash", .bytes cut.statementHash)] }
  let digest := sha256 (← encodeLedgerCbor (encodeCheckpoint cp))
  let trust ← installCheckpoint cp digest [] auth tail.frontier 0
  let restored ← ledgerHeader base funded.state
  unless (← domainStateRoot restored) == cp.executionFrontier.domainStateRoot do throw "CHECKPOINT_BINDING"
  let continued ← complete funded.state c tail
  let replayed ← complete (← complete s c first).state c tail
  return [("assurance", quote (if trust == .checkpointTrusted then "checkpoint-trusted" else "unexpected")),
    ("checkpointHash", hx digest), ("matchesReplay", toString (continued.execution == replayed.execution)),
    ("replayHash", hx (← executionFrontierHash replayed.execution))] ++ (← batchFields continued)

def committee : CommitteeConfig :=
  ([1,2,3,4] : List UInt8).map (fun n => CommitteeMember.mk (principalId (key n)) (key n) 1)
    |>.mergeSort (fun a b => !bytesLT b.principalId a.principalId)

def commitCertificate (b : VerifiedSettlementBatch TransitionIntent) : Result (QcContext × SettlementQC) := do
  let i := b.frontier
  let cut ← settlementCut b
  let ctx : QcContext := ⟨logId, "escrow", cut.contractHash, cut.epoch, cut.height⟩
  let cfg ← committeeConfigHash committee
  let signable := Signable.commit cut.statementHash (← inputFrontierHash i) cut.predecessorHash
  let digest ← signableDigest ctx cfg signable
  let q : SettlementQC := {
    qcKind := .commit
    committeeConfigHash := cfg
    signerBitmap := ByteArray.empty.push 7
    signatures := (committee.take 3).map fun m => fixtureSignature m.pubKey digest
  }
  verifySettlementQC fixtureVerify signable q committee ctx ctx
  return (ctx, q)

def unrelatedExample (a : SignedBilateralAgreement) (s : LedgerState) (c : BatchContext) : Result JsonFields := do
  let init ← fund a
  let first ← batch [← fact init 100] 1 200
  let _ ← commitCertificate first
  let prev ← settlementCut first
  let pay ← spend (← firstRef init) (.release false) (.ownedByPrincipal bob)
  let tail ← batch [← fact pay 180] 2 300 (some prev.statementHash)
  let (ctx, qc) ← commitCertificate tail
  let actual ← complete (← complete s c first).state c tail
  let some obj := actual.state.objects.find? (·.ownership == .ownedByPrincipal bob)
    | throw "missing_payout"
  let payload := fields [("agreementDigest", .bytes a.agreementDigest), ("beneficiary", .bytes bob)]
  let core : CertifiedExportCore := ⟨logId, "escrow", "ledger", .objects, "escrow-released",
    some a.core.documentDigest, none, ← exportPayloadDigest payload, none, none, obj.ref.objectId, false⟩
  let id ← exportId (encodeExportCore core)
  let fake := { obj with datum := ← encodeLedgerCbor (fields [("exportId", .bytes id)]) }
  let forged := { actual.state with objects := [fake] }
  let topic ← topicState forged
  let header ← ledgerHeader base forged
  let e ← executionFor tail.frontier header actual.execution.statementFuelUsed
  let subject : ClaimSubject := {
    logId, domainId := "escrow", contractHash := some ctx.contractHash, epoch := 1, programHash := escrowRef,
    configHash := fixed 30, bindingSealed := true, authorityHeight := 1, authorityRoot := auth.authorityRoot,
    domainStateRoot := e.domainStateRoot, claimedOutputDigest := core.payloadDigest, certifiedExportId := some id }
  let cert := InputCertification.quorum (← encodeLedgerCbor (encodeInputFrontier tail.frontier))
    (← encodeLedgerCbor (encodeSettlementQC qc))
  let bundle : ClaimBundle := {
    subject
    coverage := tail.frontier
    execution := some e
    certifiedFrontier := ⟨tail.frontier, cert, none⟩
  }
  let opening : ExportOpening := ⟨header, [("ledger".toUTF8, ← ledgerTopicDigest topic)], topic,
    [(obj.ref.objectId, ← encodeLedgerCbor fake.encode)], .inl fake⟩
  let x : CertifiedExport := ⟨core, id, some payload, bundle, qc, none, opening⟩
  let policy : ExportPolicy := {
    source := ctx
    committee
    verify := fixtureVerify
    allowExecutionQC := true
    destinationLog := fixed 31
    destinationDomain := "import"
    referenceTimeMs := 300
  }
  return [("code", quote (status (verifyCertifiedExport policy x))), ("exportId", hx id),
    ("actualRoot", hx actual.execution.domainStateRoot), ("unrelatedRoot", hx e.domainStateRoot)]

set_option maxHeartbeats 800000 in
def scenario (n : Nat) : Result JsonFields := do
  let a ← agreement 500
  let c := config a 200
  let s ← genesis a
  let tx ← transfer false
  match n with
  | 1 => principal (key 1)
  | 2 => describeTx (← encodeLedgerCbor (encodeIntentBody (← transfer true).body))
  | 3 => return tieExample
  | 4 =>
    let later ← fact tx 500
    let earlier ← fact (← transfer true) 100
    let b ← batch [later, earlier] 1 200
    let permuted := { b with orderedFacts := [earlier, later] }
    let done ← complete s c b
    return [("order", hexList (b.orderedFacts.map (·.factId))), ("inputCommitment", hx b.frontier.inputCommitment),
      ("permuted", quote (status (settlementCut permuted)))] ++ (← batchFields done)
  | 5 =>
    let initial ← batch [] 1 200
    let old ← complete s c initial
    let b ← batch [← fact tx 100] 2 300 (some (← settlementCut initial).statementHash)
    let cut ← settlementCut b
    return [("effectiveTimeMs", toString cut.effectiveTimeMs)] ++ (← batchFields (← complete old.state c b))
  | 6 =>
    let first ← batch [← fact tx 100] 1 200
    let accepted ← complete s c first
    let revoked : AuthorityLink := ⟨2, fixed 23, fixed 24⟩
    let next := { c with authority := revoked, keys := [(bob, key 2)] }
    let successor := { aliceRef with version := 1 }
    let attempt ← sign { body successor [output (.ownedByPrincipal bob) ⟨30, by decide⟩] with authorityHeight := 2 }
    let second ← batch [← fact attempt 150] 2 300 (some (← settlementCut first).statementHash) revoked
    let later ← complete accepted.state next second
    let mismatch := { first with authorityCut := { auth with authorityRoot := revoked.authorityRoot } }
    return [("first", array (accepted.outcomes.map quote)), ("second", array (later.outcomes.map quote)),
      ("replay", toString ((← complete s c first).execution == accepted.execution)),
      ("withdrawal", quote (status (checkWithdrawal 1 1))), ("mismatch", quote (status (settlementCut mismatch)))]
  | 7 =>
    let result := transition runPredicate c s tx
    return (← resultFields result) ++ (← describeTx (← encodeLedgerCbor (encodeIntentBody tx.body)))
  | 8 =>
    let pre ← requireAccepted (transition runPredicate c s tx)
    let rejected := transition runPredicate c pre tx
    return [("before", hx (← ledgerTopicDigest (← topicState pre)))] ++ (← resultFields rejected)
  | 9 =>
    let init ← fund a
    return [("agreementDigest", hx a.agreementDigest), ("objectId", hx (← firstRef init).objectId)] ++
      (← resultFields (transition runPredicate c s init))
  | 10 => escrowCheck "Release" 300 500 []
  | 11 => escrowCheck "Release" 300 500 ["double"]
  | 12 => escrowCheck "Release" 300 500 ["locked"]
  | 13 =>
    let mut cases : List String := []
    for now in [499,500,501] do
      let release ← escrowCheck "Release" now 500 []
      let refund ← escrowCheck "Refund" now 500 []
      cases := cases ++ [json [("time", toString now), ("release", json release), ("refund", json refund)]]
    return [("cases", array cases)]
  | 14 => interruptedExample a s c true
  | 15 => interruptedExample a s c false
  | 16 =>
    let init ← fund a
    let b ← batch [← fact init 100] 1 200
    let done ← complete s c b
    let collab := { base with domainId := "collab", topicsRoot := some a.core.documentDigest }
    let ds : Domains := fun k => if k == "collab" then collab else done.header
    let changed := editDomain ds "collab" fun h => { h with topicsRoot := some (sha256 "doc_v2".toUTF8) }
    let after ← executionFor b.frontier (changed "escrow") done.execution.statementFuelUsed
    return [("collabBefore", hx (← domainStateRoot (ds "collab"))),
      ("collabAfter", hx (← domainStateRoot (changed "collab"))),
      ("escrowBefore", hx done.execution.domainStateRoot), ("escrowAfter", hx after.domainStateRoot),
      ("executionUnchanged", toString (after == done.execution)), ("agreementDigest", hx a.agreementDigest)]
  | 17 => checkpointExample a s c
  | 18 => unrelatedExample a s c
  | _ => throw "unknown_vector"


def parseAuthor (s : String) : Result AuthorKey := do
  let [time, id] := s.splitOn ":" | throw "expected_time_fact"
  let factId ← fromHex id
  if factId.size != 32 then throw "invalid_digest"
  return ⟨← number time, factId⟩

def vector (i : Nat) : Result String := do
  let name := (if i < 10 then "GV-0" else "GV-") ++ toString i
  return json (("id", quote name) :: (← scenario i))

def command (args : List String) : Result (List String) := do
  match args with
  | [] | ["all-vectors"] => (List.range 18).mapM fun i => vector (i+1)
  | ["principal"] => return [json (← scenario 1)]
  | ["principal", pk] => return [json (← principal (← fromHex pk))]
  | ["tx"] => return [json (← scenario 2)]
  | ["tx", bytes] => return [json (← describeTx (← fromHex bytes))]
  | ["authored-tie"] => return [json tieExample]
  | "authored-tie" :: facts => return [json (tie (← facts.mapM parseAuthor))]
  | ["escrow-check"] => (List.range 5).mapM fun i => vector (i+9)
  | "escrow-check" :: action :: now :: deadline :: opts =>
    let name := match action.toLower with
      | "init" => "Init"
      | "release" => "Release"
      | "refund" => "Refund"
      | _ => ""
    return [json (← escrowCheck name (← number now) (← number deadline) opts)]
  | ["arbiter-check", name] => return [json (← arbiterCheck name)]
  | ["weighted-qc"] =>
    return [json [("bitmaps", json (([14,1,3,19] : List Nat).map fun b =>
      (hex (ByteArray.empty.push b.toUInt8), json (qcFields [4,1,1,1] [b]))))]]
  | ["weighted-qc", bs] => return [json (qcFields [4,1,1,1] ((← fromHex bs).toList.map UInt8.toNat))]
  | ["weighted-qc", ws, bs] =>
    let weights ← (ws.splitOn ",").mapM number
    return [json (qcFields weights ((← fromHex bs).toList.map UInt8.toNat))]
  | ["vector", n] => return [← vector (← number n)]
  | _ => throw "invalid_command"

end Oracle

def main (args : List String) : IO UInt32 := do
  match Oracle.command args with
  | .ok rows =>
    for row in rows do IO.println row
    return 0
  | .error msg =>
    IO.println (Oracle.json [("error", Oracle.quote msg)])
    return 1
