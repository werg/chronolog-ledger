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
/-- escrow_v1's CAS reference, as crl-ref `programRef(escrow_v1)` computes it. -/
def escrowRef : Digest32 := match escrow_v1.ref with
  | .ok r => r
  | .error _ => ByteArray.empty
def shared := OwnershipGuard.sharedByPredicate "escrow" escrowRef (fixed 11)
def aliceRef : ObjectRef := ⟨fixed 12, 0⟩
def agreementRef : ObjectRef := ⟨fixed 13, 0⟩
def auth : AuthorityLink := ⟨1, fixed 14, fixed 15⟩
def runPredicate := escrowInterpreter escrowRef
def hundred : U256 := ⟨100, by decide⟩
def money (q : U256) : List ResourceEntry := [⟨usd,q⟩]

def agreement (deadline : Nat) : Result SignedBilateralAgreement := do
  let core : BilateralAgreementCore := ⟨sha256 "doc_v1".toUTF8, none, alice, bob, none,
    logId, "escrow", 1, usd, hundred, deadline⟩
  let id ← agreementDigest core
  return ⟨core, id, fixtureSignature (key 1) id, fixtureSignature (key 2) id⟩

def config (a : SignedBilateralAgreement) (time : Nat) : BatchContext :=
  { logId, domainId := "escrow", factId := fixed 16,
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
  { logId, domainId := "escrow", authorityCutMs := 1, requiredSigners := [alice],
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

def qcFields (weights bitmap : List Nat) : JsonFields :=
  let ok := weightedQuorum weights bitmap
  let code := if bitmap.length != (weights.length + 7) / 8 then "qc:bitmap_length"
    else if !canonicalBitmap weights.length bitmap then "qc:nonzero_bitmap_padding"
    else if !ok then "qc:insufficient_weight" else "accepted"
  [("signedWeight", toString (signedWeight weights bitmap)), ("totalWeight", toString weights.sum),
    ("accepted", toString ok), ("code", quote code)]

def resultFields (res : TransitionResult) : Result JsonFields := do
  return [("accepted", toString (res.code == "accepted")), ("code", quote res.code),
    ("fuel", toString res.fuel), ("tablesRoot", hx (← tablesRoot res.state)),
    ("effects", array (res.state.intentions.map fun e => quote e.topic))]

def requireAccepted (res : TransitionResult) : Result LedgerState := do
  match res with
  | .accepted s _ _ => return s
  | .rejected _ e _ => throw e

def escrowCheck (action : String) (now deadline : Nat) (options : List String) : Result JsonFields := do
  let a ← agreement deadline
  let s ← genesis a
  let init ← fund a
  let c := config a (if action == "Init" then now else 200)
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
  let ctx := { c with effectiveTimeMs := now, factId := fixed 17 }
  let post := transition runPredicate ctx pre tx
  return [("before", hx (← tablesRoot pre)), ("txId", hx (← txId tx.body))] ++ (← resultFields post)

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
    authorityLogId := logId, revocationKey := fixed 72, minAuthorityCutMs := 1 }

def signAs (b : IntentBody) : Result TransitionIntent := do
  let msg := sigPayload b.logId b.domainId (← txId b)
  let keyOf := fun p => if p == alice then key 1 else if p == bob then key 2 else key 3
  return ⟨b, b.requiredSigners.map fun p => fixtureSignature (keyOf p) msg⟩

/-- Cases: `granted` (cap bound to this escrow and agreement), `unbound` (no bindings),
    `no-cap`, `other-target`, `other-agreement`, `quantitative` (a 50-unit quantitative cap),
    `buyer` and `buyer-quantitative` (the buyer also signs, so no grant applies), and
    `delta-cap-first`: an expired MintCap authorizes a mint delta while the Release redeemer does
    not decode, so the authorization check and the upgrade's decode both fail.
    O2 boundaries, each on the `granted` Release at effectiveTimeMs 300 and authority cut 1:
    `until-at`/`until-before` (validUntilMs 300/299), `from-at`/`from-after` (validFromMs 300/301),
    `expires-at`/`expires-before` (the cap's expiresAtMs 300/299), `cut-expiry-at`/`cut-expiry-below`
    (expiresAtAuthorityCutMs 1/0), `min-cut-above` (minAuthorityCutMs 2) and `cut-mismatch` (the
    intent's authorityCutMs 2 against the configured 1). -/
def arbiterCheck (name : String) : Result JsonFields := do
  let a ← arbiterAgreement
  let s ← genesis a
  let c := { config a 200 with keys := [(alice, key 1), (bob, key 2), (carol, key 3)] }
  let init ← fund a
  let funded ← requireAccepted (transition runPredicate c s init)
  let escrow ← firstRef init
  let fifty : U256 := ⟨50, by decide⟩
  let bound := releaseCap (some escrow.objectId) (some a.agreementDigest) none
  let cap ← match name with
    | "granted" | "buyer" | "until-at" | "until-before" | "from-at" | "from-after" | "cut-mismatch" =>
      pure (some bound)
    | "expires-at" => pure (some { bound with expiresAtMs := some 300 })
    | "expires-before" => pure (some { bound with expiresAtMs := some 299 })
    | "cut-expiry-at" => pure (some { bound with expiresAtAuthorityCutMs := some 1 })
    | "cut-expiry-below" => pure (some { bound with expiresAtAuthorityCutMs := some 0 })
    | "min-cut-above" => pure (some { bound with minAuthorityCutMs := 2 })
    | "unbound" => pure (some (releaseCap none none none))
    | "no-cap" => pure none
    | "other-target" => pure (some (releaseCap (some (fixed 77)) none none))
    | "other-agreement" => pure (some (releaseCap none (some (fixed 78)) none))
    | "quantitative" | "buyer-quantitative" => pure (some (releaseCap none none (some (fifty, fifty))))
    | "delta-cap-first" => pure (some { releaseCap none none none with spec := .mint [usd], expiresAtMs := some 1 })
    | _ => throw "invalid_case"
  let capObject : VersionedObject := {
    ref := releaseCapRef, domainId := "escrow", ownership := .ownedByPrincipal carol, resources := [],
    datum := ByteArray.empty.push 0xf6, capability := cap, originLogId := logId,
    originDomainId := "escrow", createdTxId := fixed 0 }
  let pre := if cap.isSome then { funded with objects := capObject :: funded.objects } else funded
  let buyerSigns := name == "buyer" || name == "buyer-quantitative"
  let signers := ([carol] ++ if buyerSigns then [alice] else []).mergeSort (fun x y => !bytesLT y x)
  let deltaFirst := name == "delta-cap-first"
  let validFrom : Option Nat := match name with | "from-at" => some 300 | "from-after" => some 301 | _ => none
  let validUntil : Option Nat := match name with | "until-at" => some 300 | "until-before" => some 299 | _ => none
  let data ← encodeLedgerCbor (if deltaFirst then .uint 7 else (EscrowRedeemer.release true).encode)
  let tx ← signAs { body escrow [output (.ownedByPrincipal bob) hundred] with
    requiredSigners := signers
    readOnlyRefs := [.object agreementRef] ++ (if cap.isSome then [.object releaseCapRef] else [])
    resourceDeltas := if deltaFirst then [⟨⟨usd, ⟨1, by decide⟩⟩, .mint, releaseCapRef⟩] else []
    redeemersByTarget := [⟨.input 0, data, 20000⟩]
    authorityCutMs := if name == "cut-mismatch" then 2 else 1
    declaredBounds := { maxFuel := 20000, validFromMs := validFrom, validUntilMs := validUntil } }
  let ctx := { c with effectiveTimeMs := 300, factId := fixed 17 }
  return [("case", quote name), ("carol", hx carol), ("txId", hx (← txId tx.body))] ++
    (← resultFields (transition runPredicate ctx pre tx))

/-- O12, a capability exercised for an amount of 0 (`capability:zero_amount`). Carol holds the cap
    at `fixed 70`; the coin at `fixed 73` holds `amount` USD. `capped-zero` spends a 0-USD coin of
    Alice's through a quantitatively capped SpendCap (5/5) as a read-only ref (the case that once
    demanded the cap be consumed), `capped-zero-consumed` the same with the cap consumed,
    `uncapped-zero` through an uncapped SpendCap ref; `capped-one` spends 1 USD through a consumed
    1/1 SpendCap (exhausting it) and `uncapped-one` through the uncapped ref, both accepted;
    `mint-zero` spends a 1-USD coin of Carol's and mints 0 USD through an uncapped MintCap ref.
    Holder precedence: `mint-unheld-expired` mints 1 USD through an expired MintCap that Alice holds
    and does not sign for (held is checked first: `capability:scope_violation`); `spend-unheld`
    spends Alice's 1 USD through a SpendCap Bob holds and does not sign for (no cap applies:
    `auth:missing_owner_signature`).
    Continuations (Spec 03 §1.5, Stage 4), each spending Alice's 1 USD through a consumed SpendCap:
    `uncapped-retire` (uncapped, no successor) and `capped-retire` (5/5, no successor) accepted;
    `capped-exact` (successor 4/5), `capped-attenuated` (successor 3/4) accepted;
    `capped-over-residual` (successor 5/5, residual 4) and `capped-per-tx-above` (successor 4/6)
    `conservation:capability_mismatch`. -/
def capCheck (name : String) : Result JsonFields := do
  let a ← arbiterAgreement
  let s ← genesis a
  let c := { config a 300 with keys := [(alice, key 1), (bob, key 2), (carol, key 3)], factId := fixed 16 }
  let zero : U256 := ⟨0, by decide⟩
  let one : U256 := ⟨1, by decide⟩
  let five : U256 := ⟨5, by decide⟩
  let spendCap := fun (q : Option (U256 × U256)) =>
    { releaseCap none none q with spec := .spend alice [usd] none }
  let (cap, consumed, amount) ← match name with
    | "capped-zero" => pure (spendCap (some (five, five)), false, zero)
    | "capped-zero-consumed" => pure (spendCap (some (five, five)), true, zero)
    | "uncapped-zero" => pure (spendCap none, false, zero)
    | "capped-one" => pure (spendCap (some (one, one)), true, one)
    | "uncapped-one" => pure (spendCap none, false, one)
    | "mint-zero" => pure ({ releaseCap none none none with spec := .mint [usd] }, false, one)
    | "mint-unheld-expired" => pure ({ releaseCap none none none with spec := .mint [usd], expiresAtMs := some 1 }, false, one)
    | "spend-unheld" => pure (spendCap none, false, one)
    | "uncapped-retire" => pure (spendCap none, true, one)
    | "capped-retire" | "capped-exact" | "capped-attenuated" | "capped-over-residual" | "capped-per-tx-above" =>
      pure (spendCap (some (five, five)), true, one)
    | _ => throw "invalid_case"
  let amountOf : Nat → U256 := fun n => if h : n < 2^256 then ⟨n, h⟩ else zero
  let successor : Option (Nat × Nat) := match name with
    | "capped-exact" => some (4, 5)
    | "capped-attenuated" => some (3, 4)
    | "capped-over-residual" => some (5, 5)
    | "capped-per-tx-above" => some (4, 6)
    | _ => none
  let mint := name == "mint-zero" || name == "mint-unheld-expired"
  let capHolder := if name == "mint-unheld-expired" then alice else if name == "spend-unheld" then bob else carol
  let coinRef : ObjectRef := ⟨fixed 73, 0⟩
  let capObject : VersionedObject := {
    ref := releaseCapRef, domainId := "escrow", ownership := .ownedByPrincipal capHolder, resources := [],
    datum := ByteArray.empty.push 0xf6, capability := some cap, originLogId := logId,
    originDomainId := "escrow", createdTxId := fixed 0 }
  let owner := if mint then carol else alice
  let coinMoney := if amount.val == 0 then [⟨usd, zero⟩] else money amount
  let coin := { capObject with ref := coinRef, ownership := .ownedByPrincipal owner, resources := coinMoney, capability := none }
  let pre := { s with objects := capObject :: coin :: s.objects }
  let paidMoney := if amount.val == 0 then [] else money amount
  let paid := { output (.ownedByPrincipal bob) amount with resources := paidMoney }
  let continued : List ProposedObject := match successor with
    | some (left, perTx) =>
      [{ identity := .successor 0, ownership := .ownedByPrincipal carol, resources := [],
         datum := ByteArray.empty.push 0xf6,
         capability := some { cap with quantitativeCap := some (amountOf left, amountOf perTx) } }]
    | none => []
  let tx ← signAs { body coinRef ([paid] ++ continued) with
    requiredSigners := [carol]
    consumedInputs := (if consumed then [releaseCapRef] else []) ++ [coinRef]
    readOnlyRefs := if consumed then [] else [.object releaseCapRef]
    resourceDeltas := if mint then [⟨⟨usd, if name == "mint-zero" then zero else one⟩, .mint, releaseCapRef⟩] else [] }
  return [("case", quote name), ("txId", hx (← txId tx.body))] ++ (← resultFields (transition runPredicate c pre tx))

/-- O3: the effect ids and effects digest of GV-10's release (one `escrow.released` intention) under
    the request `{logId: 11×32, topic: application, partition: public, author: ab×32, commandId}`,
    for commandId `release-1` and `release-2`. -/
def effectsCheck : Result (List String) := do
  let a ← agreement 500
  let s ← genesis a
  let init ← fund a
  let funded ← requireAccepted (transition runPredicate (config a 200) s init)
  let tx ← spend (← firstRef init) (.release false) (.ownedByPrincipal bob) false none
  let released ← requireAccepted (transition runPredicate { config a 300 with factId := fixed 17 } funded tx)
  let effects := released.intentions
  ["release-1", "release-2"].mapM fun commandId => do
    let logId := String.ofList (List.replicate 64 '1')
    let author := String.join (List.replicate 32 "ab")
    let r : Effects.Request := ⟨logId, "public", author, commandId⟩
    let ids ← effects.mapM fun e => Effects.effectId r e.slot
    let payloads ← effects.mapM fun e => encodeLedgerCbor e.payload
    return json [("commandId", quote commandId), ("requestKey", quote (← Effects.requestKey r)),
      ("slots", array (effects.map fun e => quote e.slot)), ("payloads", hexList payloads),
      ("effectIds", array (ids.map quote)), ("effectsDigest", hx (← Effects.effectsDigest r effects))]

def status {α : Type} : Result α → String
  | .error msg => msg
  | .ok _ => "accepted"

/-- A final authored-crdt cut through `time` over `txs`, named by the finality certificate
    reference `certificate` (a fixture: Lean never encodes a certificate): the coverage frontier
    an export's claim names. -/
def cutFrontier (txs : List TransitionIntent) (certificate : Digest32) (time : Nat) (prev : Root := none) :
    Result InputFrontier := do
  let ids ← txs.mapM fun tx => return sha256 (← encodeLedgerCbor (.array [encodeIntentBody tx.body, byteStrings tx.signatures]))
  let commitment ← inputCommitment ids
  pure
    { kind := .finalCut (some (fixed 21)) certificate time prev, logId, domainId := "escrow",
      orderingMode := .authoredCrdt, inputCommitment := commitment, factCount := txs.length, authorityLink := auth }

def committee : CommitteeConfig :=
  ([1,2,3,4] : List UInt8).map (fun n => CommitteeMember.mk (principalId (key n)) (key n) 1)
    |>.mergeSort (fun a b => !bytesLT b.principalId a.principalId)

def commitCertificate (i : InputFrontier) : Result (QcContext × SettlementQC) := do
  let .finalCut (some contract) certificate throughMs prev := i.kind | throw "input:final_cut_required"
  let ctx : QcContext := ⟨logId, "escrow", contract, throughMs⟩
  let cfg ← committeeConfigHash committee
  let signable := Signable.commit certificate (← inputFrontierHash i) prev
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
  let first ← cutFrontier [init] (fixed 41) 200
  let _ ← commitCertificate first
  let pay ← spend (← firstRef init) (.release false) (.ownedByPrincipal bob)
  let tail ← cutFrontier [pay] (fixed 42) 300 (some (fixed 41))
  let (ctx, qc) ← commitCertificate tail
  let funded ← requireAccepted (transition runPredicate c s init)
  let paid := transition runPredicate { c with effectiveTimeMs := 300, factId := fixed 17 } funded pay
  let actual ← executionFor tail (← tablesRoot paid.state) paid.fuel
  let some obj := paid.state.objects.find? (·.ownership == .ownedByPrincipal bob)
    | throw "missing_payout"
  let payload := fields [("agreementDigest", .bytes a.agreementDigest), ("beneficiary", .bytes bob)]
  let core : CertifiedExportCore := ⟨logId, "escrow", "ledger", "escrow-released",
    some a.core.documentDigest, none, ← exportPayloadDigest payload, none, none, obj.ref.objectId, false⟩
  let id ← exportId (encodeExportCore core)
  let fake := { obj with datum := ← encodeLedgerCbor (fields [("exportId", .bytes id)]) }
  let forged := { paid.state with objects := [fake] }
  let e ← executionFor tail (← tablesRoot forged) paid.fuel
  let subject : ClaimSubject := {
    logId, domainId := "escrow", contractHash := some ctx.contractHash, programHash := escrowRef,
    configHash := fixed 30, bindingSealed := true, authorityCutMs := 1, authorityRoot := auth.authorityRoot,
    domainStateRoot := e.domainStateRoot, claimedOutputDigest := core.payloadDigest, certifiedExportId := some id }
  let cert := InputCertification.quorum (← encodeLedgerCbor (encodeInputFrontier tail))
    (← encodeLedgerCbor (encodeSettlementQC qc))
  let bundle : ClaimBundle := {
    subject
    coverage := tail
    execution := some e
    certifiedFrontier := ⟨tail, cert, none⟩
  }
  let opening : ExportOpening := ⟨← tableEntries forged, fake⟩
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
    ("actualRoot", hx actual.domainStateRoot), ("unrelatedRoot", hx e.domainStateRoot)]

/-- GV-18's opening cases: an export of the record at `fixed 40`, authenticated by local replay of
    the tail cut, so `verifyOpening` runs. The tree is GV-10's tables plus the record's entry at
    `objects/<stateKey>`; each case breaks one binding:
    `honest` (accepted), `domain` (record domainId "other"), `object` (record objectId `fixed 41`
    stored under the state key), `no-export-id` (datum without exportId), each
    export:core_binding_mismatch, and `absent` (the record left out of the tree:
    export:bad_prolly_proof). -/
def openingExample (a : SignedBilateralAgreement) (s : LedgerState) (c : BatchContext) : Result JsonFields := do
  let init ← fund a
  let pay ← spend (← firstRef init) (.release false) (.ownedByPrincipal bob)
  let tail ← cutFrontier [pay] (fixed 42) 300 (some (fixed 41))
  let (ctx, qc) ← commitCertificate tail
  let funded ← requireAccepted (transition runPredicate c s init)
  let paid := transition runPredicate { c with effectiveTimeMs := 300, factId := fixed 17 } funded pay
  let payload := fields [("agreementDigest", .bytes a.agreementDigest), ("beneficiary", .bytes bob)]
  let stateKey := fixed 40
  let core : CertifiedExportCore := ⟨logId, "escrow", "ledger", "escrow-released",
    some a.core.documentDigest, none, ← exportPayloadDigest payload, none, none, stateKey, false⟩
  let id ← exportId (encodeExportCore core)
  let record : VersionedObject := {
    ref := ⟨stateKey, 0⟩, domainId := "escrow", ownership := .immutable, resources := [],
    datum := ← encodeLedgerCbor (fields [("exportId", .bytes id)]),
    originLogId := logId, originDomainId := "escrow", createdTxId := ← txId pay.body }
  let base ← tableEntries paid.state
  let attempt := fun (name : String) => do
    let r := match name with
      | "domain" => { record with domainId := "other" }
      | "object" => { record with ref := ⟨fixed 41, 0⟩ }
      | "no-export-id" => { record with datum := ByteArray.empty.push 0xa0 }
      | _ => record
    let bytes ← encodeLedgerCbor r.encode
    let entries := if name == "absent" then base else base ++ [Prolly.entry "objects" stateKey bytes]
    let root ← Prolly.root entries
    let e ← executionFor tail root paid.fuel
    let subject : ClaimSubject := {
      logId, domainId := "escrow", contractHash := some ctx.contractHash, programHash := escrowRef,
      configHash := fixed 30, bindingSealed := true, authorityCutMs := 1, authorityRoot := auth.authorityRoot,
      domainStateRoot := root, claimedOutputDigest := core.payloadDigest, certifiedExportId := some id }
    let cert := InputCertification.quorum (← encodeLedgerCbor (encodeInputFrontier tail))
      (← encodeLedgerCbor (encodeSettlementQC qc))
    let bundle : ClaimBundle := { subject, coverage := tail, execution := some e, certifiedFrontier := ⟨tail, cert, none⟩ }
    let x : CertifiedExport := ⟨core, id, some payload, bundle, qc, none, ⟨entries, r⟩⟩
    let policy : ExportPolicy := {
      source := ctx, committee, verify := fixtureVerify, replay := some fun i => executionFor i root paid.fuel,
      destinationLog := fixed 31, destinationDomain := "import", referenceTimeMs := 300 }
    pure (status (verifyCertifiedExport policy x), root)
  let cases := ["honest", "domain", "object", "no-export-id", "absent"]
  let results ← cases.mapM fun name => do return (name, ← attempt name)
  let codes := results.map fun (name, code, _) => quote name ++ ":" ++ quote code
  let some (_, _, honestRoot) := results.head? | throw "opening"
  return [("openings", "{" ++ String.intercalate "," codes ++ "}"), ("openingRoot", hx honestRoot),
    ("openingTxId", hx (← txId pay.body))]

set_option maxHeartbeats 800000 in
def scenario (n : Nat) : Result JsonFields := do
  let a ← agreement 500
  let c := config a 200
  let s ← genesis a
  let tx ← transfer false
  match n with
  | 1 => principal (key 1)
  | 2 => describeTx (← encodeLedgerCbor (encodeIntentBody (← transfer true).body))
  | 6 =>
    let first := transition runPredicate c s tx
    let revoked : AuthorityLink := ⟨2, fixed 23, fixed 24⟩
    let next :=
      { c with authority := revoked, keys := [(bob, key 2)], effectiveTimeMs := 300, factId := fixed 17 }
    let successor := { aliceRef with version := 1 }
    let attempt ← sign { body successor [output (.ownedByPrincipal bob) ⟨30, by decide⟩] with authorityCutMs := 2 }
    let second := transition runPredicate next first.state attempt
    return [("first", array [quote first.code]), ("second", array [quote second.code])]
  | 7 =>
    let result := transition runPredicate c s tx
    return (← resultFields result) ++ (← describeTx (← encodeLedgerCbor (encodeIntentBody tx.body)))
  | 8 =>
    let pre ← requireAccepted (transition runPredicate c s tx)
    let rejected := transition runPredicate c pre tx
    return [("before", hx (← tablesRoot pre))] ++ (← resultFields rejected)
  | 9 =>
    let init ← fund a
    return [("agreementDigest", hx a.agreementDigest), ("txId", hx (← txId init.body)),
      ("objectId", hx (← firstRef init).objectId)] ++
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
  | 18 => return (← unrelatedExample a s c) ++ (← openingExample a s c)
  | _ => throw "unknown_vector"


def vector (i : Nat) : Result String := do
  let name := (if i < 10 then "GV-0" else "GV-") ++ toString i
  return json (("id", quote name) :: (← scenario i))

/-- One line per tree vector: the root and height Lean computes, and whether both match the
    published ones. -/
def prollyCheck : List String := Prolly.vectors.map fun (name, entries, expected, expectedHeight) =>
  let actual := Prolly.rootHex entries
  let height := Prolly.height entries
  json [("vector", quote name), ("root", quote actual), ("height", toString height),
    ("matches", toString (actual == expected && height == expectedHeight))]

def command (args : List String) : Result (List String) := do
  match args with
  -- GV-03..05 and GV-14..17 tested removed shapes (authored order, settled batches, the batch
  -- fold's CAS interruption, collaborative domains, ledger checkpoints).
  | [] | ["all-vectors"] => [1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 18].mapM vector
  | ["principal"] => return [json (← scenario 1)]
  | ["principal", pk] => return [json (← principal (← fromHex pk))]
  | ["tx"] => return [json (← scenario 2)]
  | ["tx", bytes] => return [json (← describeTx (← fromHex bytes))]
  | ["escrow-check"] => (List.range 5).mapM fun i => vector (i+9)
  | "escrow-check" :: action :: now :: deadline :: opts =>
    let name := match action.toLower with
      | "init" => "Init"
      | "release" => "Release"
      | "refund" => "Refund"
      | _ => ""
    return [json (← escrowCheck name (← number now) (← number deadline) opts)]
  | ["arbiter-check", name] => return [json (← arbiterCheck name)]
  | ["cap-check", name] => return [json (← capCheck name)]
  | ["effects-check"] => effectsCheck
  | ["prolly-check"] => pure prollyCheck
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
