import ChronologLedger
import Oracle.Tree

/-!
# The conformance oracle

It decides what the tests send it: a request is a ledger's rows and the facts to run on them, each with its
context, as canonical CBOR in hex, one per line of standard input. The rules in Rust get the same bytes
(`conformance/ledger-fixtures.ts`).
-/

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

/-- The conformance suites' signature double (`conformance/ledger-fixtures.ts` `fixtureSign`): the
    kernel takes any verifier, and this one needs no ML-DSA-65 in Lean. -/
def fixtureSignature (pk msg : ByteArray) := sha256 (pk ++ msg) ++ repeated (3309-32) 0
def fixtureVerify : VerifySignature := fun pk msg sig => fixtureSignature pk msg == sig

/-! ## Requests -/

/-- A fact to run, with what its ledger's rules say. -/
structure Step where
  payload : ByteArray
  atMs : Nat
  factId : Digest32
  /-- Chronolog's name of the request, from which come those of its effects. -/
  request : Digest32
  authorityCutMs : Nat
  revokedPrincipals : List PrincipalId
  roles : Table
  openPrograms : Bool
  maxFuel : Nat
  sources : List ImportSource

structure Request where
  state : LedgerState
  steps : List Step

/-- A row into the state. What a ledger starts from holds only these. -/
def readRowInto (s : LedgerState) (topic table : String) (k raw : ByteArray) : Result LedgerState := do
  let id ← fromHex (match topic.splitOn "/" with | [_, id] => id | _ => "")
  match table with
  | "objects" => return { s with objects := (← decodeAs Read.versionedObject raw) :: s.objects }
  | "balances" =>
    let amount := (raw.extract 32 48).data.toList.foldr (fun x n => x.toNat + 256 * n) 0
    let some n := checkedU256 amount | throw "oracle:row"
    unless raw == balanceRow n do throw "oracle:row"
    return { s with accounts := ((id, k), n) :: s.accounts }
  | "definitions" => return { s with definitions := (← decodeAs Read.descriptor raw) :: s.definitions }
  | "supply" => return { s with supply := (← decodeAs (Read.supply id) raw) :: s.supply }
  | "grants" => return { s with grants := ((id, k), ← decodeAs Read.grant raw) :: s.grants }
  | "units" =>
    let [mint] ← decodeAs (Read.record ["mintTxId"]) raw | throw "oracle:row"
    return { s with units := ((id, k), ← Read.digest mint) :: s.units }
  | "programs" => return { s with programs := (id, ← CRL.decodeProgram raw) :: s.programs }
  | _ => throw "oracle:row"

def pair {α β : Type} (f : CborVal → Result α) (g : CborVal → Result β) : CborVal → Result (α × β)
  | .array [a, b] => do return (← f a, ← g b)
  | _ => throw "oracle:request"

def readSource (v : CborVal) : Result ImportSource := do
  let .array [logId, domainId, committee] := v | throw "oracle:source"
  return { logId := ← Read.digest logId, domainId := ← Read.domainId domainId, committeeConfigHash := ← Read.digest committee }

def readMember (v : CborVal) : Result CommitteeMember := do
  let [key, weight] ← Read.record ["pubKey", "weight"] v | throw Read.invalid
  let key ← Read.bytes key
  unless key.size == 1952 do throw Read.invalid
  return ⟨principalId key, key, ← Read.u64 weight⟩

def readRow (v : CborVal) : Result ImportedRow := do
  match ← Read.kind v with
  | "object" =>
    let [_, o] ← Read.record ["kind", "object"] v | throw Read.invalid
    return .object (← Read.versionedObject o)
  | "account" =>
    let [_, p, r, n] ← Read.record ["kind", "principalId", "resourceId", "balance"] v | throw Read.invalid
    return .account (← Read.digest p, ← Read.digest r) (← Read.amount n)
  | "unused" =>
    let [_, a, i] ← Read.record ["kind", "actor", "importId"] v | throw Read.invalid
    return .unused (← Read.digest a) (← Read.digest i)
  | _ => throw Read.invalid

def readImport (v : CborVal) : Result LedgerImport := do
  let [attestation, certificate, committee, row, proof] ← Read.record ["attestation", "certificate", "committee", "row", "proof"] v | throw Read.invalid
  let [logId, domainId, contractHash, configHash, through, input, execution, root] ← Read.record ["logId", "domainId", "contractHash",
    "committeeConfigHash", "executedThroughMs", "executedInputFrontierHash", "executionFrontierHash", "domainStateRoot"] attestation
    | throw Read.invalid
  let [format, kind, config, bitmap, signatures] ← Read.record ["format", "qcKind", "committeeConfigHash", "signerBitmap", "signatures"]
    certificate | throw Read.invalid
  unless (← Read.text format) == "chronolog-settlement-qc/v1" && (← Read.text kind) == "execution" do throw Read.invalid
  let signatures ← Read.list Read.bytes signatures
  unless signatures.all (·.size == 3309) do throw Read.invalid
  return {
    attestation := ⟨← Read.digest logId, ← Read.domainId domainId, ← Read.digest contractHash, ← Read.digest configHash, ← Read.u64 through,
      ← Read.digest input, ← Read.digest execution, ← Read.digest root⟩
    certificate := { qcKind := .execution, committeeConfigHash := ← Read.digest config, signerBitmap := ← Read.bytes bitmap, signatures }
    committee := ← Read.list readMember committee, row := ← readRow row, proof := ← Read.bytes proof }

def readStep (v : CborVal) : Result Step := do
  let .array [payload, at_, fact, request, cut, revoked, roles, programs, fuel, sources] := v | throw "oracle:step"
  return {
    payload := ← Read.bytes payload, atMs := ← Read.u64 at_, factId := ← Read.digest fact, request := ← Read.digest request,
    authorityCutMs := ← Read.u64 cut, revokedPrincipals := ← Read.list Read.digest revoked, roles := ← Read.list (pair Read.digest Read.bytes) roles,
    openPrograms := ← Read.flag programs, maxFuel := ← Read.u64 fuel, sources := ← Read.list readSource sources }

def readRequest (raw : ByteArray) : Result Request := do
  let .array [logId, domainId, checkable, rows, steps] ← decodeLedgerCbor raw | throw "oracle:request"
  -- The size of a step is not in these rules yet, so they cannot say what such a ledger refuses
  if ← Read.flag checkable then throw "oracle:checkable"
  let .array rows := rows | throw "oracle:request"
  let state ← rows.foldlM (fun s row => do
    let .array [topic, table, k, v] := row | throw "oracle:row"
    readRowInto s (← Read.text topic) (← Read.text table) (← Read.bytes k) (← Read.bytes v)) { logId := ← Read.digest logId, domainId := ← Read.domainId domainId }
  return ⟨state, ← Read.list readStep steps⟩

/-- How the state of a ledger is committed to: Chronolog's tree, with room for any witness that fits in an import. -/
def tree : Commitment := StateTree.commitment StateTrees.wide

/-- The root of the state that a ledger starts from, or why its genesis is refused. Asked with the log's id, the
    domain, the creator's principal and the genesis as it is written. -/
def answerGenesis (raw : ByteArray) : Result String := do
  let .array [logId, domainId, creator, genesis] ← decodeLedgerCbor raw | throw "oracle:genesis"
  let place : Place := ⟨← Read.digest logId, ← Read.domainId domainId, ← Read.digest creator⟩
  match startLedger place (← Read.bytes genesis) with
  | .ok s => return json [("code", quote "accepted"), ("root", hx (← s.root tree))]
  | .error e => return json [("code", quote e)]

/-! ## Running them -/

/-- Chronolog's id of the effect that a request writes in a slot (`Effects.effectId`, from the request's name). -/
def Step.effectId (x : Step) (slot : String) : Digest32 :=
  match Effects.commit "effect" (fields [("request", .text (hex x.request)), ("slot", .text slot), ("generation", .uint 0)]) with
  | .ok id => Effects.hexBytes id
  | .error _ => ByteArray.empty

/-- What a fact brings: its transaction, the bytes of that, and what is to show the findings among its statements. -/
structure Brought where
  transaction : Transaction
  bytes : Nat
  evidence : List ByteArray

def readTransaction (v : CborVal) : Result Transaction := do
  let [intent, keys, statements, imports] ← Read.record ["intent", "keys", "statements", "imports"] v | throw Read.invalid
  let keys ← Read.list Read.bytes keys
  unless keys.all (·.size == 1952) do throw Read.invalid
  return ⟨← Read.transitionIntent intent, keys, ← Read.list Read.statement statements, ← Read.list readImport imports⟩

/-- Opens the payload. What costs too much by its bytes alone is not read, and what cannot be read counts its bytes. -/
def Step.open_ (x : Step) : Except (String × Nat) Brought :=
  let raw := decodeLedgerCbor x.payload >>= fun v => do
    let [t, evidence] ← Read.record ["transaction", "evidence"] v | throw Read.invalid
    return (← Read.bytes t, ← Read.list Read.bytes evidence)
  let bytes := match raw with
    | .ok (t, evidence) => bytesCost t.size evidence
    | .error _ => bytesCost x.payload.size []
  if x.maxFuel < bytes then .error ("bounds:exceeded", bytes)
  else match raw >>= fun (t, evidence) => do
      unless evidence.length ≤ maxStatements && evidence.all (·.size ≤ maxPartBytes) do throw Read.invalid
      return { transaction := ← decodePart readTransaction t, bytes := t.size, evidence : Brought } with
    | .ok b => .ok b
    | .error _ => .error (Read.invalid, bytes)

def Step.context (x : Step) (b : Brought) : BatchContext := {
  effectiveTimeMs := x.atMs, factId := x.factId, authorityCutMs := x.authorityCutMs,
  keys := b.transaction.keys.map fun k => (principalId k, k), revokedPrincipals := x.revokedPrincipals, caps := x.roles,
  openPrograms := x.openPrograms, remainingFuel := x.maxFuel, verify := fixtureVerify, commits := tree, effectId := x.effectId,
  statements := b.transaction.statements, sources := x.sources, imports := b.transaction.imports,
  findings := some ⟨b.evidence, fun _ _ _ => false⟩, bytes := b.bytes }

/-- One step's outcome, and the state after it. -/
def runStep (s : LedgerState) (x : Step) : Result (LedgerState × String) := do
  let row (s : LedgerState) (code : String) (stage fuel : Nat) (effects : List EffectIntent) : Result (LedgerState × String) := do
    let written ← effects.mapM fun e => do
      return json [("id", hx (x.effectId e.slot)), ("slot", quote e.slot), ("topic", quote e.topic), ("payload", hx (← encodeLedgerCbor e.payload))]
    pure (s, json [("code", quote code), ("stage", toString stage), ("fuel", toString fuel), ("root", hx (← s.root tree)),
      ("effects", array written)])
  match x.open_ with
  | .error (code, bytes) => row s code 0 bytes []
  | .ok b => match transition (x.context b) s b.transaction.intent with
    | .rejected code stage fuel => row s code stage fuel []
    | .accepted a => row a.next "accepted" 6 a.fuel (a.effects.map (·.2))

def runRequest (r : Request) : Result String := do
  let (_, rows) ← r.steps.foldlM (fun (s, rows) x => do
    let (t, row) ← runStep s x
    return (t, rows ++ [row])) (r.state, ([] : List String))
  return array rows

/-- A request whose every step is accepted: its transitions and what the last one did. -/
def runAccepted (r : Request) : Result (List TransitionIntent × Accepted) := do
  let (_, txs, last) ← r.steps.foldlM (fun (s, txs, _) x => do
    match x.open_ with
    | .error (code, _) => throw code
    | .ok b => match transition (x.context b) s b.transaction.intent with
      | .accepted a => pure (a.next, txs ++ [b.transaction.intent], some a)
      | .rejected code _ _ => throw code) (r.state, ([] : List TransitionIntent), (none : Option Accepted))
  let some a := last | throw "oracle:no_steps"
  return (txs, a)

/-! ## Encodings and ids -/

def principal (pk : ByteArray) : Result JsonFields := do
  if pk.size != 1952 then throw "invalid_public_key_length"
  return [("principalId", hx (principalId pk))]

/-- A decoded intent body, encoded again, with every id derived from it. -/
def describeTx (raw : ByteArray) : Result JsonFields := do
  let b ← decodeAs Read.intentBody raw
  let id ← txId b
  let outputs ← materialize b id
  return [("cbor", hx (← encodeLedgerCbor (encodeIntentBody b))), ("txId", hx id), ("planId", hx (← planId b)), ("sigPayload", hx (sigPayload b.logId b.domainId id)),
    ("objectIds", hexList (outputs.map (·.ref.objectId))), ("versions", array (outputs.map fun o => quote (toString o.ref.version))),
    ("objects", hexList (← outputs.mapM fun o => encodeLedgerCbor o.encode))]

def describeStatement (raw : ByteArray) : Result JsonFields := do
  let s ← decodeAs Read.statement raw
  return [("digest", hx (← statementDigest s.core))]

def escrowRef : Result JsonFields := do
  return [("ref", hx (← escrow.ref)), ("program", hx (← escrow.encode)), ("agreementType", hx escrowAgreementType)]

def programRef (p : CRL.Program) : Result JsonFields := do return [("ref", hx (← p.ref)), ("program", hx (← p.encode))]

/-- The guards of posts and of checked vaults, given that of requests and tickets. -/
def checkedRefs (notesRef : Digest32) : Result JsonFields := do
  let posts := postsGuard notesRef
  let vault := checkedVaultGuard notesRef (← posts.ref)
  return [("posts", hx (← posts.encode)), ("checkedVault", hx (← vault.encode))]

/-- O3: the effect ids and effects digest of the request's last transition under
    `{logId: 11×32, topic: application, partition: public, author: ab×32, commandId}`. -/
def effectsCheck (r : Request) : Result (List String) := do
  let (_, a) ← runAccepted r
  ["release-1", "release-2"].mapM fun commandId => do
    let r : Effects.Request := ⟨String.ofList (List.replicate 64 '1'), "public", String.join (List.replicate 32 "ab"), commandId⟩
    let effects := a.effects.map (·.2)
    let ids ← effects.mapM fun e => Effects.effectId r e.slot
    let payloads ← effects.mapM fun e => encodeLedgerCbor e.payload
    return json [("commandId", quote commandId), ("requestKey", quote (← Effects.requestKey r)),
      ("slots", array (effects.map fun e => quote e.slot)), ("payloads", hexList payloads),
      ("effectIds", array (ids.map quote)), ("effectsDigest", hx (← Effects.effectsDigest r effects))]

/-! ## Exports (GV-18): the evidence layer over the state a request leaves -/

def status {α : Type} : Result α → String
  | .error msg => msg
  | .ok _ => "accepted"

def auth : AuthorityLink := ⟨1, fixed 14, fixed 15⟩

/-- A final authored-crdt cut through `time` over `txs`, named by the finality certificate
    reference `certificate` (a fixture: Lean never encodes a certificate): the coverage frontier
    an export's claim names. -/
def cutFrontier (s : LedgerState) (txs : List TransitionIntent) (certificate : Digest32) (time : Nat) (prev : Root := none) :
    Result InputFrontier := do
  let ids ← txs.mapM fun tx => return sha256 (← encodeLedgerCbor (.array [encodeIntentBody tx.body, byteStrings tx.signatures]))
  let commitment ← inputCommitment ids
  pure
    { kind := .finalCut (some (fixed 21)) certificate time prev, logId := s.logId, domainId := s.domainId,
      orderingMode := .authoredCrdt, inputCommitment := commitment, factCount := txs.length, authorityLink := auth }

def committee : CommitteeConfig :=
  ([1,2,3,4] : List UInt8).map (fun n => CommitteeMember.mk (principalId (key n)) (key n) 1)
    |>.mergeSort (fun a b => !bytesLT b.principalId a.principalId)

def commitCertificate (i : InputFrontier) : Result (QcContext × SettlementQC) := do
  let .finalCut (some contract) certificate throughMs prev := i.kind | throw "input:final_cut_required"
  let ctx : QcContext := ⟨i.logId, i.domainId, contract, throughMs⟩
  let cfg ← committeeConfigHash committee
  let signable := Signable.commit certificate (← inputFrontierHash i) prev
  let digest ← signableDigest ctx cfg signable
  let q : SettlementQC := {
    qcKind := .commit
    committeeConfigHash := cfg
    signerBitmap := ByteArray.empty.push 7
    signatures := (committee.take 3).map fun m => fixtureSignature m.pubKey digest
  }
  verifySettlementQC fixtureVerify signable cfg q committee ctx ctx
  return (ctx, q)

/-- An export of the record at `fixed 40` from the state the request's last transition leaves. The
    tree is that state's tables and the record's entry at `objects/<stateKey>`.
    `code`: its execution root is authenticated by nothing (export:unauthenticated_execution_root).
    `openings`: authenticated by local replay of the tail cut, so `verifyOpening` runs; each case
    breaks one binding: `honest` (accepted), `domain` (record domainId "other"), `object` (record
    objectId `fixed 41` stored under the state key), `no-export-id` (datum without exportId), each
    export:core_binding_mismatch, and `absent` (the record left out of the tree:
    export:bad_prolly_proof). -/
def exportCheck (r : Request) : Result JsonFields := do
  let (txs, a) ← runAccepted r
  let some tx := txs.getLast? | throw "oracle:no_steps"
  let s := a.next
  let id ← txId tx.body
  let tail ← cutFrontier s [tx] (fixed 42) 300 (some (fixed 41))
  let (ctx, qc) ← commitCertificate tail
  let payload := fields [("txId", .bytes id)]
  let stateKey := fixed 40
  let core : CertifiedExportCore := ⟨s.logId, s.domainId, "ledger", "escrow-released",
    some (fixed 44), none, ← exportPayloadDigest payload, none, none, stateKey, true⟩
  let exported ← exportId (encodeExportCore core)
  let record : VersionedObject := {
    ref := ⟨stateKey, 0⟩, domainId := s.domainId, ownership := .immutable, resources := [],
    datum := ← encodeLedgerCbor (fields [("exportId", .bytes exported)]),
    originLogId := s.logId, originDomainId := s.domainId, createdTxId := id }
  let base ← Prolly.tableEntries (← s.tables)
  let evidence := fun (name : String) (replay : Bool) => do
    let r := match name with
      | "domain" => { record with domainId := "other" }
      | "object" => { record with ref := ⟨fixed 41, 0⟩ }
      | "no-export-id" => { record with datum := ByteArray.empty.push 0xa0 }
      | _ => record
    let bytes ← encodeLedgerCbor r.encode
    let entries := if name == "absent" then base else base ++ [Prolly.entry "objects" stateKey bytes]
    let root ← Prolly.root entries
    let e ← executionFor tail root a.fuel
    let subject : ClaimSubject := {
      logId := s.logId, domainId := s.domainId, contractHash := some ctx.contractHash, programHash := fixed 29,
      configHash := fixed 30, bindingSealed := true, authorityCutMs := 1, authorityRoot := auth.authorityRoot,
      domainStateRoot := root, claimedOutputDigest := core.payloadDigest, certifiedExportId := some exported }
    let cert := InputCertification.quorum (← encodeLedgerCbor (encodeInputFrontier tail))
      (← encodeLedgerCbor (encodeSettlementQC qc))
    let bundle : ClaimBundle := { subject, coverage := tail, execution := some e, certifiedFrontier := ⟨tail, cert, none⟩ }
    let x : CertifiedExport := ⟨core, exported, some payload, bundle, qc, none, ⟨entries, r⟩⟩
    let policy : ExportPolicy := {
      source := ctx, committee, verify := fixtureVerify, allowExecutionQC := true,
      replay := if replay then some fun i => executionFor i root a.fuel else none,
      destinationLog := fixed 31, destinationDomain := "import", referenceTimeMs := 300 }
    pure (x, policy)
  let attempt := fun (name : String) (replay : Bool) => do
    let (x, policy) ← evidence name replay
    pure (status (verifyCertifiedExport policy x))
  let openings ← ["honest", "domain", "object", "no-export-id", "absent"].mapM fun name =>
    return (name, quote (← attempt name true))
  return [("code", quote (← attempt "honest" false)), ("actualRoot", hx (← s.root Prolly.commitment)), ("txId", hx id), ("openings", json openings)]

def qcFields (weights bitmap : List Nat) : JsonFields :=
  let ok := weightedQuorum weights bitmap
  let code := if bitmap.length != (weights.length + 7) / 8 then "qc:bitmap_length"
    else if !canonicalBitmap weights.length bitmap then "qc:nonzero_bitmap_padding"
    else if !ok then "qc:insufficient_weight" else "accepted"
  [("signedWeight", toString (signedWeight weights bitmap)), ("totalWeight", toString weights.sum),
    ("accepted", toString ok), ("code", quote code)]

/-- One line per tree vector: the root and height Lean computes, and whether both match the
    published ones. -/
def prollyCheck : List String := Prolly.vectors.map fun (name, entries, expected, expectedHeight) =>
  let actual := Prolly.rootHex entries
  let height := Prolly.height entries
  json [("vector", quote name), ("root", quote actual), ("height", toString height),
    ("matches", toString (actual == expected && height == expectedHeight))]

/-- Whether a proof shows that the entry of a key in the tree with a root is a value, or that none is. -/
def proofVerdict (raw : ByteArray) : Result Bool := do
  let .array [root, key, value, proof] ← decodeLedgerCbor raw | throw "oracle:request"
  let (root, key, value, proof) := (← Read.digest root, ← Read.bytes key, ← Read.opt Read.bytes value, ← Read.bytes proof)
  return (Prolly.readProof proof >>= Prolly.checkProof root key value).toBool

/-- What takes only arguments. -/
def command (args : List String) : Result (List String) := do
  match args with
  | ["principal", pk] => return [json (← principal (← fromHex pk))]
  | ["escrow-ref"] => return [json (← escrowRef)]
  | ["vault-ref"] => return [json (← programRef vaultGuard)]
  | ["vesting-ref"] => return [json (← programRef vesting)]
  | ["treasury-ref"] => return [json (← programRef treasury)]
  | ["motion-ref"] => return [json (← programRef motion)]
  | ["hold-ref"] => return [json (← programRef hold)]
  | ["person-ref"] => return [json (← programRef person)]
  | ["office-ref"] => return [json (← programRef office)]
  | ["offer-ref"] => return [json (← programRef offer)]
  | ["order-ref"] => return [json (← programRef order)]
  | ["checked-refs", notes] => return [json (← checkedRefs (← fromHex notes))]
  | ["prolly-check"] => pure prollyCheck
  | ["weighted-qc"] =>
    return [json [("bitmaps", json (([14,1,3,19] : List Nat).map fun b =>
      (hex (ByteArray.empty.push b.toUInt8), json (qcFields [4,1,1,1] [b]))))]]
  | ["weighted-qc", ws, bs] =>
    let weights ← (ws.splitOn ",").mapM number
    return [json (qcFields weights ((← fromHex bs).toList.map UInt8.toNat))]
  | _ => throw "invalid_command"

/-- What reads one hex value per line of standard input. -/
def lineCommand (name : String) (raw : ByteArray) : Result (List String) := do
  match name with
  | "run" => return [← runRequest (← readRequest raw)]
  | "genesis" => return [← answerGenesis raw]
  | "tx" => return [json (← describeTx raw)]
  | "statement" => return [json (← describeStatement raw)]
  | "effects-check" => effectsCheck (← readRequest raw)
  | "proof-check" => return [toString (← proofVerdict raw)]
  | "tree-root" | "tree-get" | "tree-edit" => return [← StateTrees.request name raw]
  | "export-check" => return [json (← exportCheck (← readRequest raw))]
  | _ => throw "invalid_command"

end Oracle

def finish : Result (List String) → IO UInt32
  | .ok rows => do
    for row in rows do IO.println row
    return 0
  | .error msg => do
    IO.println (Oracle.json [("error", Oracle.quote msg)])
    return 1

def main (args : List String) : IO UInt32 := do
  if let ["tree-check", file] := args then return ← finish (.ok [Oracle.StateTrees.check (← IO.FS.readFile file)])
  if let ["tree-cases", file] := args then return ← finish (.ok [Oracle.StateTrees.cases (← IO.FS.readFile file)])
  let [name] := args | finish (Oracle.command args)
  unless ["run", "genesis", "tx", "statement", "effects-check", "proof-check", "export-check", "tree-root", "tree-get", "tree-edit"].contains name do return ← finish (Oracle.command args)
  let input ← (← IO.getStdin).readToEnd
  for line in (input.splitOn "\n").filter (· ≠ "") do
    let code ← finish (do Oracle.lineCommand name (← Oracle.fromHex line))
    unless code == 0 do return code
  return 0
