import ChronologLedger.CrlEval

/- Test adapter for already encoded, well-typed conformance inputs. Decode the
   actual prefix stream so that fuel comparisons use the same expression tree,
   even when independent builders produce extensionally equivalent programs. -/
open ChronologLedger ChronologLedger.CRL

namespace Parity

def field (v : CborVal) (k : String) : Result CborVal :=
  match v.field? k with
  | some x => .ok x
  | none => .error "missing field"

def natural : CborVal → Result Nat
  | .uint n => .ok n
  | _ => .error "expected uint"

def raw : CborVal → Result ByteArray
  | .bytes b => .ok b
  | _ => .error "expected bytes"

def readTy : Nat → CborVal → Result Ty
  | 0, _ => .error "type depth"
  | d+1, v => do
    let .text tag ← field v "tag" | throw "type tag"
    match tag with
    | "bool" => return .bool
    | "u64" => return .u64
    | "u256" => return .u256
    | "bytes32" => return .bytes32
    | "bytes" => return .bytes (← natural (← field v "maxLen"))
    | "option" => return .option (← readTy d (← field v "inner"))
    | "vec" => return .vec (← readTy d (← field v "elem")) (← natural (← field v "maxLen"))
    | "record" | "variant" =>
      let .array pairs ← field v (if tag == "record" then "fields" else "cases") | throw "fields"
      let fs ← pairs.mapM fun pair => do
        let .array [.text name, t] := pair | throw "field"
        pure (name, ← readTy d t)
      return if tag == "record" then .record fs else .variant fs
    | _ => throw "unknown type"

abbrev Parser := StateT (List CborVal) (Except String)

def token : Parser CborVal := do
  let x :: xs ← get | throw "end of stream"
  set xs
  return x

def index : Parser Nat := do
  let .uint n ← token | throw "index"
  return n

def annotation : Parser Ty := do
  match readTy 9 (← token) with
  | .ok t => return t
  | .error e => throw e

set_option maxHeartbeats 1000000 in
def expr : Nat → Parser Expr
  | 0 => throw "expression depth"
  | d+1 => do
    let .text op ← token | throw "opcode"
    let child := expr d
    match op with
    | "litBool" =>
      let .bool b ← token | throw "bool"
      return .litBool b
    | "litU64" => return .litU64 (← index).toUInt64
    | "litBytes" | "litBytes32" | "litU256" =>
      let .bytes b ← token | throw "bytes"
      if op == "litU256" then return .litU256 (fromBigEndian b)
      if op == "litBytes32" then return .litBytes32 b
      return .litBytes b (← index)
    | "var" => return .var (← index)
    | "letBind" => return .letBind (← child) (← child)
    | "ite" => return .ite (← child) (← child) (← child)
    | "matchOption" => return .matchOption (← child) (← child) (← child)
    | "matchVariant" =>
      let x ← child
      let n ← index
      return .matchVariant x (← (List.range n).mapM fun _ => child)
    | "noneOf" => return .noneOf (← annotation)
    | "someOf" => return .someOf (← child)
    | "mkRecord" =>
      let t ← annotation
      let n ← index
      return .mkRecord t (← (List.range n).mapM fun _ => child)
    | "getField" => return .getField (← child) (← index)
    | "mkVariant" => return .mkVariant (← annotation) (← index) (← child)
    | "emptyVec" => return .emptyVec (← annotation) (← index)
    | "vecLen" => return .vecLen (← child)
    | "vecGet" => return .vecGet (← child) (← child)
    | "fold" => return .fold (← child) (← child) (← child)
    | "eq" => return .eq (← child) (← child)
    | "lt" => return .lt (← child) (← child)
    | "le" => return .le (← child) (← child)
    | "not" => return .not (← child)
    | "and" => return .and (← child) (← child)
    | "or" => return .or (← child) (← child)
    | "addChecked" => return .addChecked (← child) (← child)
    | "subChecked" => return .subChecked (← child) (← child)
    | "mulChecked" => return .mulChecked (← child) (← child)
    | "divFloor" => return .divFloor (← child) (← child)
    | "mulDivFloor" => return .mulDivFloor (← child) (← child) (← child)
    | "widenU64ToU256" => return .widenU64ToU256 (← child)
    | "sha256" => return .sha256 (← child)
    | "encodeCanonical" => return .encodeCanonical (← child)
    | "decodeDatum" => return .decodeDatum (← annotation) (← child)
    | "ctxTarget" => return .ctxTarget
    | "ctxRedeemer" => return .ctxRedeemer
    | "ctxLogId" => return .ctxLogId
    | "ctxDomainIdHash" => return .ctxDomainIdHash
    | "ctxTxId" => return .ctxTxId
    | "ctxAuthorityHeight" => return .ctxAuthorityHeight
    | "ctxEffectiveTimeMs" => return .ctxEffectiveTimeMs
    | "ctxInputs" => return .ctxInputs
    | "ctxRefInputs" => return .ctxRefInputs
    | "ctxOutputs" => return .ctxOutputs
    | "ctxResourceDeltas" => return .ctxResourceDeltas
    | "ctxCertifiedExports" => return .ctxCertifiedExports
    | "ctxSigners" => return .ctxSigners
    | "ctxHasCap" => return .ctxHasCap (← child) (← child)
    | "accept" => return .accept
    | "reject" => return .reject (← index).toUInt32
    | _ => throw "unknown opcode"

def program (v : CborVal) : Result Program := do
  let .array [.text "chronolog-crl-ast/v1", .uint 1, dt, rt, .array xs] := v | throw "program"
  let (body, []) ← (expr 64).run xs | throw "trailing operands"
  let datumTy ← readTy 9 dt
  let redeemerTy ← readTy 9 rt
  return { datumTy, redeemerTy, body }

def context (v : CborVal) : Result TransitionContext := do
  let .array [target, redeemerVal, targetDatumVal, .bytes logId, .bytes domainIdHash, .bytes txId,
    .uint authorityHeight, .uint effectiveTimeMs, .array inputs, .array refInputs, .array outputs,
    .array resourceDeltas, .array certifiedExports, .array ids, .array pairs] := v | throw "context"
  let caps ← pairs.mapM fun pair => do
    let .array [.bytes id, .bytes tag] := pair | throw "cap"
    pure (id, tag)
  let signers ← ids.mapM raw
  return {
    target, redeemerVal, targetDatumVal, logId, domainIdHash, txId, authorityHeight,
    effectiveTimeMs, inputs, refInputs, outputs, resourceDeltas, certifiedExports,
    signers, caps
  }

def evaluate (request : CborVal) : Result String := do
  let .array [.bytes ast, .bytes view, .uint limit] := request | throw "request"
  -- MAX_ENCODED_PROGRAM_BYTES, as in crl-ref checkProgram and the WASM check_program.
  unless ast.size ≤ 32768 do throw "invalid program"
  let p ← program (← decodeLedgerCbor ast)
  let c ← context (← decodeLedgerCbor view)
  let some e := checkProgram p | throw "invalid program"
  unless checkContext p c do throw "invalid context"
  let run := (plan e).run c [c.redeemerVal, c.targetDatumVal]
  let code ← match run.value with
    | .done .accept => pure "accept"
    | .done (.reject n) => pure ("predicate:rejected(" ++ toString n ++ ")")
    | _ => throw "unexpected result"
  let status := if run.steps > limit then "fuel:exhausted" else code
  return status ++ " " ++ toString (min limit run.steps)

def batch (input : ByteArray) : Result (List String) := do
  let .array requests ← decodeLedgerCbor input | throw "batch"
  requests.mapM evaluate

end Parity

def main : IO Unit := do
  let stdin ← IO.getStdin
  let input ← stdin.readBinToEnd
  match Parity.batch input with
  | .error e => throw (IO.userError e)
  | .ok rows => for row in rows do IO.println row
