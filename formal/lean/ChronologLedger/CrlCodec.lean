import ChronologLedger.CrlEval
import ChronologLedger.Rules

/-!
# Decoding canonical CRL programs

crl-ref `decodeProgram`: a published program is accepted only when it type-checks and its bytes are
exactly the encoding of what they decode to.
-/

namespace ChronologLedger.CRL

open Read (invalid)

private def field (v : CborVal) (k : String) : Result CborVal :=
  match v.field? k with
  | some x => .ok x
  | none => .error invalid

def readTy : Nat → CborVal → Result Ty
  | 0, _ => .error invalid
  | d+1, v => do
    let .text tag ← field v "tag" | throw invalid
    match tag with
    | "bool" => return .bool
    | "u64" => return .u64
    | "u256" => return .u256
    | "bytes32" => return .bytes32
    | "outcome" => return .outcome
    | "bytes" => return .bytes (← Read.u32 (← field v "maxLen"))
    | "option" => return .option (← readTy d (← field v "inner"))
    | "vec" => return .vec (← readTy d (← field v "elem")) (← Read.u32 (← field v "maxLen"))
    | "record" => return .record (← pairs d (← field v "fields"))
    | "variant" => return .variant (← pairs d (← field v "cases"))
    | _ => throw invalid
where
  pairs (d : Nat) (v : CborVal) : Result (List (String × Ty)) := do
    let .array xs := v | throw invalid
    xs.mapM fun pair => do
      let .array [.text name, t] := pair | throw invalid
      return (name, ← readTy d t)

abbrev Parser := StateT (List CborVal) (Except String)

private def token : Parser CborVal := do
  let x :: xs ← get | throw invalid
  set xs
  return x

private def lift {α : Type} (r : Result α) : Parser α :=
  match r with
  | .ok a => return a
  | .error e => throw e

private def index : Parser Nat := do lift (Read.u32 (← token))
private def annotation : Parser Ty := do lift (readTy 33 (← token))
private def count : Parser Nat := do
  let n ← index
  if n ≤ 32 then return n else throw invalid

set_option maxHeartbeats 1000000 in
def readExpr : Nat → Parser Expr
  | 0 => throw invalid
  | d+1 => do
    let .text op ← token | throw invalid
    let child := readExpr d
    match op with
    | "litBool" => return .litBool (← lift (Read.flag (← token)))
    | "litU64" => return .litU64 (← lift (Read.u64 (← token))).toUInt64
    | "litU256" => return .litU256 (← lift (Read.amount (← token))).val
    | "litBytes32" => return .litBytes32 (← lift (Read.bytes (← token)))
    | "litBytes" => return .litBytes (← lift (Read.bytes (← token))) (← index)
    | "var" => return .var (← index)
    | "letBind" => return .letBind (← child) (← child)
    | "ite" => return .ite (← child) (← child) (← child)
    | "matchOption" => return .matchOption (← child) (← child) (← child)
    | "matchVariant" =>
      let x ← child
      let n ← count
      return .matchVariant x (← (List.range n).mapM fun _ => child)
    | "noneOf" => return .noneOf (← annotation)
    | "someOf" => return .someOf (← child)
    | "mkRecord" =>
      let t ← annotation
      let n ← count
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
    | "ctxPlanId" => return .ctxPlanId
    | "ctxAuthorityCutMs" => return .ctxAuthorityCutMs
    | "ctxEffectiveTimeMs" => return .ctxEffectiveTimeMs
    | "ctxInputs" => return .ctxInputs
    | "ctxRefInputs" => return .ctxRefInputs
    | "ctxOutputs" => return .ctxOutputs
    | "ctxResourceDeltas" => return .ctxResourceDeltas
    | "ctxProgramRef" => return .ctxProgramRef
    | "ctxImports" => return .ctxImports
    | "ctxStatements" => return .ctxStatements
    | "ctxActs" => return .ctxActs
    | "ctxWithdrawals" => return .ctxWithdrawals
    | "ctxSigners" => return .ctxSigners
    | "ctxHasCap" => return .ctxHasCap (← child) (← child)
    | "accept" => return .accept
    | "reject" => return .reject (← index).toUInt32
    | _ => throw invalid

/-- `MAX_ENCODED_PROGRAM_BYTES`. -/
def maxProgramBytes : Nat := 32768

def parseProgram (v : CborVal) : Result Program := do
  let .array [.text "chronolog-crl-ast/v2", .uint 1, dt, rt, .array xs] := v | throw invalid
  let (body, []) ← (readExpr 64).run xs | throw invalid
  return { datumTy := ← readTy 33 dt, redeemerTy := ← readTy 33 rt, body }

def decodeProgram (raw : ByteArray) : Result Program := do
  let p ← parseProgram (← decodeLedgerCbor raw)
  require (raw.size ≤ maxProgramBytes ∧ (checkProgram p).isSome ∧ (← p.encode) = raw) invalid
  return p

end ChronologLedger.CRL
