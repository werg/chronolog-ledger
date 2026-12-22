import ChronologLedger.CrlCodec

/- Test adapter for already encoded, well-typed conformance inputs. Decode the
   actual prefix stream so that fuel comparisons use the same expression tree,
   even when independent builders produce extensionally equivalent programs. -/
open ChronologLedger ChronologLedger.CRL

namespace Parity

def raw : CborVal → Result ByteArray
  | .bytes b => .ok b
  | _ => .error "expected bytes"

def context (v : CborVal) : Result TransitionContext := do
  let .array [target, redeemerVal, targetDatumVal, .bytes logId, .bytes domainIdHash, .bytes txId, .bytes planId, .bytes programRef,
    .uint authorityCutMs, .uint effectiveTimeMs, .array inputs, .array refInputs, .array outputs,
    .array resourceDeltas, .array imports, .array statements, .array acts, .array withdrawals, .array ids, .array pairs] := v
    | throw "context"
  let caps ← pairs.mapM fun pair => do
    let .array [.bytes id, .bytes tag] := pair | throw "cap"
    pure (id, tag)
  let signers ← ids.mapM raw
  return {
    target, redeemerVal, targetDatumVal, logId, domainIdHash, txId, planId, programRef, authorityCutMs,
    effectiveTimeMs, inputs, refInputs, outputs, resourceDeltas, imports,
    statements, acts, withdrawals, signers, caps
  }

def evaluate (request : CborVal) : Result String := do
  let .array [.bytes ast, .bytes view, .uint limit] := request | throw "request"
  let p ← match decodeProgram ast with
    | .ok p => pure p
    | .error _ => throw "invalid program"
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
