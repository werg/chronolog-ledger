import ChronologLedger.GenesisForm
import ChronologLedger.TopicTree
import ChronologLedger.WeightedQuorum
import ChronologLedger.CrlSound

/-!
A program by itself: what it says of a context and how many steps that takes it, for requests that are sound and for
ones that are not (`conformance/native-parity.test.ts`). The program is read from its bytes and not built here, so
both sides count over the same tree.
-/

open ChronologLedger ChronologLedger.CRL

namespace Oracle.Calls

def context (v : CborVal) : Result TransitionContext := do
  let .array [target, redeemerVal, targetDatumVal, .bytes logId, .bytes domainIdHash, .bytes txId, .bytes planId, .bytes programRef,
    .uint authorityCutMs, .uint effectiveTimeMs, .array inputs, .array refInputs, .array outputs,
    .array takes, .array imports, .array statements, .array acts, .array accounts, .array ids, .array pairs] := v
    | throw Read.invalid
  let caps ← pairs.mapM fun pair => do
    let .array [.bytes id, .bytes tag] := pair | throw Read.invalid
    pure (id, tag)
  let signers ← ids.mapM Read.bytes
  return {
    target, redeemerVal, targetDatumVal, logId, domainIdHash, txId, planId, programRef, authorityCutMs,
    effectiveTimeMs, inputs, refInputs, outputs, takes, imports,
    statements, acts, accounts, signers, caps
  }

/-- What runs, and on what. The redeemer is said twice, and both times the same. -/
structure Call where
  body : Checked
  context : TransitionContext
  limit : Nat

def read (raw : ByteArray) : Result Call := do
  let [program, view, redeemer, limit] ← Read.record ["program", "context", "redeemer", "fuelLimit"] (← decodeLedgerCbor raw) | throw Read.invalid
  let .uint limit := limit | throw Read.invalid
  let p ← decodeProgram (← encodeLedgerCbor program)
  let c ← context view
  let some body := checkProgram p | throw Read.invalid
  unless checkContext p c && (← encodeLedgerCbor c.redeemerVal) == (← Read.bytes redeemer) do throw Read.invalid
  return ⟨body, c, limit⟩

/-- The outcome and the steps up to it or to the limit. Nothing that cannot be read or does not fit takes any. -/
def answer (raw : ByteArray) : String × Nat :=
  match read raw with
  | .error _ => ("refused", 0)
  | .ok ⟨body, c, limit⟩ =>
    let run := (plan body).run c [c.redeemerVal, c.targetDatumVal]
    let code := match run.value with
      | .done .accept => "accept"
      | .done (.reject n) => "predicate:rejected(" ++ toString n ++ ")"
      | _ => "stuck"
    (if run.steps > limit then "fuel:exhausted" else code, min limit run.steps)

end Oracle.Calls
