import ChronologLedger.Objects
import ChronologLedger.Prolly

/-!
# Effect ids (O3)

An effect is released under the id Chronolog gives it, one of its interpretation commitments
(`@chronolog/protocol`, `interpretation.ts`): `commit kind value = SHA-256(be32(len) ‖
"chronolog/interpretation/v1" ‖ 0x00 ‖ CBOR {kind, value})`, hex. Chronolog's canonical CBOR orders map
keys length first, then bytewise; for text keys that is the bytewise order of their encodings, which is
ledger CBOR's order, and `jsonToCbor` maps strings to text and safe integers to CBOR integers, so
ledger CBOR encodes the same bytes.
-/

namespace ChronologLedger

/-- One effect a transition writes, in kernel order. `slot` names it within its request. -/
structure EffectIntent where
  slot : String
  topic : String
  payload : CborVal

end ChronologLedger

namespace ChronologLedger.Effects

/-- `interpretationCommitment(kind, value)`, as lowercase hex. -/
def commit (kind : String) (value : CborVal) : Result String := do
  let bytes ← encodeLedgerCbor (fields [("kind", .text kind), ("value", value)])
  return Prolly.lowerHex (sha256 ((framedString "chronolog/interpretation/v1").push 0 ++ bytes))

/-- Chronolog's command request identity: all five fields are strings (`topic` is `application`;
    `partition` is `public` or `encrypted/<group>`). -/
structure Request where
  logId : String
  partition : String
  author : String
  commandId : String

/-- `commandRequestKey`. -/
def requestKey (r : Request) : Result String :=
  commit "request" (fields [("logId", .text r.logId), ("topic", .text "application"),
    ("partition", .text r.partition), ("author", .text r.author), ("commandId", .text r.commandId)])

/-- `applicationEffectId(request, slot, 0)`. -/
def effectId (r : Request) (slot : String) : Result String := do
  commit "effect" (fields [("request", .text (← requestKey r)), ("slot", .text slot), ("generation", .uint 0)])

end ChronologLedger.Effects
