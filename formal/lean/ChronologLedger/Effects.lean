import ChronologLedger.Objects
import ChronologLedger.Prolly

/-!
# Effect ids and the effects digest (O3)

A proof statement binds the Chronolog effect id each effect intention is released under. The ids
are Chronolog's interpretation commitments (`@chronolog/protocol` in 0.3.0,
`interpretation.ts`): `commit kind value = SHA-256(be32(len) ‖ "chronolog/interpretation/v1" ‖ 0x00 ‖
CBOR {kind, value})`, hex. Chronolog's canonical CBOR orders map keys length first, then bytewise;
for text keys that is the bytewise order of their encodings, which is ledger CBOR's order, and
`jsonToCbor` maps strings to text and safe integers to CBOR integers, so ledger CBOR encodes the
same bytes.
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

def hexBytes (s : String) : ByteArray :=
  let nibble := fun (c : Char) => if c.isDigit then c.toNat - 48 else c.toNat - 87
  let cs := s.toList
  ByteArray.mk ((List.range (cs.length / 2)).map fun i =>
    UInt8.ofNat (nibble (cs.getD (2 * i) '0') * 16 + nibble (cs.getD (2 * i + 1) '0'))).toArray

/-- `SHA-256("chronolog-ledger/effects/v3" ‖ CBOR [[bytes effectId, topic, payload], …])`, the
    effects in kernel order (`packages/runtime/src/witness.ts` `effectsDigest`). -/
def effectsDigest (r : Request) (effects : List EffectIntent) : Result Digest32 := do
  let rows ← effects.mapM fun e => do
    return CborVal.array [.bytes (hexBytes (← effectId r e.slot)), .text e.topic, e.payload]
  prefixedCbor "chronolog-ledger/effects/v3" (.array rows)

end ChronologLedger.Effects
