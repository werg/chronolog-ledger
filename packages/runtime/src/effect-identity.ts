import { sha256 } from '@chronolog-ledger/core'
import { bytesToHex, concatBytes, encodeCanonicalCbor, utf8, type CborValue } from '@chronolog/peer-session/canonical'

/**
 * Chronolog's effect identities outside a reducer (`commandRequestKey`, `applicationEffectId` of
 * @chronolog/protocol `interpretation.ts`), which name a payout to a verifier that holds no session.
 * Inside a reducer they are `ctx.effectId`; conformance/effect-ids.test.ts compares both with Lean.
 * TODO(upstream: a release after 0.3.1 exports both from @chronolog/peer-session/effects). Then delete
 * this file and import them.
 */
export interface CommandRequestIdentity {
  readonly logId: string
  readonly topic: string
  readonly partition: 'public' | `encrypted/${string}`
  readonly author: string
  readonly commandId: string
}

const DOMAIN = utf8('chronolog/interpretation/v1')
const PREFIX = concatBytes(Uint8Array.of(0, 0, 0, DOMAIN.length), DOMAIN, Uint8Array.of(0))
const map = (value: Readonly<Record<string, CborValue>>) => new Map(Object.entries(value))
const commitment = (kind: string, value: CborValue) =>
  bytesToHex(sha256(concatBytes(PREFIX, encodeCanonicalCbor(map({ kind, value })))))
const text = (v: unknown, max: number) => typeof v === 'string' && v.length > 0 && v.length <= max

export function commandRequestKey(request: CommandRequestIdentity): string {
  const { logId, topic, partition, author, commandId } = request
  if (Object.keys(request).length !== 5 || !/^[0-9a-f]{64}$/.test(logId) || !text(topic, 256) || topic.includes('\0') ||
      !text(author, 8192) || !text(commandId, 512) || (partition !== 'public' && !/^encrypted\/.+$/.test(partition)))
    throw new Error('INTERPRETATION_INVALID:request')
  return commitment('request', map({ logId, topic, partition, author, commandId }))
}

export function applicationEffectId(request: CommandRequestIdentity, slot: string, generation = 0): string {
  if (!text(slot, 256) || !Number.isSafeInteger(generation) || generation < 0) throw new Error('INTERPRETATION_INVALID:effect')
  return commitment('effect', map({ request: commandRequestKey(request), slot, generation: BigInt(generation) }))
}

/** `ctx.effectId` for a request, as a verifier without a session derives it (`BatchContext.effectId`). */
export const requestEffectId = (request: CommandRequestIdentity) => (slot: string): string => applicationEffectId(request, slot)
