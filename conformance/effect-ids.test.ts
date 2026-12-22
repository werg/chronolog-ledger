import { describe, expect, it } from 'vitest'
import { toHex } from '@chronolog-ledger/core'
import { executeTransition } from '@chronolog-ledger/ledger-program'
import { effectRequestKey, effectsDigest, type EffectRequest } from '@chronolog-ledger/runtime'
import { applicationEffectId } from '@chronolog/peer-session/effects'
import { encode, kernelStep, leanRequest, oracle } from './ledger-fixtures.js'
import { lockAndRelease } from './ledger-scenarios.js'

/**
 * O3: a proof statement's effects digest binds the Chronolog effect id each intention is released
 * under, `applicationEffectId(request, slot, 0)`, so a statement names which effects may be released,
 * not only what they say. The Lean oracle (`crl-oracle effects-check`, formal/lean/ChronologLedger/
 * Effects.lean) computes the request key, the effect ids and `chronolog-ledger/effects/v3` over GV-10's
 * release with its own canonical CBOR and SHA-256; the kernel is given Chronolog's `applicationEffectId`.
 * Two requests differing only in commandId must give different ids and digests.
 */
interface LeanRow { commandId: string; requestKey: string; slots: string[]; payloads: string[]; effectIds: string[]; effectsDigest: string }
const { s, box } = lockAndRelease()
const lean = oracle(['effects-check'], [leanRequest(s)]) as LeanRow[]
const request = (commandId: string): EffectRequest =>
  ({ logId: '11'.repeat(32), topic: 'application', partition: 'public', author: 'ab'.repeat(32), commandId })
/** GV-10's effects as the kernel writes them for one request. */
function effects(r: EffectRequest) {
  const locked = kernelStep(s.start(), s.steps[0]!).result
  if (!locked.ok) throw new Error(locked.code)
  const { intent, ctx } = kernelStep(locked.state, s.steps[1]!), slots: string[] = [], id = (slot: string) => applicationEffectId(r, slot)
  const released = executeTransition(locked.state, intent, { ...ctx, effectId: slot => { slots.push(slot); return id(slot) } })
  if (!released.ok) throw new Error(released.code)
  return { slots, effects: released.effects }
}

describe('effect ids in the effects digest: Lean oracle, kernel and runtime', () => {
  it('computes the request key, effect ids and effects digest of GV-10\'s release alike', () => {
    expect(lean.map(r => r.commandId)).toEqual(['release-1', 'release-2'])
    for (const row of lean) {
      const r = request(row.commandId), { slots, effects: written } = effects(r)
      expect({ commandId: row.commandId, requestKey: toHex(effectRequestKey(r)), slots, payloads: written.map(e => toHex(encode(e.payload))),
        effectIds: written.map(e => e.id), effectsDigest: toHex(effectsDigest(written)) }).toEqual(row)
    }
  })

  it('pins the values, and separates requests that differ only in commandId', () => {
    const [one, two] = lean
    expect(one!.slots).toEqual([toHex(box.objectId) + ':0'])
    expect(one).toMatchObject({
      requestKey: 'dc4b056190eea7268f8820399a66cf08ae11626404425f1aea0238dabc92a889',
      effectIds: ['be9cb8ab69383f56a60633a1e3ae4e72af9a1a14cfc52dd1d4c3b167a8c4ee16'],
      effectsDigest: '31eda56fb69d1536a7b78a2cea9670c957ff2e63027257a04bc3a38a49cb24b4',
    })
    expect(two).toMatchObject({
      requestKey: '199b698dda91c95628bc00d4a0c0718c60b6ef5f27003b782b5515ef9e3d6bb8',
      effectIds: ['5fe8d7347102eb583380a62d619e07fea12c6374fac24b7d3672f8e63a0e8198'],
      effectsDigest: '9a86c46c7244a8e11233019f06d4792f5a79068b283e9374bca9d25379757b59',
    })
    expect(two!.requestKey).not.toBe(one!.requestKey)
    expect(two!.effectIds[0]).not.toBe(one!.effectIds[0])
    expect(two!.effectsDigest).not.toBe(one!.effectsDigest)
    expect(two!.payloads).toEqual(one!.payloads)
  })
})
