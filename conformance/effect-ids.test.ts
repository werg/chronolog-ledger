import { describe, expect, it } from 'vitest'
import { toHex } from '@chronolog-ledger/core'
import { executeTransition } from '@chronolog-ledger/ledger-program'
import { applicationEffectId, commandRequestKey } from '@chronolog/peer-session/effects'
import { encode, kernelStep, leanRequest, oracle } from './ledger-fixtures.js'
import { lockAndRelease } from './ledger-scenarios.js'

/**
 * O3: an effect is released under the id Chronolog gives it, `applicationEffectId(request, slot, 0)`, which
 * the Lean oracle (`crl-oracle effects-check`, formal/lean/ChronologLedger/Effects.lean) computes for GV-10's
 * release with its own canonical CBOR and SHA-256. Requests that differ only in commandId give other ids.
 */
interface LeanRow { commandId: string; requestKey: string; slots: string[]; payloads: string[]; effectIds: string[] }
const { s, box } = lockAndRelease()
const lean = oracle(['effects-check'], [leanRequest(s)]) as LeanRow[]
const request = (commandId: string) =>
  ({ logId: '11'.repeat(32), topic: 'application', partition: 'public', author: 'ab'.repeat(32), commandId }) as const
/** GV-10's effects as the kernel writes them for one request. */
function effects(r: ReturnType<typeof request>) {
  const locked = kernelStep(s.start(), s.steps[0]!).result
  if (!locked.ok) throw new Error(locked.code)
  const { intent, ctx } = kernelStep(locked.state, s.steps[1]!), slots: string[] = [], id = (slot: string) => applicationEffectId(r, slot)
  const released = executeTransition(locked.state, intent, { ...ctx, effectId: slot => { slots.push(slot); return id(slot) } })
  if (!released.ok) throw new Error(released.code)
  return { slots, effects: released.effects }
}

describe('effect ids: Lean oracle, kernel and Chronolog', () => {
  it('computes the request key and effect ids of GV-10\'s release alike', () => {
    expect(lean.map(r => r.commandId)).toEqual(['release-1', 'release-2'])
    for (const row of lean) {
      const r = request(row.commandId), { slots, effects: written } = effects(r)
      expect({ commandId: row.commandId, requestKey: commandRequestKey(r), slots, payloads: written.map(e => toHex(encode(e.payload))),
        effectIds: written.map(e => e.id) }).toEqual(row)
    }
  })

  it('pins the values, and separates requests that differ only in commandId', () => {
    const [one, two] = lean
    expect(one!.slots).toEqual([toHex(box.objectId) + ':0'])
    expect(one).toMatchObject({
      requestKey: 'dc4b056190eea7268f8820399a66cf08ae11626404425f1aea0238dabc92a889',
      effectIds: ['8f7d1807239bce6048508ee46fda3a6b791361587b7595d6ff694dcb642857fa'],
    })
    expect(two).toMatchObject({
      requestKey: '199b698dda91c95628bc00d4a0c0718c60b6ef5f27003b782b5515ef9e3d6bb8',
      effectIds: ['8c1ba124d9883155153f42e562bece711028aaeaaa55769ffbb42b8da3fca95b'],
    })
    expect(two!.requestKey).not.toBe(one!.requestKey)
    expect(two!.effectIds[0]).not.toBe(one!.effectIds[0])
    expect(two!.payloads).toEqual(one!.payloads)
  })
})
