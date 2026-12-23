import { expect, it } from 'vitest'
import { decodeLedgerCbor, fromHex, toHex } from '@chronolog-ledger/core'
import { ESCROW_REF } from '@chronolog-ledger/kit'
import { applicationEffectId, commandRequestKey } from '@chronolog/peer-session/effects'
import { bob, leanRows, oracle } from './ledger-fixtures.js'
import { lockAndRelease } from './ledger-scenarios.js'

/**
 * An effect is released under the id Chronolog gives it, `applicationEffectId(request, slot)`. The rules make it from the name of the request
 * (`crates/ledger/src/ids.rs`), and the model in Lean (`Effects.lean`) from the request itself, each with its own CBOR and SHA-256.
 */
interface Row { commandId: string; requestKey: string; slots: string[]; payloads: string[]; effectIds: string[] }

it('Lean, the rules and Chronolog name the effect of a released escrow alike', () => {
  const { s, box, w } = lockAndRelease(), told = oracle(['effects-check'], [s.request()]) as Row[]
  expect(told.map(r => r.commandId)).toEqual(['release-1', 'release-2'])
  for (const row of told) {
    const request = { logId: '11'.repeat(32), topic: 'application', partition: 'public', author: 'ab'.repeat(32), commandId: row.commandId } as const, requestKey = commandRequestKey(request)
    s.steps[1]!.request = fromHex(requestKey)
    const { effects } = leanRows([s])[0]![1]!
    expect({ commandId: row.commandId, requestKey, slots: effects.map(e => e.slot), payloads: effects.map(e => e.payload), effectIds: effects.map(e => e.id) }).toEqual(row)
    expect(effects.map(e => applicationEffectId(request, e.slot))).toEqual(row.effectIds)
  }
  const [one, two] = told as [Row, Row]
  expect(one.slots).toEqual([toHex(box.objectId) + ':0'])
  expect([one.requestKey, two.requestKey]).toEqual(['dc4b056190eea7268f8820399a66cf08ae11626404425f1aea0238dabc92a889', '199b698dda91c95628bc00d4a0c0718c60b6ef5f27003b782b5515ef9e3d6bb8'])
  expect(two.effectIds[0]).not.toBe(one.effectIds[0])
  expect(two.payloads).toEqual(one.payloads)
  // What it says: which object was used up, by which program, and who got what
  const plain = (v: ReturnType<typeof decodeLedgerCbor>): unknown => v.tag === 'map' ? Object.fromEntries([...v.entries].map(([k, x]) => [k.tag === 'text' ? k.value : '', plain(x)])) : v.tag === 'array' ? v.items.map(plain) : v.tag === 'bytes' ? toHex(v.value) : 'value' in v ? v.value : null
  expect(plain(decodeLedgerCbor(fromHex(one.payloads[0]!)))).toMatchObject({ objectId: toHex(box.objectId), version: '0', predicate: toHex(ESCROW_REF[1]),
    outputs: [{ owner: toHex(bob.principalId), resources: [{ resourceId: toHex(w.usd.resourceId), quantity: '100', units: [] }] }] })
})
