import { execFileSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { describe, expect, it } from 'vitest'
import { encodeLedgerCbor, toCbor, toHex, type ObjectRef } from '@chronolog-ledger/core'
import { executeTransition, materializeOutputs, type TransitionResult } from '@chronolog-ledger/ledger-program'
import { effectIds, effectRequestKey, effectsDigest, type EffectRequest } from '@chronolog-ledger/runtime'
import { BOB, batchContext, fixed, makeAgreement, makeFund, makeGenesis, makeSpend } from './ledger-fixtures.js'

/**
 * O3: a proof statement's effects digest binds the Chronolog effect id each intention is released
 * under, `applicationEffectId(request, slot, 0)`, so a statement names which effects may be released,
 * not only what they say. The Lean oracle (`crl-oracle effects-check`, formal/lean/ChronologLedger/
 * Effects.lean) computes the request key, the effect ids and `chronolog-ledger/effects/v2` over GV-10's
 * release with its own canonical CBOR and SHA-256; the runtime computes them with Chronolog's
 * `commandRequestKey` and `applicationEffectId`. Two requests differing only in commandId must give
 * different ids and digests.
 */
const ORACLE_BIN = fileURLToPath(new URL('../formal/lean/.lake/build/bin/crl-oracle', import.meta.url))
type LeanRow = { commandId: string; requestKey: string; slots: string[]; payloads: string[]; effectIds: string[]; effectsDigest: string }
const lean = (execFileSync(ORACLE_BIN, ['effects-check'], { encoding: 'utf8' }).trim().split('\n').map(l => JSON.parse(l))) as LeanRow[]

function accepted(r: TransitionResult) {
  if (!r.ok) throw new Error(r.code)
  return r
}
const agreement = makeAgreement(500n)
const init = makeFund(agreement)
const escrowRef: ObjectRef = { objectId: materializeOutputs(init.body)[0]!.objectId, version: 0n }
const funded = accepted(executeTransition(makeGenesis(agreement), init, batchContext({ agreements: [agreement] }))).state
const released = accepted(executeTransition(funded,
  makeSpend(escrowRef, { kind: 'Release', agreementSignedByBoth: false }, { kind: 'ownedByPrincipal', principalId: BOB }),
  batchContext({ agreements: [agreement], effectiveTimeMs: 300n, factId: fixed(17) })))
const request = (commandId: string): EffectRequest =>
  ({ logId: '11'.repeat(32), topic: 'application', partition: 'public', author: 'ab'.repeat(32), commandId })

describe('effect ids in the effects digest: Lean oracle and runtime', () => {
  it('computes the request key, effect ids and effects digest of GV-10\'s release alike', () => {
    expect(lean.map(r => r.commandId)).toEqual(['release-1', 'release-2'])
    for (const row of lean) {
      const r = request(row.commandId)
      expect(released.effects.map(e => e.slot), row.commandId).toEqual(row.slots)
      expect(released.effects.map(e => toHex(encodeLedgerCbor(toCbor(e.payload)))), row.commandId).toEqual(row.payloads)
      expect({ id: row.commandId, requestKey: toHex(effectRequestKey(r)) }).toEqual({ id: row.commandId, requestKey: row.requestKey })
      expect({ id: row.commandId, effectIds: effectIds(released.effects, r) }).toEqual({ id: row.commandId, effectIds: row.effectIds })
      expect({ id: row.commandId, effectsDigest: toHex(effectsDigest(released.effects, r)) })
        .toEqual({ id: row.commandId, effectsDigest: row.effectsDigest })
    }
  })

  it('pins the values, and separates requests that differ only in commandId', () => {
    const [one, two] = lean
    expect(one).toMatchObject({
      requestKey: 'dc4b056190eea7268f8820399a66cf08ae11626404425f1aea0238dabc92a889',
      slots: ['escrow:b944d92af83ef8245705f2d74dca95eed16c7b4adea160da39935070c1e3db3b:0'],
      effectIds: ['144415077e08184d16b72daf53e8555b81e163b869af5d747f44b82bd397a608'],
      effectsDigest: '28d683ffe070199feedb3a774fe548d32a548fe87eb21da27497c4aa290eba89',
    })
    expect(two).toMatchObject({
      requestKey: '199b698dda91c95628bc00d4a0c0718c60b6ef5f27003b782b5515ef9e3d6bb8',
      effectIds: ['7faf1029881ed0f28a49d94e2c960319187df7738802f8176e526172e66a50a1'],
      effectsDigest: 'eacf97a25e8d24effb27f7fe73205f1087ab83c4bb1c9022a75e852e842086c5',
    })
    expect(two!.requestKey).not.toBe(one!.requestKey)
    expect(two!.effectIds[0]).not.toBe(one!.effectIds[0])
    expect(two!.effectsDigest).not.toBe(one!.effectsDigest)
    expect(two!.payloads).toEqual(one!.payloads)
  })
})
