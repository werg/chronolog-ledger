import { expect, it } from 'vitest'
import { isUnits, toHex } from '@chronolog-ledger/core'
import { keySigner, signTransition } from '@chronolog-ledger/kit'
import { createLogIdentity } from '@chronolog-ledger/runtime'
import { runBridgeDemo } from './bridge-demo.js'

it('carries an asset to a ledger on another page log and back; the reserve covers what circulates there', async () => {
  const run = await runBridgeDemo(), alice = createLogIdentity({ signingSeed: new Uint8Array(32).fill(1) })
  expect([run.reserve, run.wrapped, run.paid.resources]).toEqual([60n, 60n, [run.$(40n)]])
  expect(run.again).toBe('import:already_used')
  // A proof says who it pays, so the same message cannot pay Bob; and the home ledger believes only the other one's committee
  const { home, bridge, there } = run, signer = keySigner(alice)
  expect(toHex(there.attestation.logId)).toBe(home.first.session.logId)
  const reserve = (await Promise.all((await home.first.objects()).map(async id => (await home.first.object(id))!))).find(o => bridge.reserveIn(o) > 0n)!
  expect(reserve.resources.every(r => !isUnits(r))).toBe(true)
  const forged = signTransition(home.ref, bridge.payOut(there, [reserve].map(o => ({ ...o, resources: [run.$(100n)] })), signer.principalId), [signer])
  expect((await home.first.submit(forged, { commandId: 'forged', authorTimeMs: home.clock.t + 10 })).outcome).toBe('import:unknown_source')
}, 240_000)
