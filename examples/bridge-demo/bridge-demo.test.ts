import { expect, it } from 'vitest'
import { toHex } from '@chronolog-ledger/core'
import { keySigner, payExit, signTransition } from '@chronolog-ledger/kit'
import { createLogIdentity } from '@chronolog-ledger/runtime'
import { runBridgeDemo } from './bridge-demo.js'

it('carries an asset to a ledger on another page log and back, through a change of its committee, and out of it once that one is silent', async () => {
  const run = await runBridgeDemo(), alice = createLogIdentity({ signingSeed: new Uint8Array(32).fill(1) })
  // What the vault holds covers what circulates there, until everyone is out
  expect([run.kept, run.claims]).toEqual([60n, 60n])
  expect([run.again, run.former, run.early]).toEqual(['intent:duplicate_already_committed', 'predicate:rejected(1508)', 'predicate:rejected(1510)'])
  expect([run.alice, run.bob, run.left]).toEqual([940n, 60n, 0n])
  // The same exit pays nobody twice, even under another command
  const { home, back, vault } = run, signer = keySigner(alice)
  expect(toHex(back.attestation.logId)).toBe(run.away.first.session.logId)
  const twice = signTransition(home.ref, { ...payExit(vault, back, signer.principalId), commandId: new Uint8Array(32).fill(1) }, [signer])
  expect((await home.first.submit(twice, { commandId: 'twice', authorTimeMs: home.clock.t + 10 })).outcome).toBe('import:already_used')
}, 480_000)
