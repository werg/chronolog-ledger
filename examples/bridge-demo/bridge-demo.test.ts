import { expect, it } from 'vitest'
import { sha256, utf8 } from '@chronolog-ledger/core'
import { keySigner, newOnce, payExit, signTransition } from '@chronolog-ledger/kit'
import { createLogIdentity, showsOf } from '@chronolog-ledger/runtime'
import { enter } from '@chronolog-ledger/runtime/testing'
import { runBridgeDemo } from './bridge-demo.js'

it('carries an asset to a ledger on another page log and back, and out of it once that one is silent', async () => {
  const run = await runBridgeDemo(), alice = createLogIdentity({ signingSeed: new Uint8Array(32).fill(1) })
  // What the vault holds covers what circulates there, until everyone is out
  expect([run.kept, run.claims]).toEqual([60n, 60n])
  expect([run.again, run.early]).toEqual(['shown:taken', 'ask:no(5)'])
  expect([run.alice, run.bob, run.left]).toEqual([940n, 60n, 0n])
  // The same exit pays nobody twice, even as another request
  const { home, back, vault, book } = run, signer = keySigner(alice)
  const twice = signTransition({ ...home.ref, author: home.first.author }, { ...payExit(vault, book, sha256(utf8('two')), signer.principalId), shows: showsOf(back), once: { id: newOnce(undefined, home.clock.t) } }, [signer])
  expect((await enter(home.first, twice, { commandId: 'twice', authorTimeMs: home.clock.t + 10, shown: back })).outcome).toBe('shown:taken')
}, 480_000)
