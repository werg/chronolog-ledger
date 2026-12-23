import { expect, it } from 'vitest'
import { reconcilePeerSessions } from '@chronolog/peer-session'
import { fromHex } from '@chronolog-ledger/core'
import { asset, keySigner, pay, signTransition } from '@chronolog-ledger/kit'
import { createLedgerLog, createLogIdentity, exportRecord, LEDGER_DOMAIN, openLedger, personal, replayRecord } from './index.js'

// Chronolog limits guests over all public domains of a log that author time orders (`record.ts`)
it.each([[true, ['authority', 'ledger', 'notes']], [false, ['authority', 'ledger']]])('replays a ledger beside another public domain, with guests: %s', async (guests, held) => {
  const clock = { t: 1_000 }, now = () => clock.t, alice = createLogIdentity(), bob = keySigner(createLogIdentity())
  const { genesis, facts } = createLedgerLog({ creator: alice, createdAtMs: clock.t, ...personal(alice.publicKeyHex), domains: [{ domain: 'notes', topics: ['notes'] }],
    initialAuthority: guests ? [{ relation: 'grant', subject: '@anyone', role: 'writer', target: 'topic:notes' }] : [] })
  const ledger = await openLedger({ genesis, identity: alice, now }), other = await openLedger({ genesis, identity: createLogIdentity(), now })
  await ledger.session.ingestPeerFacts('authority', facts)
  const from = keySigner(alice), ref = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN, authorityCutMs: 1n, maxFuel: 10_000_000n }
  const coin = asset(ref, from.principalId, { name: 'coin', supply: 'fixed' }), account = { principalId: from.principalId, resourceId: coin.resourceId }
  await ledger.bind({ ...ref, resources: [coin], accounts: [{ ...account, amount: 100n }] })
  clock.t += 10
  const paid = await ledger.submit(signTransition(ref, pay({ from: from.principalId, to: bob.principalId, resourceId: coin.resourceId, amount: 7n }), [from]), { commandId: 'pay' })
  expect(paid.outcome, paid.detail).toBe('accepted')
  for (const ms of [0, 11 * 60_000, 0, 0]) {
    clock.t += ms
    await ledger.session.publishAnchors()
    await reconcilePeerSessions(ledger.session, other.session)
  }
  expect(ledger.status(paid.factId)).toBe('final')
  const record = exportRecord(ledger), replayed = await replayRecord(record, { logId: genesis.logId, now })
  expect(['authority', 'ledger', 'notes'].filter(d => replayed.session.anchorStatements(d).length > 0)).toEqual(held)
  expect(replayed.status(paid.factId)).toBe('final')
  expect(await replayed.readFinal()).toEqual(await ledger.readFinal())
})
