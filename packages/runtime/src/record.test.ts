import { expect, it } from 'vitest'
import { reconcilePeerSessions } from '@chronolog/peer-session'
import { fromHex } from '@chronolog-ledger/core'
import { asset, keySigner, pay, signTransition } from '@chronolog-ledger/kit'
import { createLedgerLog, createLogIdentity, exportRecord, LEDGER_DOMAIN, loadLedgerProgram, openLedger, personal, replayRecord } from './index.js'
import { onceNo } from './ordered.fixture.js'
import { enter, genesisOf } from './testing.js'

// Chronolog limits guests over all public domains of a log that author time orders (`record.ts`)
it.each([[true, ['authority', 'ledger', 'notes']], [false, ['authority', 'ledger']]])('replays a ledger beside another public domain, with guests: %s', async (guests, held) => {
  const clock = { t: 1_000 }, now = () => clock.t, alice = createLogIdentity(), bob = keySigner(createLogIdentity())
  const { genesis, facts } = createLedgerLog({ creator: alice, createdAtMs: clock.t, ...personal(alice.publicKeyHex), domains: [{ domain: 'notes', topics: ['notes'] }],
    initialAuthority: guests ? [{ relation: 'grant', subject: '@anyone', role: 'writer', target: 'topic:notes' }] : [] })
  const ledger = await openLedger({ genesis, identity: alice, now }), other = await openLedger({ genesis, identity: createLogIdentity(), now })
  await ledger.session.ingestPeerFacts('authority', facts)
  const from = keySigner(alice), ref = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN, authorityCutMs: 0n, maxFuel: 10_000_000n }
  const coin = asset(ref, from.principalId, { name: 'coin', supply: 'fixed' }), account = { owner: from.principalId, resourceId: coin.resourceId }
  await ledger.bind(await loadLedgerProgram(), genesisOf({ resources: [coin], accounts: [{ ...account, amount: 100n }] }))
  clock.t += 10
  const paid = await enter(ledger, signTransition({ ...ref, author: ledger.author }, { ...pay({ from: from.principalId, to: bob.principalId, resourceId: coin.resourceId, amount: 7n }), once: { id: onceNo(1) } }, [from]), { commandId: 'pay' })
  expect(paid.outcome).toBe('accepted')
  for (const ms of [0, 11 * 60_000, 0, 0]) {
    clock.t += ms
    await ledger.session.publishAnchors()
    await reconcilePeerSessions(ledger.session, other.session)
  }
  expect(ledger.status(paid.factId)).toBe('final')
  const record = await exportRecord(ledger), replayed = await replayRecord(record, { logId: genesis.logId, now })
  expect(['authority', 'ledger', 'notes'].filter(d => replayed.session.anchorStatements(d).length > 0)).toEqual(held)
  expect(replayed.status(paid.factId)).toBe('final')
  const asked = [bob.principalId, from.principalId].map(owner => ({ kind: 'balance' as const, owner, resourceId: coin.resourceId })), read = await replayed.readFinal(...asked)
  expect(read).toMatchObject({ kind: 'final', answers: [7n, 93n] })
  expect(read).toEqual(await ledger.readFinal(...asked))
})
