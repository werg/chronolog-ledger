import { expect, it } from 'vitest'
import { reconcilePeerSessions } from '@chronolog/peer-session'
import { fromHex } from '@chronolog-ledger/core'
import { asset, keySigner, pay, signTransition } from '@chronolog-ledger/kit'
import { createLedgerLog, createLogIdentity, exportRecord, LEDGER_DOMAIN, loadLedgerProgram, openLedger, members, replayRecord } from './index.js'
import { onceNo } from './ordered.fixture.js'
import { enter, genesisOf, give } from './testing.js'

it('replays a ledger from its record alone, beside a domain that guests write in', async () => {
  const clock = { t: 1_000 }, now = () => clock.t, alice = createLogIdentity(), bob = keySigner(createLogIdentity())
  const { genesis, entries } = createLedgerLog({ creator: alice, createdAtMs: clock.t, ...members({ one: alice.publicKeyHex }), settings: { notes: { order: members({ one: alice.publicKeyHex }).finality } },
    initialAuthority: [{ relation: 'grant', subject: '@anyone', role: 'writer', target: 'topic:notes' }] })
  const ledger = await openLedger({ genesis, identity: alice, now }), other = await openLedger({ genesis, identity: createLogIdentity(), now })
  await give(ledger, entries)
  const from = keySigner(alice), ref = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN, maxFuel: 800_000n }
  const coin = asset(ref, from.principalId, { name: 'coin', supply: 'fixed' }), account = { owner: from.principalId, resourceId: coin.resourceId }
  await ledger.bind(await loadLedgerProgram(), genesisOf({ assets: [coin], accounts: [{ ...account, amount: 100n }] }))
  clock.t += 10
  const paid = await enter(ledger, signTransition({ ...ref, author: ledger.author }, { ...pay({ from: from.principalId, to: bob.principalId, resourceId: coin.resourceId, amount: 7n }), once: { id: onceNo(1) } }, [from]), { commandId: 'pay' })
  expect(paid.outcome).toBe('accepted')
  for (const ms of [0, 11 * 60_000, 0, 0]) {
    clock.t += ms
    await ledger.session.publishVotes()
    await reconcilePeerSessions(ledger.session, other.session)
  }
  expect(ledger.status(paid.factId)).toBe('final')
  const record = await exportRecord(ledger), replayed = await replayRecord(record, { logId: genesis.logId, now })
  expect(['authority', 'ledger', 'notes'].filter(d => replayed.session.votesOn(d).length > 0)).toEqual(['authority', 'ledger'])
  expect(replayed.status(paid.factId)).toBe('final')
  const asked = [bob.principalId, from.principalId].map(owner => ({ kind: 'balance' as const, owner, resourceId: coin.resourceId })), read = await replayed.readFinal(...asked)
  expect(read).toMatchObject({ kind: 'final', answers: [7n, 93n] })
  expect(read).toEqual(await ledger.readFinal(...asked))
})
