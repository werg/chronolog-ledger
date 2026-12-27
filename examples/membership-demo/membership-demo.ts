/**
 * A ledger of two members that somebody from outside uses too, on the clock of this computer. Run with
 * `pnpm exec tsx examples/membership-demo/membership-demo.ts`.
 *
 * Alice and Bob are members of the log. Sam only has a key and some coins, and reaches the ledger from outside. Each has a replica of their own and `runMember` beside it. That does
 * what a device owes the others when it falls due, such as to vote. So nobody here asks for a vote, and everything becomes final by itself.
 */
import { pathToFileURL } from 'node:url'
import { fromHex, toHex, type LogIdentity } from '@chronolog-ledger/core'
import { asset, keySigner, pay, Wallet } from '@chronolog-ledger/kit'
import { admitAs, committeePolicy, createLedgerLog, createLogIdentity, LEDGER_DOMAIN, loadLedgerProgram, openLedger, reconcilePeerSessions, runMember, type LedgerSession } from '@chronolog-ledger/runtime'
import { genesisOf, give } from '@chronolog-ledger/runtime/testing'

const HAVE = 1_000_000n

export async function openShared() {
  const [alice, bob, sam] = [createLogIdentity(), createLogIdentity(), createLogIdentity()]
  const { genesis, entries } = createLedgerLog({ creator: alice, createdAtMs: Date.now(), finality: committeePolicy([alice.publicKeyHex, bob.publicKeyHex], 'all', { quietMs: 200, intervalMs: 0 }), initialAuthority: admitAs(bob.id, 'writer') })
  const ledger = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN }, coin = asset(ledger, keySigner(alice).principalId, { name: 'coin', supply: 'fixed' })

  const program = await loadLedgerProgram(), problems: unknown[] = []
  const open = (identity: LogIdentity) => openLedger({ genesis, identity, content: [program] })
  const [a, b, s] = [await open(alice), await open(bob), await open(sam)]
  await give(a, entries)
  await a.bind(program, genesisOf({ assets: [coin], accounts: [alice, bob, sam].map(who => ({ owner: keySigner(who).principalId, resourceId: coin.resourceId, amount: HAVE })) }))

  const stops = [a, b, s].map(on => runMember(on, { onError: error => problems.push(error) }))
  /** The replicas pass on what they have, all the time. */
  let going = true
  const passing = (async () => {
    while (going) {
      for (const on of [b, s]) await reconcilePeerSessions(a.session, on.session)
      await new Promise(resolve => setTimeout(resolve, 20))
    }
  })()
  const close = async () => {
    for (const stop of stops) await stop()
    going = false
    await passing
    for (const on of [a, b, s]) await on.session.close()
  }
  const has = async (on: LedgerSession, who: Uint8Array) => (await on.balances(who)).get(toHex(coin.resourceId)) ?? 0n
  return { alice, bob, sam, a, b, s, coin, has, problems, close }
}

async function until(what: string, is: () => boolean | Promise<boolean>, atMostMs = 30_000): Promise<void> {
  for (const end = Date.now() + atMostMs; !await is(); await new Promise(resolve => setTimeout(resolve, 20))) if (Date.now() > end) throw new Error('waited too long until ' + what)
}

export async function runMembershipDemo() {
  const world = await openShared(), { alice, bob, sam, a, b, s, coin, has } = world
  try {
    const to = keySigner(bob).principalId, plan = (who: LogIdentity, amount: bigint) => pay({ from: keySigner(who).principalId, to, resourceId: coin.resourceId, amount })
    const send = async (on: LedgerSession, who: LogIdentity, amount: bigint) => {
      const sent = await new Wallet(on, keySigner(who), () => true).send(plan(who, amount))
      if (sent?.outcome !== 'accepted') throw new Error(sent?.outcome ?? 'not agreed to')
      return sent.factId
    }
    await until('everybody has the ledger', async () => (await Promise.all([a, b, s].map(on => has(on, to).catch(() => 0n)))).every(n => n === HAVE))
    const member = await send(a, alice, 5n), stranger = await send(s, sam, 7n)
    await until('both are final everywhere', () => [a, b, s].every(on => [member, stranger].every(id => on.status(id) === 'final')))
    return { bob: await has(b, to), sam: await has(b, keySigner(sam).principalId), problems: world.problems }
  } finally {
    await world.close()
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const { bob, sam } = await runMembershipDemo()
  console.log(`a member and somebody from outside paid Bob, who has ${bob} now. Sam has ${sam}. All of it is final`)
  process.exit(0)
}
