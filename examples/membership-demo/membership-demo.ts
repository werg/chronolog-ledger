/**
 * A ledger that costs its members nothing and strangers a little, on the clock of this computer. Run with
 * `pnpm exec tsx examples/membership-demo/membership-demo.ts`.
 *
 * Alice and Bob are members of the log, and each may cause so much work a day for nothing. Sam only has a key and some coins, reaches the ledger from outside and
 * pays for the work of what they enter (Spec 20 §2.5). Each has a replica of their own and `runMember` beside it. That does what a device owes the others when it falls
 * due: it votes, and it signs who the members are, without which nobody could show their share. So nobody here asks for a vote, and everything becomes final by itself.
 */
import { pathToFileURL } from 'node:url'
import { fromHex, onceId, sha256, toHex, utf8, type Cost, type Fees, type LogIdentity } from '@chronolog-ledger/core'
import { asset, drawUp, keySigner, pay, unsignedPayload, Wallet } from '@chronolog-ledger/kit'
import { admitAs, committeePolicy, createLedgerLog, createLogIdentity, LEDGER_DOMAIN, loadLedgerProgram, openLedger, reconcilePeerSessions, runMember, type LedgerSession } from '@chronolog-ledger/runtime'
import { genesisOf, give } from '@chronolog-ledger/runtime/testing'

const DAY_MS = 86_400_000n, HAVE = 1_000_000n
/** Whose account gets what strangers pay. */
export const TILL = sha256(utf8('the till'))

export async function openShared() {
  const [alice, bob, sam] = [createLogIdentity(), createLogIdentity(), createLogIdentity()]
  const { genesis, entries } = createLedgerLog({ creator: alice, createdAtMs: Date.now(), finality: committeePolicy([alice.publicKeyHex, bob.publicKeyHex], 'all', { quietMs: 200, intervalMs: 0 }), initialAuthority: admitAs(bob.id, 'writer') })
  const ledger = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN }, coin = asset(ledger, keySigner(alice).principalId, { name: 'coin', supply: 'fixed' })
  const fees: Fees = { to: TILL, asset: coin.resourceId, price: 1n, share: { units: 1_000_000n, windowMs: DAY_MS, audience: 'writer', lastsMs: 4n * DAY_MS } }

  const program = await loadLedgerProgram(), problems: unknown[] = []
  const open = (identity: LogIdentity) => openLedger({ genesis, identity, content: [program] })
  const [a, b, s] = [await open(alice), await open(bob), await open(sam)]
  await give(a, entries)
  await a.bind(program, genesisOf({ assets: [coin], accounts: [alice, bob, sam].map(who => ({ owner: keySigner(who).principalId, resourceId: coin.resourceId, amount: HAVE })) }), { fees })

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
    /** Somebody pays Bob and is told before they sign what that costs them. */
    const send = async (on: LedgerSession, who: LogIdentity, amount: bigint) => {
      const signer = keySigner(who)
      let told: Cost | null = null
      const sent = await new Wallet(on, signer, (_, __, cost) => { told = cost; return true }).send(plan(who, amount))
      if (sent?.outcome !== 'accepted') throw new Error(sent?.outcome ?? 'not agreed to')
      return { factId: sent.factId, cost: (told as Cost | null)?.most ?? 0n }
    }
    await until('everybody has the ledger', async () => (await Promise.all([a, b, s].map(on => has(on, to).catch(() => 0n)))).every(n => n === HAVE))
    await until('the log says who its members are', async () => {
      const terms = await a.terms()
      return await a.cost(unsignedPayload(terms, drawUp(terms, { ...plan(alice, 1n), once: { id: onceId(null, new Uint8Array(28)) } }))) === null
    })
    const member = await send(a, alice, 5n), stranger = await send(s, sam, 7n)
    await until('both are final everywhere', () => [a, b, s].every(on => [member, stranger].every(x => on.status(x.factId) === 'final')))
    return { member: member.cost, stranger: stranger.cost, till: await has(b, TILL), bob: await has(b, to), sam: await has(b, keySigner(sam).principalId), problems: world.problems }
  } finally {
    await world.close()
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const { member, stranger, till, bob } = await runMembershipDemo()
  console.log(`a member paid ${member} for the work and a stranger ${stranger}, which is in the till: ${till}. Bob has ${bob}. All of it is final`)
  process.exit(0)
}
