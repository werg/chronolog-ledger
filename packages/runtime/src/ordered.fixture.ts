import { afterEach } from 'vitest'
import { fromHex, toHex } from '@chronolog-ledger/core'
import { asset, keySigner, pay, signTransition } from '@chronolog-ledger/kit'
import type { LedgerGenesis, LedgerProgramConfig } from '@chronolog-ledger/ledger-program'
import { notaryPolicy } from '@chronolog/peer-session'
import { MemoryBytesStore } from '@chronolog/peer-session/kernel'
import {
  admitAs, consensus, createLedgerLog, createLogIdentity, LEDGER_DOMAIN, openLedger, ordered, replicated, type LedgerProfile, type LedgerSession,
} from './index.js'
import { LedgerNetwork, ManualClock } from './testing.js'

export type Identity = ReturnType<typeof createLogIdentity>
export const SLACK = 1_000
export const TIMES = { slackMs: SLACK, intervalMs: 0 }
/** Who orders a test's ledger. */
export interface Kind { readonly name: string; readonly members: number; readonly profile: (keys: readonly string[], owner: string) => LedgerProfile; readonly seats: boolean }
export const ONE: Kind = { name: 'one orderer', members: 1, seats: false, profile: keys => ordered(keys[0]!, TIMES) }
export const CRASH: Kind = { name: 'a crash-tolerant committee of 3', members: 3, seats: true, profile: keys => replicated(keys, TIMES) }
/** A Byzantine committee with these weights. */
export const byzantine = (...weights: number[]): Kind => ({ name: `a Byzantine committee of ${weights.length}`, members: weights.length, seats: true,
  profile: keys => consensus(keys.map((key, i) => ({ key, weight: weights[i]! })), TIMES) })
export const BFT = byzantine(1, 1, 1, 1)
/** The same on a log that its owner governs, and whose authority it makes final: the members only order the ledger. */
export const OWNED: Kind = { ...BFT, profile: (keys, owner) => ({ ...BFT.profile(keys, owner), authorityFinality: notaryPolicy(owner, TIMES), voters: [] }) }
export const KINDS = [ONE, CRASH, BFT], COMMITTEES = [CRASH, BFT]

const networks: LedgerNetwork[] = []
afterEach(async () => { for (const n of networks.splice(0)) await n.close() })

/**
 * A log whose ledger `kind` orders: alice (its owner) and bob with a replica each, one replica a member,
 * and `more` replicas of others who belong to the log. Nothing is bound yet. Time stands still but for the test.
 */
export async function openLog(kind: Kind, more = 0) {
  const clock = new ManualClock(1_000_000), net = new LedgerNetwork(clock)
  networks.push(net)
  const [alice, bob, ...rest] = Array.from({ length: 2 + kind.members + more }, () => createLogIdentity()) as [Identity, Identity, ...Identity[]]
  const members = rest.slice(0, kind.members)
  const { genesis, facts } = createLedgerLog({ creator: alice, createdAtMs: clock.t, ...kind.profile(members.map(m => m.publicKeyHex), alice.publicKeyHex),
    initialAuthority: [bob, ...rest].flatMap(m => admitAs(m.publicKeyHex, 'writer')) })
  const stores = new Map<Identity, { readonly replica: MemoryBytesStore; readonly votes: MemoryBytesStore }>()
  const open = (who: Identity) => {
    if (!stores.has(who)) stores.set(who, { replica: new MemoryBytesStore(), votes: new MemoryBytesStore() })
    return openLedger({ genesis, identity: who, now: clock.now, store: stores.get(who)!.replica })
  }
  const a = await open(alice), b = await open(bob), others = await Promise.all(rest.map(open)), m = others.slice(0, kind.members)
  await a.session.ingestPeerFacts('authority', facts)
  const ref = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN, authorityCutMs: 1n, maxFuel: 10_000_000n }
  clock.t += 10
  const seat = (r: LedgerSession, who: Identity, create = true) =>
    net.seat(r, { store: stores.get(who)!.votes, ...(create ? { create: true as const } : {}) })
  /** Bind the ledger, link everyone and seat the committee (or only `seats` of it). */
  const start = async (content: Omit<LedgerGenesis, 'logId' | 'domainId'>, seats = m, roles: readonly string[] = [], more: Partial<LedgerProgramConfig> = {}) => {
    await a.bind({ ...ref, ...content }, { config: a.config({ roles, ...more }) })
    net.linkAll(a, b, ...others)
    await net.exchange()
    if (kind.seats) for (const r of seats) await seat(r, members[m.indexOf(r)]!)
  }
  return { clock, net, genesis, alice, bob, members, a, b, m, all: [a, b, ...others], more: rest.slice(kind.members), others: others.slice(kind.members), ref, open, seat, start, stores }
}

/** `openLog` with 100 coins at alice. */
export async function setup(kind: Kind, seats?: (m: readonly LedgerSession[]) => LedgerSession[], more = 0) {
  const log = await openLog(kind, more), { alice, bob, ref, clock, m } = log
  const [from, to] = [keySigner(alice), keySigner(bob)], coin = asset(ref, from.principalId, { name: 'coin', supply: 'fixed' })
  await log.start({ resources: [coin], accounts: [{ principalId: from.principalId, resourceId: coin.resourceId, amount: 100n }] }, seats?.(m))
  let count = 0
  /** Alice pays `amount` to `payee`, written on the replica `on`. */
  const send = async (on: LedgerSession, amount: bigint, payee = to.principalId, authorTimeMs = ++clock.t) =>
    on.submit(signTransition(ref, pay({ from: from.principalId, to: payee, resourceId: coin.resourceId, amount }), [from]), { commandId: `pay-${++count}`, authorTimeMs })
  const balance = async (on: LedgerSession, who: Uint8Array) => (await on.balances(toHex(who))).get(toHex(coin.resourceId)) ?? 0n
  /** What a replica says of facts. */
  const says = (on: LedgerSession, ...ids: string[]) => ids.map(id => [on.status(id), on.outcome(id)?.outcome])
  return { ...log, coin, send, balance, says, from: from.principalId, to: to.principalId }
}

const sequence = (r: LedgerSession) => r.session.finality(r.domain).sequence!
export const height = (r: LedgerSession) => sequence(r).height
export const head = (r: LedgerSession) => sequence(r).head
export const conflicts = (r: LedgerSession) => sequence(r).conflicts
