import { afterEach } from 'vitest'
import { asset, keySigner, pay, type LedgerId } from '@chronolog-ledger/kit'
import { fromHex, onceId, toHex, type GenesisForm, type LogIdentity } from '@chronolog-ledger/core'
import { encodeKernelCbor, notaryPolicy, type LogSession, type SequencePolicy } from '@chronolog/peer-session'
import type { ShownWithKeys } from '@chronolog/peer-session/log-service'
type ShowRow = Parameters<LogSession['showRows']>[2][number]
type ShowRowsOptions = Parameters<LogSession['showRows']>[3]
import { ProtocolStepJournal } from '@chronolog/peer-session/committee'
import { MemoryBytesStore } from '@chronolog/peer-session/kernel'
import {
  admitAs, agreed, createLedgerLog, createLogIdentity, LEDGER_DOMAIN, loadLedgerPrograms, openLedger, type LedgerProfile, type LedgerSession, type Orderer, type RulesForm,
} from './index.js'
import { loadContract } from './content.js'
import { historyOf, takeHistory } from './history.js'
import { enter, genesisOf, give, LedgerNetwork, ManualClock, signed, type Start } from './testing.js'

export type Identity = LogIdentity
/** Somebody with a device, and the key they order with if the log names them for that. */
export interface Member extends Identity { readonly orders: Identity }
const member = (): Member => ({ ...createLogIdentity(), orders: createLogIdentity() })
export const orderer = (m: Member): Orderer => ({ key: m.publicKeyHex, orders: m.orders.publicKeyHex })
export const QUIET = 1_000
export const TIMES = { quietMs: QUIET, intervalMs: 0 }
/** Who orders a test's ledger. */
export interface Kind { readonly name: string; readonly members: number; readonly profile: (members: readonly Orderer[], owner: string) => LedgerProfile; readonly seats: boolean }
export const ONE: Kind = { name: 'one orderer', members: 1, seats: false, profile: ([one]) => agreed([one!], TIMES) }
export const CRASH: Kind = { name: 'a crash-tolerant committee of 3', members: 3, seats: true, profile: members => agreed(members, { ...TIMES, mayLie: false }) }
/** A Byzantine committee with these weights. */
export const byzantine = (...weights: number[]): Kind => ({ name: `a Byzantine committee of ${weights.length}`, members: weights.length, seats: true,
  profile: members => agreed(members.map((m, i) => ({ ...m, weight: weights[i]! })), TIMES) })
export const BFT = byzantine(1, 1, 1, 1)
/** The same on a log that its owner governs, and whose authority it makes final: the members only order the ledger. */
export const OWNED: Kind = { ...BFT, profile: (members, owner) => ({ ...BFT.profile(members, owner), authorityFinality: notaryPolicy(owner, TIMES), signers: undefined }) }
export const KINDS = [ONE, CRASH, BFT], COMMITTEES = [CRASH, BFT]

const networks: LedgerNetwork[] = []
afterEach(async () => { for (const n of networks.splice(0)) await n.close() })

/** What a machine keeps: its replica, and the journal of its ordering key. */
export interface Disk { replica: MemoryBytesStore; readonly signed: MemoryBytesStore }
/** What is left on a disk that lost its replica: what its keys signed. That of the device's key lies beside the replica, and without it the key votes no more. */
export async function withoutReplica(replica: MemoryBytesStore): Promise<MemoryBytesStore> {
  const left = new MemoryBytesStore()
  for (const key of await replica.keys('chronolog-consensus:')) await left.put(key, (await replica.get(key))!)
  return left
}
export const disk = (): Disk => ({ replica: new MemoryBytesStore(), signed: new MemoryBytesStore() })

/**
 * A log whose ledger `kind` orders: alice (its owner) and bob with a replica each, one replica a member,
 * and `more` replicas of others who belong to the log and could order it later. Nothing is bound yet. Time stands still but for the test, from `startMs` on.
 */
export async function openLog(kind: Kind, more = 0, startMs = 1_000_000) {
  const clock = new ManualClock(startMs), net = new LedgerNetwork(clock)
  networks.push(net)
  const alice = createLogIdentity(), passkey = createLogIdentity(), bob = createLogIdentity(), rest = Array.from({ length: kind.members + more }, member), members = rest.slice(0, kind.members)
  const profile = kind.profile(members.map(orderer), alice.publicKeyHex)
  const { genesis, entries } = createLedgerLog({ creator: alice, createdAtMs: clock.t, ...profile, signers: profile.signers ?? { proofs: { [passkey.id]: 'passkey' } },
    initialAuthority: [bob, ...rest].flatMap(m => admitAs(m.id, 'writer')) })
  const disks = new Map<Identity, Disk>()
  const diskOf = (who: Identity) => { if (!disks.has(who)) disks.set(who, disk()); return disks.get(who)! }
  /** A replica of `who`, on their disk or another; a member's has the journal of the key they order with, new if there is none yet. */
  const open = async (who: Identity | Member, { on = diskOf(who), now = clock.now }: { readonly on?: Disk; readonly now?: () => number } = {}) => openLedger({ genesis, identity: who, now, after: clock.after, store: on.replica, gatherMs: 0, termsProgram: loadContract('terms').id,
    ...('orders' in who ? { orderingKey: { publicKeyHex: who.orders.publicKeyHex, signingSeed: who.orders.signingSeed }, signing: await ProtocolStepJournal.open({ store: on.signed, logId: genesis.logId,
      signer: who.orders.publicKeyHex, owner: 'test', ...(await on.signed.keys('')).length ? {} : { create: true as const } }) } : {}) })
  const a = await open(alice), b = await open(bob), others: LedgerSession[] = []
  for (const who of rest) others.push(await open(who))
  const m = others.slice(0, kind.members), logId = fromHex(genesis.logId)
  await give(a, entries)
  const ref: LedgerId = { logId, domainId: LEDGER_DOMAIN }
  clock.t += 10
  /** Bind the ledger, link everyone and seat the committee (or only `seats` of it). What its voters decide holds at once unless `noticeMs` says otherwise. */
  const start = async (form: GenesisForm = {}, seats = m, config: RulesForm = {}, noticeMs: number | undefined = 0, contracts: NonNullable<Start['contracts']> = []) => {
    await a.bind({ ...await loadLedgerPrograms(), contracts }, form, config, { noticeMs })
    net.linkAll(a, b, ...others)
    await net.exchange()
    if (kind.seats) for (const r of seats) await net.seat(r)
  }
  /** Alice's device asks and her passkey agrees: from now on these order the ledger. What her replica says to it. */
  const nameOrderers = async (policy: SequencePolicy) => {
    const signers = () => a.session.authority!.latest().registers, { number, hash } = signers().signers.step, step = { number, hash }
    const asked = await a.session.submitAuthority([{ relation: 'signers_ask', step, changes: [{ orders: { [LEDGER_DOMAIN]: toHex(encodeKernelCbor({ verifier: policy.kind, policy })) } }] }])
    if (!asked.ok) return asked
    const key = await openLedger({ genesis, identity: passkey, now: clock.now })
    await takeHistory(key.session, 'authority', (await historyOf(a.session, 'authority'))!)
    const said = await key.session.submitAuthority([{ relation: 'signers_say', step, ask: [...signers().signersAsks.keys()][0]!, word: { yes: true } }])
    await takeHistory(a.session, 'authority', (await historyOf(key.session, 'authority'))!)
    return said
  }
  return { clock, net, genesis, nameOrderers, alice, passkey, bob, members, a, b, m, all: [a, b, ...others], more: rest.slice(kind.members), others: others.slice(kind.members), ref, open, start, diskOf }
}

/** `openLog` with 100 coins at alice. */
export async function setup(kind: Kind, seats?: (m: readonly LedgerSession[]) => LedgerSession[], more = 0) {
  const log = await openLog(kind, more), { alice, bob, ref, clock, m } = log
  const [from, to] = [keySigner(alice), keySigner(bob)], coin = asset(ref, from.principalId, { name: 'coin', supply: 'fixed' })
  await log.start(genesisOf({ assets: [coin], accounts: [{ owner: from.principalId, resourceId: coin.resourceId, amount: 100n }] }), seats?.(m))
  let count = 0
  /** Alice pays `amount` to `payee`, written on the replica `on`. One with a date of its own is never written again under another. */
  const send = async (on: LedgerSession, amount: bigint, payee = to.principalId, authorTimeMs?: number) => {
    clock.t++
    return enter(on, await signed(on, { ...pay({ from: from.principalId, to: payee, resourceId: coin.resourceId, amount }), once: { id: onceNo(++count) } }, [from]), { commandId: `pay-${count}`, ...(authorTimeMs === undefined ? {} : { authorTimeMs }) })
  }
  const balance = async (on: LedgerSession, who: Uint8Array) => (await on.balances(who)).get(toHex(coin.resourceId)) ?? 0n
  /** What a replica says of entries. */
  const says = (on: LedgerSession, ...ids: string[]) => ids.map(id => [on.status(id), on.outcome(id)])
  return { ...log, coin, send, balance, says, from: from.principalId, to: to.principalId }
}

/** Sign the final ledger state on `signers` and build a Chronolog `ShownWithKeys` proving `rows` under it. */
export async function showFrom(
  source: LedgerSession,
  signers: readonly LedgerSession[],
  rows: readonly ShowRow[],
  options: ShowRowsOptions = {},
): Promise<ShownWithKeys> {
  const bundle = await source.exportCheckpoint()
  if (!bundle) throw new Error('CHECKPOINT_NOT_FINAL')
  const signed = (await Promise.all(signers.map(s => s.session.signCheckpoint(bundle.base)))).filter(c => c !== null)
  if (!signed.length) throw new Error('CHECKPOINT_UNSIGNED')
  return source.session.showRows({ domain: source.domain, votes: signed.flatMap(c => c.votes) }, bundle.base, rows, options)
}

/** An `once` for a test's deal `n`, good for ever. */
export const onceNo = (n: number): Uint8Array => { const rest = new Uint8Array(28); new DataView(rest.buffer).setUint32(24, n); return onceId(null, rest) }

const sequence = (r: LedgerSession) => r.session.finality(r.domain).sequence!
export const height = (r: LedgerSession) => sequence(r).height
export const head = (r: LedgerSession) => sequence(r).head
export const conflicts = (r: LedgerSession) => sequence(r).conflicts
