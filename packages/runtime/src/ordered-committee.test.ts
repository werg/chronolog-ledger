import { describe, expect, it, vi } from 'vitest'
import { keySigner } from '@chronolog-ledger/kit'
import {
  bftPolicy, bftVoteMessage, encodeQuorumProof, sequenceBatchDigest, sequenceCommitteeId, signMLDSA65Sync,
  type LogSession, type SequenceBatch, type SequenceCertificate,
} from '@chronolog/peer-session'
import { toHex } from '@chronolog-ledger/core'
import { createLogIdentity, LEDGER_DOMAIN, openLedger, type LedgerSession } from './index.js'
import { historyOf, takeHistory } from './history.js'
import { BFT, byzantine, conflicts, disk, head, height, OWNED, setup, type Member } from './ordered.fixture.js'

/**
 * What a Byzantine committee keeps up while members lie, and what no longer holds when members with a
 * third of the weight or more do.
 */
type World = Awaited<ReturnType<typeof setup>>
type Side = Awaited<ReturnType<LogSession['sequenceHost']>>

/** A replica whose committee driver is told lies: `lie` replaces parts of its side of the domain. */
const liar = (honest: LedgerSession, lie: (side: Side) => Partial<Side>): LedgerSession => ({ domain: honest.domain, session: new Proxy(honest.session, {
  get(session, name) {
    if (name === 'sequenceHost') return async (domain: string) => { const side = await session.sequenceHost(domain); return { ...side, ...lie(side) } }
    const value = Reflect.get(session, name, session) as unknown
    return typeof value === 'function' ? value.bind(session) as unknown : value
  },
}) }) as unknown as LedgerSession

/** A second replica under a member's keys, with a journal of its own that does not know the other's, nor the other: where both propose or vote, the member did so twice. */
const twinOf = (w: World, who: Member) => w.open(who, { on: disk() })
/** The same from a copy of the member's disk: it holds all that the key said, so it goes on at once. One with an empty journal hears from the others what the key said, and stays silent. */
async function copyOf(w: World, who: Member): Promise<LedgerSession> {
  const from = w.diskOf(who), to = disk()
  for (const part of ['replica', 'signed'] as const) for (const key of await from[part].keys('')) await to[part].put(key, (await from[part].get(key))!)
  return w.open(who, { on: to })
}
/** A twin's seat: it dates its batches a moment earlier, so they are never the same as the other one's. */
const otherwise = (twin: LedgerSession) => liar(twin, proposing((b): SequenceBatch => ({ ...b, atMs: b.atMs - 1 })))
/** The same replica, and what its seat says to the others. */
const heard = (replica: LedgerSession): { readonly seat: LedgerSession; readonly frames: Uint8Array[] } => {
  const frames: Uint8Array[] = []
  return { frames, seat: { domain: replica.domain, session: new Proxy(replica.session, { get(session, name) {
    if (name === 'attachCommittee') return (domain: string, receive: Parameters<LogSession['attachCommittee']>[1]) => {
      const { send, detach } = session.attachCommittee(domain, receive)
      return { detach, send: (frame: Uint8Array, to?: unknown) => { frames.push(frame); send(frame, to) } }
    }
    const value = Reflect.get(session, name, session) as unknown
    return typeof value === 'function' ? value.bind(session) as unknown : value
  } }) } as unknown as LedgerSession }
}
/** The steps at which one key signed one thing here and another there, as a member's message begins (Chronolog's `encodeBatchMessage`): the kind, the committee, height, round and member, a signature, and what it says. */
function twoStories(here: readonly Uint8Array[], there: readonly Uint8Array[]): { readonly kind: 'proposal' | 'prevote' | 'precommit'; readonly member: number }[] {
  const HEAD = 1 + 32 + 8 + 4 + 4, said = (frames: readonly Uint8Array[]) => new Map(frames.filter(f => f[0]! >= 1 && f[0]! <= 3).map(f => [toHex(f.subarray(0, HEAD)), toHex(f.subarray(HEAD + 3309))]))
  const other = said(there)
  return [...said(here)].filter(([place, what]) => (other.get(place) ?? what) !== what).map(([place]) => ({ kind: (['proposal', 'prevote', 'precommit'] as const)[Number(place[1]) - 1]!, member: Number.parseInt(place.slice(2 * (HEAD - 4), 2 * (HEAD - 3)), 16) }))
}
let lies = 0
const proposing = (change: (batch: SequenceBatch, now: number) => SequenceBatch | null) => (side: Side): Partial<Side> => ({
  propose: chain => { const batch = side.propose(chain); if (batch === null || batch === 'app-state') return batch; lies++; return change(batch, side.now()) }, validate: () => 'valid' })
const someone = () => keySigner(createLogIdentity()).principalId

describe('a Byzantine committee with a member that lies', () => {
  const unknown = proposing(b => ({ ...b, ids: [...b.ids, 'ab'.repeat(32)] }))
  const settles = async (kind: typeof BFT, lying: number, lie: (side: Side) => Partial<Side>) => {
    const w = await setup(kind, m => m.filter((_, i) => i !== lying)), { net, clock, m, a, b, send, balance, says, to } = w
    await net.seat(liar(m[lying]!, lie))
    const paid: string[] = [], started = clock.t, honest = [a, b, ...m.filter((_, i) => i !== lying)]
    lies = 0
    // Each member's turn to propose comes at least once
    for (let i = 0; i < 5; i++) {
      paid.push((await send(a, 1n)).factId, (await send(b, 1n)).factId)
      await net.settle()
    }
    expect(await net.run(60_000, () => paid.every(id => honest.every(r => r.status(id) === 'final')))).toBe(true)
    for (const r of honest) {
      expect(says(r, ...paid)).toEqual(paid.map(() => ['final', 'accepted']))
      expect([await balance(r, to), head(r), conflicts(r)]).toEqual([10n, head(a), []])
    }
    // Five times the wait, and a few rounds that came to nothing
    expect(clock.t - started).toBeLessThan(25_000)
    expect(lies).toBeGreaterThan(0)
  }
  it.each([
    ['names facts no one has', unknown],
    ['leaves payments out', proposing(b => ({ ...b, ids: [] }))],
    ['turns the order around', proposing(b => ({ ...b, ids: [...b.ids].reverse() }))],
    ['claims an authority no one is sure of', proposing((b, now) => ({ ...b, authorityMs: now, atMs: now }))],
    ['dates its batches a year ahead', proposing((b, now) => ({ ...b, atMs: now + 365 * 86_400_000 }))],
    ['dates its batches as far ahead as the others let it', proposing((b, now) => ({ ...b, atMs: now + 2_000 }))],
    ['never proposes', proposing(() => null)],
  ])('settles every payment in one order, and soon, when it %s', (_, lie) => settles(BFT, 3, lie))
  it('does so too when the liar has just under a third of the weight', () => settles(byzantine(3, 3, 3, 4), 3, unknown))

  it('settles one of two spends when a member runs twice under one key and tells each half another story', async () => {
    const w = await setup(BFT, () => []), { net, members, m, a, b, send, says, from, balance, to } = w
    const [one, two, three, own] = m as [LedgerSession, LedgerSession, LedgerSession, LedgerSession], here = heard(own)
    for (const r of [one, two, three, here.seat]) await net.seat(r)
    await send(a, 1n)
    await net.settle()
    const twin = await copyOf(w, members[3]!), there = heard(otherwise(twin)), stories = [here, there]
    net.cut(own)
    for (const r of [a, one, two]) net.link(own, r)
    for (const r of [b, two, three]) net.link(twin, r)
    await net.exchange()
    await net.seat(there.seat)
    const paid: string[] = []
    // Until the turn to say something came to the one who runs twice
    const twice = () => twoStories(stories[0]!.frames, stories[1]!.frames).length
    for (let i = 0; i < 5 || (twice() === 0 && i < 30); i++) {
      paid.push((await send(a, 1n)).factId, (await send(b, 1n)).factId)
      await net.settle()
    }
    expect(twice()).toBeGreaterThan(0)
    await oneOfTwo(w, own, twin, [a, b, one, two, three], paid)
    expect([await balance(a, from), says(a, ...paid).every(s => s[1] === 'accepted'), to.length]).toEqual([0n, true, 32])
  })

  it('settles one of two spends when two of seven work together: both run twice, propose twice and vote for both', async () => {
    const w = await setup(byzantine(1, 1, 1, 1, 1, 1, 1), () => []), { net, members, m, a, b, send } = w
    const honest = m.slice(0, 5), owns = m.slice(5), here = owns.map(heard)
    for (const r of [...honest, ...here.map(s => s.seat)]) await net.seat(r)
    await send(a, 1n)
    await net.settle()
    const twins = await Promise.all(members.slice(5).map(k => copyOf(w, k))), there = twins.map(t => heard(otherwise(t))), stories = [here, there]
    // Three honest members hear the one story, three the other, and the liars of each story each other
    for (const r of owns) net.cut(r)
    for (const [liars, hearing] of [[owns, [a, ...honest.slice(0, 3)]], [twins, [b, ...honest.slice(2)]]] as const) {
      net.link(liars[0]!, liars[1]!)
      for (const l of liars) for (const r of hearing) net.link(l, r)
    }
    await net.exchange()
    for (const { seat } of there) await net.seat(seat)
    const paid: string[] = []
    // Until both of them signed two things at one step, votes as well as batches: whose turn it is goes by keys, and those are drawn
    const twice = () => twoStories(...stories.map(side => side.flatMap(s => s.frames)) as [Uint8Array[], Uint8Array[]])
    const both = () => new Set(twice().map(t => t.member)).size === 2 && twice().some(t => t.kind === 'proposal')
    for (let i = 0; i < 7 || (!both() && i < 40); i++) {
      paid.push((await send(i % 2 ? a : b, 1n)).factId)
      await net.settle()
    }
    expect(both()).toBe(true)
    await oneOfTwo(w, owns[0]!, twins[0]!, [a, b, ...honest], paid)
    // Eleven replicas do all the work themselves: a minute or more on a busy machine
  }, 240_000)
})

/** Alice has paid 1 for each of `before` and one more. The liars show one spend of all that's left to each side; once all is exchanged, `honest` settled one of them, the same, and all of `before`. */
async function oneOfTwo({ net, send, says, to }: World, here: LedgerSession, there: LedgerSession, honest: readonly LedgerSession[], before: readonly string[]) {
  const left = 99n - BigInt(before.length), x = await send(here, left, to), y = await send(there, left, someone())
  await net.settle()
  expect(await net.run(120_000, () => [...before, x.factId, y.factId].every(id => honest.every(r => r.status(id) === 'final')))).toBe(true)
  const verdicts = says(honest[0]!, x.factId, y.factId)
  expect(verdicts.map(v => v[1]).sort()).toEqual(['accepted', 'deal:too_little'])
  for (const r of honest) expect([says(r, x.factId, y.factId), head(r), conflicts(r)]).toEqual([verdicts, head(honest[0]!), []])
}

describe('a committee whose members do not weigh alike', () => {
  it('settles nothing with exactly two thirds of the weight, and goes by weight, not by heads', async () => {
    // Twelve in all: more than eight are needed
    const { net, m, a, b, send, says, all } = await setup(byzantine(3, 3, 3, 1, 1, 1), m => [m[0]!, m[1]!, m[3]!, m[4]!])
    const paid = await send(a, 1n)
    await net.settle()
    await net.run(60_000)
    for (const r of all) expect(says(r, paid.factId)).toEqual([['provisional', 'accepted']])
    await net.seat(m[5]!)
    await net.run(60_000, () => a.status(paid.factId) === 'final')
    for (const r of [a, b, ...m]) expect(says(r, paid.factId)).toEqual([['final', 'accepted']])
  })
  it('needs half the heads when they weigh three quarters', async () => {
    const { net, m, a, send, says, all } = await setup(byzantine(3, 3, 3, 1, 1, 1), m => m.slice(0, 3))
    const paid = await send(a, 1n)
    await net.settle()
    await net.run(60_000, () => a.status(paid.factId) === 'final')
    for (const r of all) expect(says(r, paid.factId)).toEqual([['final', 'accepted']])
    expect(height(m[0]!)).toBe(1)
  })
  it('takes a certificate by the same count', async () => {
    const { net, genesis, members, m, a, send } = await setup(byzantine(3, 3, 3, 1, 1, 1), () => [])
    const paid = await send(a, 1n)
    await net.settle()
    const side = await a.session.sequenceHost(LEDGER_DOMAIN)
    // It proposes once it has looked whether the programs that the entry names are here
    const batch = await vi.waitFor(() => { const made = side.propose(side.chain()); expect(made).not.toBeNull(); return made as SequenceBatch }), { policy, epoch, step } = (await m[0]!.session.sequenceHost(LEDGER_DOMAIN)).seat()!
    const digest = sequenceBatchDigest(genesis.logId, LEDGER_DOMAIN, batch), vote = bftVoteMessage(sequenceCommitteeId(genesis.logId, LEDGER_DOMAIN, policy, step, epoch), { type: 'precommit', height: 1, round: 0, digest })
    const by = (...signers: number[]): SequenceCertificate => ({ v: 1, logId: genesis.logId, domain: LEDGER_DOMAIN, batch,
      proof: encodeQuorumProof('bft-qc', signers.map(member => ({ member, signature: signMLDSA65Sync(members[member]!.orders.signingSeed, vote) }))) })
    // 8 of 12, by two thirds of the heads or more; then 9, by half of them
    for (const few of [by(0, 1, 3, 4), by(0, 3, 4, 5)]) expect((await a.session.ingestCertificates([few])).accepted).toEqual([])
    expect(a.status(paid.factId)).toBe('provisional')
    expect((await a.session.ingestCertificates([by(0, 1, 2)])).accepted).toEqual([digest])
    expect(a.status(paid.factId)).toBe('final')
  })
})
describe('when members with a third of the weight or more lie', () => {
  it('two replicas can settle two different things; once they meet, both can prove who did it and stop, until the owner says which goes on', async () => {
    // Two of four. Each runs twice, once with each of two honest members who do not hear of each other
    const w = await setup(OWNED, () => [], 2), { net, members, m, a, b, send, says, clock } = w
    const [one, two, own3, own4] = m as [LedgerSession, LedgerSession, LedgerSession, LedgerSession], liars = members.slice(2)
    const twins = await Promise.all(liars.map(k => twinOf(w, k))), knows = async (r: LedgerSession) => takeHistory(r.session, 'authority', (await historyOf(a.session, 'authority'))!)
    for (const r of w.all) net.cut(r)
    for (const r of twins) await knows(r)
    net.linkAll(a, one, own3, own4)
    net.linkAll(b, two, ...twins)
    // Who may order later is there as well, and has what the owner has
    const [next1, next2] = w.others as [LedgerSession, LedgerSession]
    net.linkAll(next1, next2, a)
    for (const r of [next1, next2]) net.link(r, one)
    await net.exchange()
    for (const r of [one, two, own3, own4, ...twins]) await net.seat(r)
    // The owner's device closes the authority up to what it hears of, and that is `x`
    const y = await send(b, 100n, someone()), x = await send(a, 100n)
    await net.settle()
    // Both halves hear the owner's word on the authority
    await knows(b)
    await net.exchange()
    await net.run(60_000, () => a.status(x.factId) === 'final' && b.status(y.factId) === 'final')
    // Both are final, and they cannot both be true
    expect([says(a, x.factId), says(b, y.factId)]).toEqual([[['final', 'accepted']], [['final', 'accepted']]])
    expect([height(a), head(a) === head(b)]).toEqual([height(b), false])

    for (const r of [a, one]) for (const s of [b, two]) net.link(r, s)
    await net.settle()
    const honest = [a, b, one, two], names = liars.map(k => k.orders.publicKeyHex).sort()
    for (const r of honest) expect(conflicts(r).map(c => [...c.signers].sort())).toEqual([names])
    // The two certificates are the proof: whoever knows the log's authority can check it
    const judge = await openLedger({ genesis: w.genesis, identity: createLogIdentity(), now: clock.now }), [proof] = conflicts(b)
    await knows(judge)
    expect((await judge.session.ingestCertificates([proof!.a, proof!.b])).accepted).toHaveLength(2)
    expect(conflicts(judge).map(c => [...c.signers].sort())).toEqual([names])

    // Each side keeps what it had settled, and nothing goes on
    const next = await send(a, 1n)
    await net.settle()
    await net.run(60_000)
    // What each had shown as final is disputed, and no app is told it is final while it is
    const shown = (r: LedgerSession) => [{ factId: r === a || r === one ? x.factId : y.factId, outcome: 'accepted' }]
    for (const r of honest) {
      expect(r.dispute()).toEqual({ lost: false, fromHeight: 1, signers: names, facts: shown(r) })
      expect([x, y, next].map(f => r.status(f.factId))).toEqual(Array(3).fill('provisional'))
      expect(await r.readFinal({ kind: 'limits' })).toEqual({ kind: 'pending', reason: 'disputed' })
      expect(await r.exportCheckpoint()).toBeNull()
    }
    expect(height(a)).toBe(1)

    // Bob's replica has the other history for longer than the log's waiting time, and `two` was away meanwhile
    net.cut(two)
    for (let day = 0; day < 9; day++) { clock.t += 86_400_000; await net.exchange() }

    // The owner names others to order, and those go on from the history they have
    for (const r of [own3, own4, ...twins]) await net.stop(r)
    clock.t += 10
    expect(await w.nameOrderers(bftPolicy(w.more.map(k => k.orders.publicKeyHex), { intervalMs: 0 }))).toMatchObject({ ok: true })
    await net.exchange()
    for (const r of [next1, next2]) await net.seat(r)
    for (let i = 0; i < 2; i++) await net.settle()
    await net.run(60_000, () => height(a) > 1)
    // What was final for so long nobody but its person takes back
    expect(b.dispute()).toEqual({ lost: true, fromHeight: 1, signers: names, facts: shown(b) })
    expect([b.status(y.factId), (await b.readFinal({ kind: 'limits' })).kind]).toEqual(['provisional', 'pending'])
    await b.session.followOrderer(LEDGER_DOMAIN)
    // Whoever couldn't hear of it before goes over by itself, and somebody new gets the history the owner named
    const fresh = await w.open(createLogIdentity(), { on: disk() })
    for (const r of [two, fresh]) for (const s of [a, one, next1]) net.link(r, s)
    await net.exchange()
    await net.settle()
    const all = [a, b, one, two, next1, next2, fresh]
    expect(await net.run(60_000, () => a.status(next.factId) === 'final')).toBe(true)
    // What fell away with Bob's history, his device wrote again: it comes second there and buys nothing
    const again = b.session.revisedWrite(y.factId) ?? y.factId
    expect(await net.run(60_000, () => all.every(r => r.status(again) === 'final'))).toBe(true)
    for (const r of all) expect([says(r, x.factId, again), head(r), r.dispute()]).toEqual([[['final', 'accepted'], ['final', 'deal:too_little']], head(a), null])
    expect(says(b, y.factId)).toEqual([['final', 'deal:too_little']])
  })
})

it('is replaced by its owner, who governs alone, when too many of a committee are gone for good', async () => {
  const { net, clock, m, a, b, send, nameOrderers, others, more } = await setup(OWNED, undefined, 4)
  await send(a, 1n)
  await net.settle()
  for (const r of m.slice(2)) await net.stop(r)
  const paid = await send(a, 1n)
  await net.settle()
  clock.t += 10
  // Somebody who ordered here before and stays goes on; the owner's device alone is not enough for any of it
  expect(await nameOrderers(bftPolicy(more.map(k => k.orders.publicKeyHex), { intervalMs: 0 }))).toMatchObject({ ok: true })
  for (const r of others) await net.seat(r)
  for (let i = 0; i < 3; i++) await net.settle()
  await net.run(60_000, () => b.status(paid.factId) === 'final')
  for (const r of [a, b, m[0]!, m[1]!, ...others]) expect(r.status(paid.factId)).toBe('final')
})
