import { describe, expect, it } from 'vitest'
import { keySigner } from '@chronolog-ledger/kit'
import {
  bftPolicy, bftVoteMessage, committeePolicy, encodeQuorumProof, sequenceBatchDigest, sequenceCommitteeId, signMLDSA65Sync,
  type LogSession, type MemberEquivocation, type SequenceBatch, type SequenceCertificate,
} from '@chronolog/peer-session'
import { MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { changeVoters, createLogIdentity, finalState, LEDGER_DOMAIN, openLedger, sequenceCommittee, type LedgerSession } from './index.js'
import { BFT, byzantine, conflicts, head, height, openLog, OWNED, setup, TIMES, type Identity } from './ordered.fixture.js'

/**
 * What a Byzantine committee keeps up while members lie, and what no longer holds when members with a
 * third of the weight or more do.
 */
type World = Awaited<ReturnType<typeof setup>>
type Side = ReturnType<LogSession['sequenceHost']>

/** A replica whose committee driver is told lies: `lie` replaces parts of its side of the domain. */
const liar = (honest: LedgerSession, lie: (side: Side) => Partial<Side>): LedgerSession => ({ domain: honest.domain, session: new Proxy(honest.session, {
  get(session, name) {
    if (name === 'sequenceHost') return (domain: string) => { const side = session.sequenceHost(domain); return { ...side, ...lie(side) } }
    const value = Reflect.get(session, name, session) as unknown
    return typeof value === 'function' ? value.bind(session) as unknown : value
  },
}) }) as unknown as LedgerSession

/**
 * A second replica under a member's key. Its clock is behind, so its batches are never the same as the
 * other one's, and it does not know the other: where both propose or vote, the member did so twice.
 */
const twinOf = (w: World, who: Identity) => openLedger({ genesis: w.genesis, identity: who, now: () => w.clock.t - 400 })
const fresh = () => ({ store: new MemoryBytesStore(), create: true as const })
const someone = () => keySigner(createLogIdentity()).principalId

describe('a Byzantine committee with a member that lies', () => {
  let lies = 0
  const proposing = (change: (batch: SequenceBatch, now: number) => SequenceBatch | null) => (side: Side): Partial<Side> => ({
    propose: chain => { const batch = side.propose(chain); if (batch) lies++; return batch && change(batch, side.now()) }, validate: () => 'valid' })
  const unknown = proposing(b => ({ ...b, ids: [...b.ids, 'ab'.repeat(32)] }))
  const settles = async (kind: typeof BFT, lying: number, lie: (side: Side) => Partial<Side>) => {
    const w = await setup(kind, m => m.filter((_, i) => i !== lying)), { net, clock, members, m, a, b, stores, send, balance, says, to } = w
    await net.seat(liar(m[lying]!, lie), { store: stores.get(members[lying]!)!.votes, create: true })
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
    // Five times the window, and a few rounds that came to nothing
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
    const caught = new Set<string>(), twin = await twinOf(w, members[3]!), [one, two, three, own] = m as [LedgerSession, LedgerSession, LedgerSession, LedgerSession]
    for (const r of [one, two, three]) await net.seat(r, { ...fresh(), onEquivocation: p => { caught.add(`${p.height}/${p.round}`) } })
    net.cut(own)
    for (const r of [a, one, two]) net.link(own, r)
    // One member hears both and can prove it
    for (const r of [b, two, three]) net.link(twin, r)
    await net.exchange()
    for (const r of [own, twin]) await net.seat(r, fresh())
    const paid: string[] = []
    for (let i = 0; i < 5; i++) {
      paid.push((await send(a, 1n)).factId, (await send(b, 1n)).factId)
      await net.settle()
    }
    expect(caught.size).toBeGreaterThan(0)
    await oneOfTwo(w, own, twin, [a, b, one, two, three], paid)
    expect([await balance(a, from), says(a, ...paid).every(s => s[1] === 'accepted'), to.length]).toEqual([10n, true, 32])
  })

  it('settles one of two spends when two of seven work together: both run twice, propose twice and vote for both', async () => {
    const w = await setup(byzantine(1, 1, 1, 1, 1, 1, 1), () => []), { net, members, m, a, b, send } = w
    const honest = m.slice(0, 5), owns = m.slice(5), twins = await Promise.all(members.slice(5).map(k => twinOf(w, k))), caught = new Set<string>()
    for (const r of honest) await net.seat(r, { ...fresh(), onEquivocation: p => { caught.add(proven(p)) } })
    // Three honest members hear the one story, three the other, and the liars of each story each other
    for (const r of owns) net.cut(r)
    for (const [liars, hearing] of [[owns, [a, ...honest.slice(0, 3)]], [twins, [b, ...honest.slice(2)]]] as const) {
      net.link(liars[0]!, liars[1]!)
      for (const l of liars) for (const r of hearing) net.link(l, r)
    }
    await net.exchange()
    for (const r of [...owns, ...twins]) await net.seat(r, fresh())
    const paid: string[] = []
    for (let i = 0; i < 7; i++) {
      paid.push((await send(i % 2 ? a : b, 1n)).factId)
      await net.settle()
    }
    // Both kinds of double signature were seen, from both liars
    expect([...new Set([...caught].map(c => c.split(' ')[0]))].sort()).toEqual(members.slice(5).map(k => k.publicKeyHex.slice(0, 8)).sort())
    expect([...caught].some(c => c.endsWith('proposal'))).toBe(true)
    await oneOfTwo(w, owns[0]!, twins[0]!, [a, b, ...honest], paid)
    // Eleven replicas do all the work themselves: a minute or more on a busy machine
  }, 240_000)
})
const proven = (p: MemberEquivocation) => `${p.member.slice(0, 8)} ${p.step}`

/** The liars show one spend of 80 to each side; once all is exchanged, `honest` settled one of them, the same, and all of `before`. */
async function oneOfTwo({ net, send, says, to }: World, here: LedgerSession, there: LedgerSession, honest: readonly LedgerSession[], before: readonly string[]) {
  const x = await send(here, 80n, to), y = await send(there, 80n, someone())
  await net.settle()
  expect(await net.run(120_000, () => [...before, x.factId, y.factId].every(id => honest.every(r => r.status(id) === 'final')))).toBe(true)
  const verdicts = says(honest[0]!, x.factId, y.factId)
  expect(verdicts.map(v => v[1]).sort()).toEqual(['accepted', 'account:insufficient'])
  for (const r of honest) expect([says(r, x.factId, y.factId), head(r), conflicts(r)]).toEqual([verdicts, head(honest[0]!), []])
}

describe('a committee whose members do not weigh alike', () => {
  it('settles nothing with exactly two thirds of the weight, and goes by weight, not by heads', async () => {
    // Twelve in all: more than eight are needed
    const { net, m, members, a, b, send, says, seat, all } = await setup(byzantine(3, 3, 3, 1, 1, 1), m => [m[0]!, m[1]!, m[3]!, m[4]!])
    const paid = await send(a, 1n)
    await net.settle()
    await net.run(60_000)
    for (const r of all) expect(says(r, paid.factId)).toEqual([['provisional', 'accepted']])
    await seat(m[5]!, members[5]!)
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
    const side = a.session.sequenceHost(LEDGER_DOMAIN), batch = side.propose(side.chain())!, { policy, epoch } = m[0]!.session.sequenceHost(LEDGER_DOMAIN).seat()!
    const digest = sequenceBatchDigest(genesis.logId, LEDGER_DOMAIN, batch), vote = bftVoteMessage(sequenceCommitteeId(genesis.logId, LEDGER_DOMAIN, policy, epoch), { type: 'precommit', height: 1, round: 0, digest })
    const by = (...signers: number[]): SequenceCertificate => ({ v: 1, logId: genesis.logId, domain: LEDGER_DOMAIN, batch,
      proof: encodeQuorumProof('bft-qc', signers.map(member => ({ member, signature: signMLDSA65Sync(members[member]!.signingSeed, vote) }))) })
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
    const w = await setup(OWNED, () => []), { net, members, m, a, b, send, says, clock } = w
    const [one, two, own3, own4] = m as [LedgerSession, LedgerSession, LedgerSession, LedgerSession], liars = members.slice(2)
    const twins = await Promise.all(liars.map(k => twinOf(w, k))), knows = async (r: LedgerSession) => {
      await r.session.ingestPeerFacts('authority', a.session.heldFacts('authority')!)
      await r.session.ingestPeerAnchors('authority', a.session.anchorStatements('authority'))
    }
    for (const r of [a, b, ...m]) net.cut(r)
    for (const r of twins) await knows(r)
    net.linkAll(a, one, own3, own4)
    net.linkAll(b, two, ...twins)
    await net.exchange()
    for (const r of [one, two, own3, own4, ...twins]) await net.seat(r, fresh())
    const x = await send(a, 100n), y = await send(b, 100n, someone())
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
    const honest = [a, b, one, two], names = liars.map(k => k.publicKeyHex).sort()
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
      expect(await r.readFinal()).toEqual({ kind: 'pending', reason: 'disputed' })
      expect([await r.exportCheckpoint(), await finalState(r, sequenceCommittee(bftPolicy(members.map(k => k.publicKeyHex))))]).toEqual([null, null])
    }
    expect(height(a)).toBe(1)

    // The owner names the batch to go on from, and who goes on
    for (const r of [own3, own4, ...twins]) await net.stop(r)
    clock.t += 10
    expect(await a.session.submitAuthority([{ relation: 'domain_finality', domain: LEDGER_DOMAIN,
      verifier: { verifier: 'bft-qc', policy: bftPolicy(members.slice(0, 2).map(k => k.publicKeyHex), { intervalMs: 0, start: { height: 1, head: head(a) } }) } }])).toMatchObject({ ok: true })
    for (let i = 0; i < 2; i++) await net.settle()
    // Who had settled the other history takes nothing back by itself, and says so
    for (const r of [b, two]) {
      expect(r.dispute()).toEqual({ lost: true, fromHeight: 1, signers: names, facts: shown(r) })
      expect([r.status(y.factId), (await r.readFinal()).kind]).toEqual(['provisional', 'pending'])
      await net.stop(r)
    }
    // They start again with an empty replica and get the history the owner named
    const again = [await openLedger({ genesis: w.genesis, identity: w.bob, now: clock.now }), await openLedger({ genesis: w.genesis, identity: members[1]!, now: clock.now })]
    for (const r of again) for (const s of [a, one]) net.link(r, s)
    net.link(again[0]!, again[1]!)
    await net.exchange()
    await net.seat(again[1]!, fresh())
    await net.settle()
    await net.run(60_000, () => again.every(r => r.status(next.factId) === 'final'))
    for (const r of [a, one, ...again]) expect([says(r, x.factId, y.factId), head(r), r.dispute()]).toEqual([[['final', 'accepted'], ['final', 'account:insufficient']], head(a), null])
  })
})

describe('a committee of which too many are gone for good', () => {
  it.each([['its owner governs', OWNED, true], ['its members govern', BFT, false]] as const)(
    'is replaced by the owner only on a log that %s', async (_, kind, replaced) => {
      const { net, clock, members, m, a, b, send } = await setup(kind)
      await send(a, 1n)
      await net.settle()
      for (const r of m.slice(2)) await net.stop(r)
      const paid = await send(a, 1n)
      await net.settle()
      clock.t += 10
      expect(await a.session.submitAuthority([{ relation: 'domain_finality', domain: LEDGER_DOMAIN,
        verifier: { verifier: 'bft-qc', policy: bftPolicy(members.slice(0, 2).map(k => k.publicKeyHex), { intervalMs: 0, start: { height: height(a), head: head(a) } }) } }])).toMatchObject(replaced ? { ok: true } : { ok: false, code: 'AUTHORITY_QUORUM_REQUIRED' })
      for (let i = 0; i < 3; i++) await net.settle()
      await net.run(60_000, () => b.status(paid.factId) === 'final')
      expect([a, b, m[0]!, m[1]!].map(r => r.status(paid.factId))).toEqual(Array(4).fill(replaced ? 'final' : 'provisional'))
    })
})

// Chronolog up to 0.3.3 judges the authority by its first signers for ever, so this change stops the log
it.fails('a committee hands over all it does, the authority too, and the old members can leave', async () => {
  const { a, b, m, others, more, seat, start, net, clock } = await openLog(BFT, 4), keys = more.map(k => k.publicKeyHex)
  await start({})
  for (const [i, r] of others.entries()) await seat(r, more[i]!)
  await net.settle()
  clock.t += 10
  const authority = (r: LedgerSession) => r.session.finality('authority').finalThroughMs ?? 0
  const handover = await m[0]!.propose([
    ...changeVoters(a.session.authority!.latest().registers, keys),
    { relation: 'domain_finality', domain: LEDGER_DOMAIN, verifier: { verifier: 'bft-qc', policy: bftPolicy(keys, { intervalMs: 0 }) } },
    { relation: 'domain_finality', domain: 'authority', verifier: { verifier: 'anchor-quorum', policy: committeePolicy(keys, 3, TIMES) } },
  ])
  for (const r of m.slice(1, 3)) { await net.settle(); await r.endorse(handover) }
  // Final past the handover itself: that takes the new members
  clock.t += 10
  const at = clock.t
  for (let i = 0; i < 3; i++) await net.settle()
  for (const r of m) { await net.stop(r); net.cut(r) }
  await net.settle()
  for (const r of [a, b, ...others]) expect(authority(r)).toBeGreaterThanOrEqual(at)
})
