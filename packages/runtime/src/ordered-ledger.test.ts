import { describe, expect, it } from 'vitest'
import { encodeBalance, importedKey, sha256, toHex, utf8, type ImportedRow } from '@chronolog-ledger/core'
import { ESCROW_RIGHTS, keySigner, rightKey, signTransition } from '@chronolog-ledger/kit'
import { LedgerState, proveRow } from '@chronolog-ledger/ledger-program/world'
import { decodeKernelCbor, encodeKernelCbor } from '@chronolog/peer-session'
import {
  certifyState, createLogIdentity, exportRecord, finalState, importOf, installLedgerCheckpoint, LEDGER_DOMAIN, openLedger, replayRecord, sequenceCommittee, signAttestation, type LedgerSession,
} from './index.js'
import { believed, BFT, COMMITTEES, head, height, KINDS, ONE, onceNo, openLog, setup, QUIET, withoutReplica, type Kind } from './ordered.fixture.js'
import { beginning, enter, genesisOf, purchase } from './testing.js'

/** Whose word stands for this log's states: its owner's, or where the members govern it, theirs. */
const stateSigners = (kind: Kind, owner: LedgerSession, members: readonly LedgerSession[]) => kind === BFT ? members : [owner]

/**
 * The ledger on Chronolog's `settled-sequence` lane: what an order its members agree on is for. Every
 * test runs with one orderer, a crash-tolerant and a Byzantine committee, as far as it applies.
 */
describe.each(KINDS)('a ledger ordered by $name', kind => {
  it('settles one of two spends of one balance and refuses the other, the same everywhere', async () => {
    const { net, clock, a, b, m, send, balance, says, from, to } = await setup(kind)
    // Alice spends the same 100 twice at once, on two replicas that do not hear of each other
    net.cut(b)
    const carol = keySigner(createLogIdentity()).principalId, t = clock.t + 5
    const first = await send(a, 100n, to, t), second = await send(b, 100n, carol, t)
    expect([first.outcome, second.outcome]).toEqual(['accepted', 'accepted'])
    for (const r of [a, ...m]) net.link(b, r)
    await net.settle()
    const verdicts = says(a, first.factId, second.factId)
    expect(verdicts.map(v => v[1]).sort()).toEqual(['accepted', 'row:too_little'])
    for (const r of [a, b, ...m]) {
      expect(says(r, first.factId, second.factId)).toEqual(verdicts)
      expect(verdicts.map(v => v[0])).toEqual(['final', 'final'])
      expect([await balance(r, from), await balance(r, to) + await balance(r, carol)]).toEqual([0n, 100n])
      expect(head(r)).toBe(head(a))
    }
  })

  it('lets nothing that arrives late displace what is final', async () => {
    const { net, clock, a, b, m, send, balance, says, from, to } = await setup(kind)
    // Bob's replica is away and holds an earlier spend of all of it
    net.cut(b)
    const carol = keySigner(createLogIdentity()).principalId
    const early = await send(b, 100n, carol)
    clock.t += 50
    const later = await send(a, 60n)
    await net.settle()
    expect(says(a, later.factId)).toEqual([['final', 'accepted']])
    const before = { height: height(a), order: a.session.finalCommands(LEDGER_DOMAIN).map(c => c.factId) }
    for (const r of [a, ...m]) net.link(b, r)
    await net.settle()
    for (const r of [a, b, ...m]) {
      expect(says(r, later.factId, early.factId)).toEqual([['final', 'accepted'], ['final', 'row:too_little']])
      expect([await balance(r, from), await balance(r, to), await balance(r, carol)]).toEqual([40n, 60n, 0n])
      expect(r.session.finalCommands(LEDGER_DOMAIN).map(c => c.factId)).toEqual([...before.order, early.factId])
    }
    expect(height(a)).toBeGreaterThan(before.height)
  })

  it('refuses a fact older than the window everywhere, and what it would have changed stays', async () => {
    const { net, clock, a, b, m, send, balance, from, to } = await setup(kind)
    net.cut(b)
    const old = await send(b, 100n)
    await send(a, 1n)
    await net.settle()
    // Past the window (ten minutes) the members settle something else, which closes it
    clock.t += 600_000 + 5_000
    await send(a, 1n)
    await net.settle()
    for (const r of [a, ...m]) net.link(b, r)
    await net.settle()
    for (const r of [a, b, ...m]) {
      expect(r.session.factStatus(LEDGER_DOMAIN, old.factId)).toBe('refused')
      expect([await balance(r, from), await balance(r, to)]).toEqual([98n, 2n])
    }
    // Whoever wrote it wrote it again: it comes after the others now, and there isn't that much left
    expect([b.session.revisedWrite(old.factId) !== undefined, b.status(old.factId), b.outcome(old.factId)]).toEqual([true, 'final', 'row:too_little'])
  })

  it('starts a new replica from a checkpoint and goes on with the same order', async () => {
    const { net, clock, genesis, a, b, m, send, balance, says, from, to } = await setup(kind)
    for (const n of [1n, 2n, 3n]) await send(a, n)
    await net.settle()
    const fresh = await openLedger({ genesis, identity: createLogIdentity(), now: clock.now })
    net.link(fresh, b)
    const { installed, refused } = await installLedgerCheckpoint(a, fresh, stateSigners(kind, a, m))
    expect([installed, refused]).toEqual([[LEDGER_DOMAIN], []])
    expect([await balance(fresh, from), await balance(fresh, to), head(fresh)]).toEqual([94n, 6n, head(a)])
    const next = await send(a, 4n)
    await net.settle()
    expect(says(fresh, next.factId)).toEqual([['final', 'accepted']])
    expect([await balance(fresh, from), head(fresh)]).toEqual([90n, head(a)])
  })
})

describe.each(KINDS)('what leaves a ledger ordered by $name', kind => {
  it('shows what others act on as final once it is settled, on every replica', async () => {
    const { net, clock, alice, bob, a, all, ref, start } = await openLog(kind), buyer = keySigner(alice), seller = keySigner(bob)
    const p = purchase(ref, buyer, seller, { deadlineMs: BigInt(clock.t + 60_000) })
    await start(genesisOf(p.start))
    const sign = (plan: Parameters<typeof signTransition>[1], n: number) => signTransition({ ...ref, author: a.author }, { ...plan, once: { ...plan.once, id: onceNo(n) } }, [buyer, seller])
    const lock = sign(p.lock(sha256(utf8('One desk for 100.'))), 1), escrow = beginning(lock)
    expect((await enter(a, lock, { commandId: 'fund', authorTimeMs: ++clock.t })).outcome).toBe('accepted')
    expect((await enter(a, sign(p.release(escrow), 2), { commandId: 'release', authorTimeMs: ++clock.t })).outcome).toBe('accepted')
    const paid = { kind: 'state', thing: escrow.thing, rowKey: rightKey(ESCROW_RIGHTS.release) } as const
    expect((await a.readFinal(paid)).kind).toBe('pending')
    await net.settle()
    for (const r of all) expect(await r.readFinal(paid)).toMatchObject({ kind: 'final', answers: await a.read(paid) })
  })

  it('lets its members attest the same state, and another ledger check a row of it, also after the ledger went on', async () => {
    const { net, a, b, m, members, send, to, coin } = await setup(kind), row = (balance: bigint): ImportedRow => ({ kind: 'account', principalId: to, resourceId: coin.resourceId, balance })
    await send(a, 7n)
    expect(await finalState(a, sequenceCommittee(a.session.finality(LEDGER_DOMAIN).sequence!.policy!))).toBeNull()
    await net.settle()
    const { policy } = a.session.finality(LEDGER_DOMAIN).sequence!, committee = sequenceCommittee(policy!)
    const views = await Promise.all([a, b, ...m].map(r => finalState(r, committee)))
    for (const v of views) expect(v!.attestation).toEqual(views[0]!.attestation)
    const { attestation, state } = views[0]!, signatures = members.map(k => signAttestation(k.orders, attestation))
    await send(a, 1n)
    await net.settle()
    const certified = certifyState(committee, attestation, signatures), proof = await importOf(a, certified, state, row(7n))
    expect(believed(proof)).toBe('accepted')
    expect(believed({ ...proof, row: row(8n) })).toMatch(/^import:/)
    // Of a later state it is no proof
    const later = (await finalState(a, committee))!
    await expect(importOf(a, certified, later.state, row(8n))).rejects.toThrow('the certificate is over another state')
    // More than two thirds, always: most of a crash-tolerant committee orders the ledger and cannot speak for it
    const few = await importOf(a, certifyState(committee, attestation, signatures.slice(0, Math.floor(members.length * 2 / 3))), state, row(7n))
    expect(believed(few)).toBe('qc:insufficient_weight')
  })

  it('is run again from its record by somebody who trusts nobody, and shows up a state its members signed that never was', async () => {
    const { net, a, m, members, send, balance, to, coin, clock, genesis } = await setup(kind), { logId } = genesis
    await send(a, 7n)
    await net.settle()
    const committee = sequenceCommittee(a.session.finality(LEDGER_DOMAIN).sequence!.policy!), { attestation } = (await finalState(m[0]!, committee))!
    const record = await exportRecord(a), replayed = await replayRecord(record, { logId, now: clock.now }), own = (await finalState(replayed, committee))!
    expect(own.attestation).toEqual(attestation)
    expect(await balance(replayed, to)).toBe(7n)
    // All members sign a state in which seven more were paid: whoever believes them takes it, whoever ran the record does not
    const paid: ImportedRow = { kind: 'account', principalId: to, resourceId: coin.resourceId, balance: 14n }, lie = LedgerState.from([[...importedKey(paid), encodeBalance(14n)]])
    const proof = proveRow(lie, certifyState(committee, { ...attestation, domainStateRoot: lie.root }, members.map(k => signAttestation(k.orders, { ...attestation, domainStateRoot: lie.root }))), paid)
    expect(believed(proof)).toBe('accepted')
    expect(proof.certified.attestation.domainStateRoot).not.toEqual(own.attestation.domainStateRoot)
    // What makes it final cannot be left out, nor the log be another
    const read = decodeKernelCbor(record) as { genesis: { createdAtMs: number }; domains: Record<string, { entries: Uint8Array[]; certificates: unknown[] }> }
    const ledger = read.domains[LEDGER_DOMAIN]!, altered = (domain: object, genesis = read.genesis) => replayRecord(
      encodeKernelCbor({ ...read, genesis, domains: { ...read.domains, [LEDGER_DOMAIN]: { ...ledger, ...domain } } }), { logId, now: clock.now })
    const forged = ledger.entries.map(f => f.map((b, i) => i === f.length - 1 ? b ^ 1 : b))
    for (const some of [{ certificates: [] }, { entries: [] }, { entries: forged }]) expect((await finalState(await altered(some), committee))?.attestation.domainStateRoot).not.toEqual(own.attestation.domainStateRoot)
    await expect(altered({}, { ...read.genesis, createdAtMs: read.genesis.createdAtMs + 1 })).rejects.toThrow()
    await expect(replayRecord(record, { logId: '00'.repeat(32) })).rejects.toThrow('RECORD_OTHER_LOG')
  })

  // A vault that is closing takes only a later state, so of two states of one time the newer could not answer the older
  it('attests a state for each batch, no two of them at one time', async () => {
    const { net, a, send, clock } = await setup(kind)
    clock.t += 2 * QUIET
    const attested = async () => (await finalState(a, sequenceCommittee(a.session.finality(LEDGER_DOMAIN).sequence!.policy!)))!.attestation
    await send(a, 1n)
    await net.settle()
    const older = await attested()
    // The clock moves by as little as it can, and a payment the authority is already final past is settled at once
    const more = await send(a, 1n, undefined, clock.t - 2 * QUIET)
    await net.settle(1)
    const newer = await attested()
    expect([a.status(more.factId), toHex(newer.domainStateRoot) === toHex(older.domainStateRoot)]).toEqual(['final', false])
    expect(newer.executedThroughMs > older.executedThroughMs).toBe(true)
  })
})

describe('one orderer that crashes', () => {
  it('holds finality up while it is away and never settles a height twice when it is back', async () => {
    const { net, a, b, m: [orderer], members, open, send, says } = await setup(ONE)
    const one = await send(a, 1n)
    await net.settle()
    const settled = height(a)
    await net.stop(orderer!)
    const two = await send(a, 2n)
    await net.settle()
    for (const r of [a, b]) expect(says(r, one.factId, two.factId)).toEqual([['final', 'accepted'], ['provisional', 'accepted']])
    const back = await open(members[0]!)
    expect(height(back)).toBe(settled)
    net.link(back, a)
    await net.settle()
    for (const r of [a, b, back]) {
      expect(says(r, two.factId)).toEqual([['final', 'accepted']])
      expect(r.session.finality(LEDGER_DOMAIN).sequence!.conflicts).toEqual([])
    }
  })
})

describe.each(COMMITTEES)('$name', kind => {
  it('goes on without one member; back, it catches up and its vote counts again', async () => {
    const { net, a, b, m, members, open, send, says } = await setup(kind)
    await send(a, 1n)
    await net.settle()
    const gone = m.length - 1, others = m.slice(0, gone)
    await net.stop(m[gone]!)
    const missed: string[] = []
    for (const n of [2n, 3n]) { missed.push((await send(a, n)).factId); await net.settle() }
    await net.run(60_000, () => [a, b, ...others].every(r => missed.every(id => r.status(id) === 'final')))
    for (const r of [a, b, ...others]) expect(says(r, ...missed)).toEqual(missed.map(() => ['final', 'accepted']))
    // The same key on a disk that survived: its replica and its votes
    const back = await open(members[gone]!)
    expect(height(back)).toBeLessThan(height(a))
    for (const r of [a, b, ...others]) net.link(back, r)
    await net.seat(back)
    await net.settle()
    await net.run(60_000, () => missed.every(id => back.status(id) === 'final'))
    expect(says(back, ...missed)).toEqual(missed.map(() => ['final', 'accepted']))
    // Another one stops: what is left is a quorum only with the member that came back
    await net.stop(others[0]!)
    const last = await send(a, 4n)
    await net.settle()
    await net.run(60_000, () => [a, b, back, ...others.slice(1)].every(r => r.status(last.factId) === 'final'))
    for (const r of [a, b, back, ...others.slice(1)]) expect(says(r, last.factId)).toEqual([['final', 'accepted']])
  })

  it('settles nothing while too few are there, shows writes all the same, and settles them once enough are back', async () => {
    const { net, a, b, m, members, open, send, balance, says, to } = await setup(kind)
    const away = kind === BFT ? [2, 3] : [1, 2]
    for (const i of away) await net.stop(m[i]!)
    const paid = await send(a, 5n)
    await net.settle()
    for (const r of [a, b]) {
      expect(says(r, paid.factId)).toEqual([['provisional', 'accepted']])
      expect(await balance(r, to)).toBe(5n)
    }
    const i = away[0]!, back = await open(members[i]!)
    for (const r of [a, b, m[0]!]) net.link(back, r)
    if (kind === BFT) net.link(back, m[1]!)
    await net.seat(back)
    await net.settle()
    await net.run(60_000, () => [a, b, back].every(r => r.status(paid.factId) === 'final'))
    for (const r of [a, b, back]) expect(says(r, paid.factId)).toEqual([['final', 'accepted']])
  })

  it('takes a member back that lost its replica but kept what its keys signed: from a checkpoint', async () => {
    const { net, a, b, m, members, open, diskOf, send, says } = await setup(kind)
    await send(a, 1n)
    await net.settle()
    const gone = m.length - 1, others = m.slice(0, gone)
    await net.stop(m[gone]!)
    for (const n of [2n, 3n]) { await send(a, n); await net.settle() }
    diskOf(members[gone]!).replica = await withoutReplica(diskOf(members[gone]!).replica)
    const back = await open(members[gone]!)
    for (const r of [a, b, ...others]) net.link(back, r)
    expect((await installLedgerCheckpoint(a, back, stateSigners(kind, a, others))).refused).toEqual([])
    expect(head(back)).toBe(head(a))
    await net.seat(back)
    await net.stop(others[0]!)
    const last = await send(a, 4n)
    await net.settle()
    await net.run(60_000, () => [a, b, back, ...others.slice(1)].every(r => r.status(last.factId) === 'final'))
    for (const r of [a, b, back, ...others.slice(1)]) expect(says(r, last.factId)).toEqual([['final', 'accepted']])
  })
})
