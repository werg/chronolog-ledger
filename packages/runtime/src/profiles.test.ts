import { describe, expect, it } from 'vitest'
import { sequenceMembers, type SequencePolicy } from '@chronolog/peer-session'
import { fromHex } from '@chronolog-ledger/core'
import { asset, keySigner, pay } from '@chronolog-ledger/kit'
import {
  admitAs, agreed, createLogIdentity, createLedgerLog, LEDGER_DOMAIN, loadLedgerPrograms, members, notaryPolicy,
  openLedger, reconcilePeerSessions, VOTER, type LedgerProfile, type OrderingTimes,
} from './index.js'
import { onceNo } from './ordered.fixture.js'
import { enter, genesisOf, give, signed } from './testing.js'

const ids = Array.from({ length: 5 }, (_, i) => createLogIdentity({ signingSeed: new Uint8Array(32).fill(i + 1) }))
const keys = ids.map(i => i.publicKeyHex), orders = ids.map((_, i) => createLogIdentity({ signingSeed: new Uint8Array(32).fill(i + 101) }).publicKeyHex)
const orderers = keys.map((key, i) => ({ key, orders: orders[i]! }))
const settingsOf = (p: LedgerProfile) => createLedgerLog({ creator: ids[0]!, createdAtMs: 1000, ...p, settings: { notes: { order: p.finality } } }).genesis.settings

describe('ledger presets', () => {
  it('make logs Chronolog accepts, and committees guard ledger and authority while leaving unrelated domains with owners', () => {
    for (const p of [members({ one: keys[1]! }), members({ owners: true })]) expect(Object.keys(settingsOf(p))).toEqual(expect.arrayContaining(['ledger', 'notes']))
    const profile = members({ committee: keys.slice(1).map(key => ({ key })) })
    expect(profile.authorityFinality).toMatchObject({ quorum: 3, equivocators: 1 })
    const { genesis } = createLedgerLog({ creator: ids[0]!, createdAtMs: 1000, ...profile, settings: { notes: { order: profile.finality } } })
    const named = (d: string) => JSON.stringify(genesis.settings[d]).includes(ids[1]!.id)
    expect([named('ledger'), named('authority'), named('notes'), named('/')]).toEqual([true, true, false, false])
    expect(genesis.settings['authority']?.order).toMatchObject({ policy: { quorum: 3, equivocators: 1 } })
    // Explicit authorityFinality override still wins over the committee default
    const customAuthority = notaryPolicy(keys[0]!)
    const overridden = createLedgerLog({ creator: ids[0]!, createdAtMs: 1000, ...profile, authorityFinality: customAuthority })
    expect(overridden.genesis.settings['authority']?.order).toMatchObject({ policy: customAuthority })
  })
  it('needs more than two thirds of a committee, whatever the weights', () => {
    const quorum = (...weights: number[]) => (members({ committee: weights.map((weight, i) => ({ key: keys[i]!, weight })) }).ledgerFinality as { quorum: number; equivocators: number })
    expect(quorum(1, 1, 1, 1)).toMatchObject({ quorum: 3, equivocators: 1 })
    expect(quorum(2, 2, 2, 1, 1)).toMatchObject({ quorum: 6, equivocators: 2 })
  })
  it('refuses a committee one member could break', () => {
    const committee = (...weights: number[]) => () => members({ committee: weights.map((weight, i) => ({ key: keys[i]!, weight })) })
    expect(committee(1, 1, 1)).toThrow('COMMITTEE_INVALID')
    expect(committee(4, 1, 1, 1)).toThrow('COMMITTEE_INVALID')
    expect(() => members({ committee: [0, 1, 2, 2].map(i => ({ key: keys[i]! })) })).toThrow('COMMITTEE_INVALID')
  })
  it('lets whoever is there vote on a ledger that its members settle, and needs four to begin', () => {
    const profile = members({ first: keys.slice(1), governors: keys.slice(0, 3), closingEveryMs: 30_000, groups: 4 }), { genesis, entries } = createLedgerLog({ creator: ids[0]!, createdAtMs: 1000, ...profile, initialAuthority: admitAs(keys[1]!, VOTER, 'one') })
    const domain = (name: string) => JSON.stringify(genesis.settings[name])
    expect([domain('ledger').includes('"settles":"topics"'), domain('ledger').includes('"oneLiarIn":20'), domain('ledger').includes('"groups":4')]).toEqual([true, true, true])
    // The role comes first, and who has it in the entry after that
    expect(entries).toHaveLength(2)
    expect(profile.signers).toMatchObject({ devices: ids.slice(0, 3).map(i => i.id), need: 3 })
    const governors = keys.slice(0, 3)
    for (const [first, by] of [[keys.slice(0, 3), governors], [[keys[0]!, ...keys.slice(0, 3)], governors], [keys, []]] as const) expect(() => members({ first, governors: by })).toThrow('COMMITTEE_INVALID')
    // Nobody can say that no one lies
    expect(() => createLedgerLog({ creator: ids[0]!, createdAtMs: 1000, ...members({ first: keys, governors, oneLiarIn: 0 }) })).toThrow('oneLiarIn')
  })
  it('sets how late a payment may come, under every agreed order, and never shorter than its own wait', () => {
    const profiles = [
      (o?: OrderingTimes) => agreed([orderers[0]!], o),
      (o?: OrderingTimes) => agreed(orderers.slice(0, 3), { ...o, mayLie: false }),
      (o?: OrderingTimes) => agreed(orderers.slice(0, 4), o)
    ]
    for (const profile of profiles) {
      expect(profile().ledgerFinality).toMatchObject({ windowMs: 600_000 })
      expect(profile({ windowMs: 60_000 }).ledgerFinality).toMatchObject({ windowMs: 60_000 })
      expect(() => settingsOf(profile({ windowMs: 60_000 }))).not.toThrow()
      expect(() => profile({ quietMs: 5_000, windowMs: 5_000 })).toThrow('ORDERING_TIMES_INVALID')
    }
  })
  it('lets members order with a key that is no device\'s, and count by the same weights with both', () => {
    const { ledgerFinality, authorityFinality, signers } = agreed(orderers.slice(0, 4).map((m, i) => ({ ...m, weight: i ? 3 : 4 })))
    expect(new Set(sequenceMembers(ledgerFinality as SequencePolicy).map(m => `${m.key}/${m.weight}`))).toEqual(new Set(orders.slice(0, 4).map((k, i) => `${k}/${i ? 3 : 4}`)))
    expect(JSON.stringify(authorityFinality)).toContain(ids[0]!.id)
    expect(signers).toMatchObject({ devices: ids.slice(0, 4).map(i => i.id), need: 3 })
    expect(() => settingsOf(agreed([{ key: keys[0]!, orders: keys[0]! }]))).toThrow('ORDERING_KEY_IN_USE')
  })
  it('lets any two of three close the authority of a ledger with one orderer', () => {
    const profile = agreed([orderers[0]!], { keepers: [keys[1]!, keys[2]!] })
    expect(profile.authorityFinality).toMatchObject({ quorum: 2 })
    expect(JSON.stringify(profile.ledgerFinality)).not.toContain(keys[1]!)
    expect(() => settingsOf(profile)).not.toThrow()
    expect(() => agreed([orderers[0]!], { keepers: [keys[0]!, keys[1]!] })).toThrow('COMMITTEE_INVALID')
    expect(() => agreed(orderers, { keepers: [keys[1]!, keys[2]!] })).toThrow('COMMITTEE_INVALID')
    for (const few of [1, 2]) expect(() => agreed(orderers.slice(0, few + 1), { mayLie: few === 2 })).toThrow('COMMITTEE_INVALID')
    expect(() => agreed([])).toThrow('COMMITTEE_INVALID')
  })

  it('finalizes committee payments when the sole owner is offline, when an uninvolved voter is offline, and catches up when the owner rejoins (issue #1)', async () => {
    const programs = await loadLedgerPrograms()
    async function runScenario(absent: 0 | 4, overrideOwnerAuthority = false) {
      const people = Array.from({ length: 5 }, () => createLogIdentity())
      const creator = people[0]!, voters = people.slice(1)
      const [issuer, sender, recipient] = people.map(p => keySigner(p))
      const from = sender!.principalId, to = recipient!.principalId
      let t = 10_000
      const timers = new Set<{ readonly i: number; readonly at: number; readonly fn: () => void }>()
      const after = (i: number) => (ms: number, fn: () => void) => {
        const timer = { i, at: t + ms, fn }
        timers.add(timer)
        return () => { timers.delete(timer) }
      }
      const profile = members({ committee: voters.map(v => ({ key: v.publicKeyHex })) })
      const { genesis, entries } = createLedgerLog({
        creator,
        createdAtMs: t - 1_000,
        ...profile,
        ...(overrideOwnerAuthority ? { authorityFinality: notaryPolicy(creator.publicKeyHex) } : {}),
        settings: { notes: { order: profile.finality } },
        initialAuthority: voters.flatMap(v => admitAs(v.publicKeyHex, 'writer')),
      })
      const replicas = await Promise.all(people.map((identity, i) => openLedger({
        genesis,
        identity,
        now: () => t,
        after: after(i),
      })))
      const owner = replicas[0]!, payer = replicas[1]!
      const ref = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN }
      const points = asset(ref, issuer!.principalId, { name: 'points', supply: 'fixed' })
      let online = [0, 1, 2, 3, 4]
      let seq = 0
      async function sync() {
        for (let pass = 0; pass < 2; pass++) {
          for (const i of online.slice(1)) await reconcilePeerSessions(replicas[online[0]!]!.session, replicas[i]!.session)
        }
      }
      async function step(ms: number) {
        t += ms
        for (const a of [...timers]) if (online.includes(a.i) && a.at <= t && timers.delete(a)) a.fn()
        for (const i of online) await replicas[i]!.session.publishVotes()
        await sync()
      }
      async function send(amount: bigint) {
        seq++
        const entry = await signed(payer, { ...pay({ from, to, resourceId: points.resourceId, amount }), once: { id: onceNo(seq) } }, [sender!])
        const r = await enter(payer, entry, { commandId: `payment-${seq}` })
        expect(r.outcome).toBe('accepted')
        await sync()
        return r.factId
      }
      async function expectBalances(id: string, expectedStatus: 'final' | 'provisional', balances: readonly [bigint, bigint]) {
        for (const i of online) {
          const r = replicas[i]!
          expect(r.status(id)).toBe(expectedStatus)
          expect(r.outcome(id)).toBe('accepted')
          const b = await r.readFinal({ kind: 'balance', owner: from, resourceId: points.resourceId }, { kind: 'balance', owner: to, resourceId: points.resourceId })
          expect(b.kind).toBe('final')
          if (b.kind === 'final') expect(b.answers).toEqual(balances)
        }
      }
      try {
        await give(owner, entries)
        await owner.bind(programs, genesisOf({ assets: [points], accounts: [{ owner: from, resourceId: points.resourceId, amount: 10n }] }))
        await sync()
        // Baseline payment with all 5 replicas online
        t += 100
        const first = await send(1n)
        for (let k = 0; k < 12; k++) await step(1_500)
        await expectBalances(first, 'final', [9n, 1n])

        // Take either the sole owner (0) or an uninvolved voter (4) offline
        online = online.filter(i => i !== absent)
        t += 100
        const second = await send(2n)
        for (let k = 0; k < 40; k++) await step(1_500)

        const statusWhileOffline = payer.status(second)
        if (overrideOwnerAuthority) {
          // With explicit owner-notary authorityFinality override, owner offline keeps payment provisional
          await expectBalances(second, 'provisional', [9n, 1n])
        } else {
          // Default members({ committee }) finalizes with either owner offline or one uninvolved voter offline
          await expectBalances(second, 'final', [7n, 3n])
        }

        // Offline replica rejoins and catches up cleanly to finalized [7, 3]
        online.push(absent)
        await sync()
        for (let k = 0; k < 12; k++) await step(1_500)
        await expectBalances(second, 'final', [7n, 3n])
        // Unrelated non-ledger domain (`notes`) still retains owner finality
        expect(JSON.stringify(genesis.settings['notes'])).toContain('"roles":["owner","admin"]')
        return statusWhileOffline
      } finally {
        await Promise.all(replicas.map(r => r.session.close()))
      }
    }

    // 1. Sole owner offline, all 4 committee voters online -> finalizes without owner, owner catches up on rejoin
    expect(await runScenario(0)).toBe('final')
    // 2. Uninvolved voter offline -> finalizes, voter catches up on rejoin
    expect(await runScenario(4)).toBe('final')
    // 3. Explicit authorityFinality override (owner notary) is still respected -> stalls while owner offline, finalizes on rejoin
    expect(await runScenario(0, true)).toBe('provisional')
  }, 120_000)
})
