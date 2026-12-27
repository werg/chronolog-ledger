import { describe, expect, it } from 'vitest'
import { sequenceMembers, type SequencePolicy } from '@chronolog/peer-session'
import { admitAs, agreed, createLogIdentity, createLedgerLog, members, VOTER, type LedgerProfile, type OrderingTimes } from './index.js'

const ids = Array.from({ length: 5 }, (_, i) => createLogIdentity({ signingSeed: new Uint8Array(32).fill(i + 1) }))
const keys = ids.map(i => i.publicKeyHex), orders = ids.map((_, i) => createLogIdentity({ signingSeed: new Uint8Array(32).fill(i + 101) }).publicKeyHex)
const orderers = keys.map((key, i) => ({ key, orders: orders[i]! }))
const domainsOf = (p: LedgerProfile) => createLedgerLog({ creator: ids[0]!, createdAtMs: 1000, ...p, domains: [{ domain: 'notes', topics: ['notes'] }] }).genesis.domains

describe('ledger presets', () => {
  it('make logs Chronolog accepts, and committees guard the ledger domain alone', () => {
    for (const p of [members({ one: keys[1]! }), members({ owners: true })]) expect(domainsOf(p).map(d => d.domain)).toEqual(expect.arrayContaining(['ledger', 'notes']))
    const domains = domainsOf(members({ committee: keys.slice(1).map(key => ({ key })) }))
    const named = (d: string) => JSON.stringify(domains.find(x => x.domain === d)).includes(ids[1]!.id)
    expect([named('ledger'), named('notes')]).toEqual([true, false])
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
    const domain = (name: string) => JSON.stringify(genesis.domains.find(d => d.domain === name))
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
      expect(() => domainsOf(profile({ windowMs: 60_000 }))).not.toThrow()
      expect(() => profile({ quietMs: 5_000, windowMs: 5_000 })).toThrow('ORDERING_TIMES_INVALID')
    }
  })
  it('lets members order with a key that is no device\'s, and count by the same weights with both', () => {
    const { ledgerFinality, authorityFinality, signers } = agreed(orderers.slice(0, 4).map((m, i) => ({ ...m, weight: i ? 3 : 4 })))
    expect(new Set(sequenceMembers(ledgerFinality as SequencePolicy).map(m => `${m.key}/${m.weight}`))).toEqual(new Set(orders.slice(0, 4).map((k, i) => `${k}/${i ? 3 : 4}`)))
    expect(JSON.stringify(authorityFinality)).toContain(ids[0]!.id)
    expect(signers).toMatchObject({ devices: ids.slice(0, 4).map(i => i.id), need: 3 })
    expect(() => domainsOf(agreed([{ key: keys[0]!, orders: keys[0]! }]))).toThrow('ORDERING_KEY_IN_USE')
  })
  it('lets any two of three close the authority of a ledger with one orderer', () => {
    const profile = agreed([orderers[0]!], { keepers: [keys[1]!, keys[2]!] })
    expect(profile.authorityFinality).toMatchObject({ quorum: 2 })
    expect(JSON.stringify(profile.ledgerFinality)).not.toContain(keys[1]!)
    expect(() => domainsOf(profile)).not.toThrow()
    expect(() => agreed([orderers[0]!], { keepers: [keys[0]!, keys[1]!] })).toThrow('COMMITTEE_INVALID')
    expect(() => agreed(orderers, { keepers: [keys[1]!, keys[2]!] })).toThrow('COMMITTEE_INVALID')
    for (const few of [1, 2]) expect(() => agreed(orderers.slice(0, few + 1), { mayLie: few === 2 })).toThrow('COMMITTEE_INVALID')
    expect(() => agreed([])).toThrow('COMMITTEE_INVALID')
  })
})
