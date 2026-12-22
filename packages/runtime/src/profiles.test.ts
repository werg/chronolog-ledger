import { describe, expect, it } from 'vitest'
import { createLogIdentity, createLedgerLog, market, personal, team, type LedgerProfile } from './index.js'

const ids = Array.from({ length: 5 }, (_, i) => createLogIdentity({ signingSeed: new Uint8Array(32).fill(i + 1) }))
const keys = ids.map(i => i.publicKeyHex)
const domainsOf = (p: LedgerProfile) => createLedgerLog({ creator: ids[0]!, createdAtMs: 1000, ...p, domains: [{ domain: 'notes', topics: ['notes'] }] }).genesis.domains

describe('ledger presets', () => {
  it('make logs Chronolog accepts, and committees guard the ledger domain alone', () => {
    for (const p of [personal(keys[1]!), team()]) expect(domainsOf(p).map(d => d.domain)).toEqual(expect.arrayContaining(['ledger', 'notes']))
    const domains = domainsOf(market(keys.slice(1).map(key => ({ key }))))
    const named = (d: string) => JSON.stringify(domains.find(x => x.domain === d)).includes(keys[1]!)
    expect([named('ledger'), named('notes')]).toEqual([true, false])
  })
  it('needs more than two thirds of a committee, whatever the weights', () => {
    const quorum = (...weights: number[]) => (market(weights.map((weight, i) => ({ key: keys[i]!, weight }))).ledgerFinality as { quorum: number; equivocators: number })
    expect(quorum(1, 1, 1, 1)).toMatchObject({ quorum: 3, equivocators: 1 })
    expect(quorum(2, 2, 2, 1, 1)).toMatchObject({ quorum: 6, equivocators: 2 })
  })
  it('refuses a committee one member could break', () => {
    const members = (...weights: number[]) => () => market(weights.map((weight, i) => ({ key: keys[i]!, weight })))
    expect(members(1, 1, 1)).toThrow('COMMITTEE_INVALID')
    expect(members(4, 1, 1, 1)).toThrow('COMMITTEE_INVALID')
    expect(() => market([0, 1, 2, 2].map(i => ({ key: keys[i]! })))).toThrow('COMMITTEE_INVALID')
  })
})
