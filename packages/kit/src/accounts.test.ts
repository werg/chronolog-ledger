import { describe, expect, it } from 'vitest'
import { onceId, toHex, type VersionedObject } from '@chronolog-ledger/core'
import {
  accountOf, allow, asPerson, asset, asTreasury, burn, defineAsset, issue, passOn, pay, payAll, person, personOf, revoke, treasury, treasuryOf, unitOf, type Party, type Signer,
} from './index.js'
import { TEST_LEDGER, TestLedger, testSigner } from './testing.js'

const alice = testSigner('alice'), bob = testSigner('bob'), carol = testSigner('carol'), dave = testSigner('dave'), all = [alice, bob, carol, dave]
const [a, b, c, d] = all.map(s => s.principalId) as [Uint8Array, Uint8Array, Uint8Array, Uint8Array]
const unit = (n: number) => new Uint8Array(32).fill(n), LITTLE = 'row:too_little', LIMIT = 'capability:quantitative_exceeded'

/** Alice has 100 ku and may make 500 more; and two works. */
function world() {
  const l = new TestLedger(all, { programs: [treasury, person] }), ku = asset(TEST_LEDGER, a, { name: 'ku' }), art = asset(TEST_LEDGER, a, { name: 'art', kind: 'non-fungible', supply: 'fixed' })
  const [mint] = l.apply(defineAsset(ku, [{ to: a, amount: 100n }], { mint: { to: a, limits: { total: 500n } } })) as [VersionedObject]
  l.apply(defineAsset(art, [1, 2].map(n => ({ to: a, unit: unit(n) }))))
  const $ = (amount: bigint) => ({ resourceId: ku.resourceId, amount }), send = (n: bigint, from: Party = a, to = b) => pay({ from, to, ...$(n) })
  return { l, ku, art, mint, $, send, balances: () => all.map(s => l.balance(s, ku)) }
}

describe('accounts', () => {
  it('pays from one account to another, as whoever signs for the payer says', () => {
    const { l, send, balances } = world()
    l.apply(send(30n))
    expect(balances()).toEqual([70n, 30n, 0n, 0n])
    expect([send(71n), { ...send(1n), signers: [b] }].map(p => l.outcome(p))).toEqual([LITTLE, 'row:not_signed'])
    // One after the other in one transaction, and all or none
    const split = (...n: bigint[]) => payAll(a, n.map((x, i) => ({ ...send(x).takes![0]!, resourceId: world().ku.resourceId, amount: x, to: [b, c, d][i]! })))
    expect(l.outcome(split(30n, 30n, 11n))).toBe(LITTLE)
    l.apply(split(30n, 30n, 10n))
    expect(balances()).toEqual([0n, 60n, 30n, 10n])
  })
  it('keeps equal payments apart, and a retry the same', () => {
    const { l, send, balances } = world(), once = { ...send(10n), once: { id: onceId(1, new Uint8Array(28)) } }
    l.apply(once)
    // The same id for another amount is a mistake and not a second payment
    expect([l.outcome(once), l.outcome({ ...send(11n), once: once.once })]).toEqual(['once:done', 'once:done'])
    l.apply(send(10n))
    expect(balances()).toEqual([80n, 20n, 0n, 0n])
  })
  it('makes, hands over and destroys, by amounts and by units', () => {
    const { l, ku, art, mint, $, balances } = world(), x = { asset: ku }, one = unitOf(art.resourceId, unit(2))
    expect(l.outcome(issue(x, a, [{ to: b, amount: 200n }, { to: c, amount: 301n }], mint))).toBe(LIMIT)
    expect(l.outcome(issue(x, b, [{ to: b, amount: 1n }], mint))).toBe('capability:not_held')
    l.apply(issue(x, a, [{ to: b, amount: 200n }, { to: c, amount: 300n }], mint))
    l.apply(pay({ from: a, to: b, ...one }))
    expect(l.outcome(pay({ from: a, to: b, ...one }))).toBe(LITTLE)
    // Whoever has something may destroy it, and nobody else
    expect([burn(x, b, $(200n)), burn(x, b, $(201n)), burn({ asset: art }, b, { unit: unit(2) }), burn({ asset: art }, a, { unit: unit(2) })].map(p => l.outcome(p)))
      .toEqual(['accepted', LITTLE, 'accepted', LITTLE])
    l.apply(burn(x, b, $(150n)))
    expect(balances()).toEqual([100n, 50n, 300n, 0n])
    expect(l.state.supply.get(toHex(ku.resourceId))).toMatchObject({ totalMinted: 600n, totalBurned: 150n, circulating: 450n })
  })
  it('matches a simple model over a random run', () => {
    const { l, send, balances } = world(), model = [100n, 0n, 0n, 0n]
    let x = 7
    const next = (n: number) => (x = (x * 1103515245 + 12345) & 0x7fffffff) % n
    for (let i = 0; i < 60; i++) {
      const from = next(4), to = next(4), n = BigInt(1 + next(60)), ok = model[from]! >= n, r = l.try(send(n, all[from]!.principalId, all[to]!.principalId))
      expect(r.code).toBe(ok ? 'accepted' : LITTLE)
      if (!r.ok) continue
      l.state = r.state
      model[from]! -= n
      model[to]! += n
      expect(balances()).toEqual(model)
    }
  })
})

describe('allowances', () => {
  // An account of a contract gives them: here a treasury of Alice's, and Alice as a person with a device
  const givers: readonly [string, (l: TestLedger) => (who: Signer) => Party & object][] = [
    ['a treasury', l => { const [o] = l.apply({ signers: [a], outputs: [treasuryOf({ threshold: 1n, members: [{ who: a, weight: 1n }] })] }); return who => asTreasury(o!, [who.principalId]) }],
    ['a person', l => { const [o] = l.apply({ signers: [a], outputs: [personOf({ devices: [a], waitMs: 1000n })] }); return who => asPerson(o!, who.principalId) }]]
  const setup = (open: (typeof givers)[number][1]) => {
    const w = world(), as = open(w.l), ours = as(alice) as Exclude<Party, Uint8Array>, account = accountOf(ours.object)
    w.l.apply(w.send(100n, a, account))
    const collect = (capability: VersionedObject, by: Uint8Array, n: bigint, to = by) => pay({ from: { ...ours, signers: [] }, to, ...w.$(n), allowance: { capability, by } })
    return { ...w, ours, theirs: as(bob) as Exclude<Party, Uint8Array>, account, collect, given: (more: object = {}) => w.l.apply(allow({ from: ours, to: b, resourceId: w.ku.resourceId, ...more }))[0]! }
  }
  it.each(givers)('of %s let a service collect once a period, for itself only, until they are revoked', (_, open) => {
    const { l, ku, ours, theirs, collect, given } = setup(open), cap = given({ recipient: b, limits: { period: { amount: 10n, lengthMs: 100n } } })
    expect(l.outcome(collect(cap, b, 11n))).toBe(LIMIT)
    expect(l.outcome(collect(cap, b, 10n, c))).toMatch(/^predicate:rejected/)
    expect(l.outcome({ ...collect(cap, b, 10n), uses: [] })).not.toBe('accepted')
    l.apply(collect(cap, b, 10n))
    expect(l.outcome(collect(cap, b, 1n))).toBe(LIMIT)
    l.now += 100n
    l.apply(collect(cap, b, 10n))
    expect(l.balance(bob, ku)).toBe(20n)
    l.now += 100n
    expect(l.outcome(revoke(theirs, cap))).toMatch(/^predicate:rejected/)
    expect(l.outcome(revoke(b, cap))).toBe('capability:revoker_unsigned')
    l.apply(revoke(ours, cap))
    expect(l.outcome(collect(cap, b, 10n))).toBe('capability:revoked')
  })
  it('are passed on in part, and stay bound by the one they came from', () => {
    const { l, ours, collect, given } = setup(givers[0]![1]), cap = given({ limits: { total: 100n }, delegationDepth: 1 })
    expect(l.outcome(passOn(cap, c, d, { limits: { total: 40n } }))).toBe('capability:not_held')
    const [small] = l.apply(passOn(cap, b, c, { limits: { total: 40n } })), [large] = l.apply(passOn(cap, b, d, { limits: { total: 5000n } }))
    expect(l.outcome(collect(small!, c, 41n))).toBe(LIMIT)
    l.apply(collect(small!, c, 39n))
    expect(l.outcome(collect(large!, d, 62n))).toBe(LIMIT)
    l.apply(collect(large!, d, 60n))
    l.apply(revoke(b, small!))
    expect([l.outcome(collect(small!, c, 1n)), l.outcome(collect(large!, d, 1n))]).toEqual(['capability:revoked', 'accepted'])
    l.apply(revoke(ours, cap))
    expect(l.outcome(collect(large!, d, 1n))).toBe('capability:revoked')
  })
})
