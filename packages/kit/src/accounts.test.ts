import { describe, expect, it } from 'vitest'
import { onceId, toHex } from '@chronolog-ledger/core'
import { asset, burn, defineAsset, issue, pay, payAll, signIntent, unitOf } from './index.js'
import { TEST_LEDGER, TestLedger, testSigner } from './testing.js'

const alice = testSigner('alice'), bob = testSigner('bob'), carol = testSigner('carol'), dave = testSigner('dave'), all = [alice, bob, carol, dave]
const [a, b, c, d] = all.map(s => s.principalId) as [Uint8Array, Uint8Array, Uint8Array, Uint8Array]
const unit = (n: number) => new Uint8Array(32).fill(n), LITTLE = 'row:too_little'

/** Alice has 100 ku, of which there may be 600; and two works. */
function world() {
  const l = new TestLedger(all), ku = asset(TEST_LEDGER, a, { name: 'ku', supply: 600n }), art = asset(TEST_LEDGER, a, { name: 'art', kind: 'non-fungible', supply: 'fixed' })
  l.apply(defineAsset(ku, a, [{ to: a, amount: 100n }]))
  l.apply(defineAsset(art, a, [1, 2].map(n => ({ to: a, unit: unit(n) }))))
  const $ = (amount: bigint) => ({ resourceId: ku.resourceId, amount }), send = (n: bigint, from = a, to = b) => pay({ from, to, ...$(n) })
  return { l, ku, art, $, send, balances: () => all.map(s => l.balance(s, ku)) }
}

describe('accounts', () => {
  it('pays from one account to another, as whoever signs for the payer says', () => {
    const { l, send, balances } = world()
    l.apply(send(30n))
    expect(balances()).toEqual([70n, 30n, 0n, 0n])
    expect(l.outcome(send(71n))).toBe(LITTLE)
    // The same with another's signature in place of hers
    const t = l.transaction(send(1n)), body = { ...t.intent.body, signers: [b] }
    expect(l.run({ ...t, intent: signIntent({ ...body, once: { ...body.once, at: b } }, all), keys: [bob.publicKey] }).code).toBe('row:not_signed')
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
    const { l, ku, art, $, balances } = world(), one = unitOf(art.resourceId, unit(2))
    expect([issue(ku, a, [{ to: b, amount: 200n }, { to: c, amount: 301n }]), issue(ku, b, [{ to: b, amount: 1n }]), issue(art, a, [{ to: a, unit: unit(3) }])].map(p => l.outcome(p))).toEqual(['supply:too_large', 'supply:not_allowed', 'supply:fixed'])
    l.apply(issue(ku, a, [{ to: b, amount: 200n }, { to: c, amount: 300n }]))
    l.apply(pay({ from: a, to: b, ...one }))
    expect(l.outcome(pay({ from: a, to: b, ...one }))).toBe(LITTLE)
    // Whoever has something may destroy it, and nobody else
    expect([burn(ku, b, $(200n)), burn(ku, b, $(201n)), burn(art, b, { unit: unit(2) }), burn(art, a, { unit: unit(2) })].map(p => l.outcome(p)))
      .toEqual(['accepted', LITTLE, 'accepted', LITTLE])
    l.apply(burn(ku, b, $(150n)))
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
