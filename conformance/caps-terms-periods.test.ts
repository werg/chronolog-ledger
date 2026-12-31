import { describe, expect, it } from 'vitest'
import { decodeBalance, sha256, utf8 } from '@chronolog-ledger/core'
import { reviewIntent, terms } from '@chronolog-ledger/kit'
import { balanceKey } from '@chronolog-ledger/ledger-program/world'
import { program, TestLedger, testSigner } from '@chronolog-ledger/kit/testing'
import {
  alice, bob, carol, coin, fixed, give, has, leanRows, named, obedient,
  Scenario, tell, times,
} from './ledger-fixtures.js'
import { inRunner } from './runner.js'

const A = alice.principalId, B = bob.principalId, C = carol.principalId
const signs = (who: Uint8Array) => ({ taker: who, by: { signers: [who] } })
/** Set aside by Alice in a step of its own, in an account whose id is the same in every run. */
function set(s: Scenario, name: string, said: terms.Terms): terms.Aside {
  const a = terms.aside(program('terms').id, said, sha256(utf8(name)))
  s.run(name, terms.setAside(a, A))
  return a
}
const kept = (s: Scenario, a: terms.Aside) => s.said(a.at, terms.TERMS_KEY)
const lot = (s: Scenario, a: terms.Aside) => terms.lot(a.program, a.at, kept(s, a)!)
/** What is left in it. */
const left = (s: Scenario, a: terms.Aside) => kept(s, a) ? lot(s, a).has : 0n

function checkParity(scenarios: readonly Scenario[]) {
  const lean = leanRows(scenarios)
  for (const [i, s] of scenarios.entries()) {
    expect(named(s, lean[i]!.map(({ code }) => ({ code })))).toEqual(named(s, s.steps.map(x => ({ code: x.expected }))))
    inRunner(s)
  }
}

describe('caps on what a contract gives, one offer in several accounts and period limits under terms (in the runner of a replica, natively and in Lean)', () => {
  it('enforces Ask.maxGives spend ceilings and surfaces them in canonical review', () => {
    const usd = coin(alice, 'usd'), gold = coin(alice, 'gold')
    const CHEST = fixed(77)
    const s = new Scenario('ask maxGives ceilings', {
      assets: [usd, gold],
      standing: [{ at: CHEST, program: obedient.id }],
      accounts: [has(CHEST, usd, 200n), has(CHEST, gold, 100n), has(alice, usd, 50n)],
    })

    const capped = (maxGives: readonly { of: Uint8Array; max: bigint }[] | null) =>
      tell(CHEST, {}, { maxGives })

    // 1. Under cap accepted
    s.run('under cap accepted', {
      gives: [give(capped([{ of: usd.resourceId, max: 50n }]), usd, 30n, bob)],
    })

    // 2. Exact cap across multiple gives accepted
    s.run('exact cap across two gives accepted', {
      gives: [
        give(capped([{ of: usd.resourceId, max: 50n }]), usd, 20n, bob),
        give(capped([{ of: usd.resourceId, max: 50n }]), usd, 30n, carol),
      ],
    })

    // 3. Over cap in single give refused (`ask:exceeded_cap@4`)
    s.run('over cap refused', {
      gives: [give(capped([{ of: usd.resourceId, max: 25n }]), usd, 26n, bob)],
    }, 'ask:exceeded_cap@4')

    // 4. Over cap summed across two gives refused (`ask:exceeded_cap@4`)
    s.run('summed gives over cap refused', {
      gives: [
        give(capped([{ of: usd.resourceId, max: 25n }]), usd, 15n, bob),
        give(capped([{ of: usd.resourceId, max: 25n }]), usd, 11n, carol),
      ],
    }, 'ask:exceeded_cap@4')

    // 5. Unlisted asset refused (`ask:exceeded_cap@4`)
    s.run('unlisted asset refused', {
      gives: [give(capped([{ of: usd.resourceId, max: 100n }]), gold, 1n, bob)],
    }, 'ask:exceeded_cap@4')

    // 6. Empty cap list permits no gives, refuses any positive one
    s.run('empty maxGives allows zero gives', {
      asks: [tell(CHEST, {}, { maxGives: [] })],
    })
    s.run('empty maxGives refuses positive give', {
      gives: [give(capped([]), usd, 1n, bob)],
    }, 'ask:exceeded_cap@4')

    // 7. Stage 1 shape checks on malformed maxGives
    const sortedPair = [usd.resourceId, gold.resourceId].sort((a, b) => Buffer.compare(a, b))
    s.run('unsorted maxGives refused', {
      asks: [tell(CHEST)],
    }, 'ask:malformed@1', {
      edit: b => {
        b.asks[0]!.maxGives = [
          { of: sortedPair[1]!, max: 10n },
          { of: sortedPair[0]!, max: 10n },
        ]
      },
    })
    s.run('duplicate asset in maxGives refused', {
      asks: [tell(CHEST)],
    }, 'ask:malformed@1', {
      edit: b => {
        b.asks[0]!.maxGives = [
          { of: usd.resourceId, max: 10n },
          { of: usd.resourceId, max: 20n },
        ]
      },
    })
    s.run('maxGives > 16 entries refused', {
      asks: [tell(CHEST)],
    }, 'ask:malformed@1', {
      edit: b => {
        b.asks[0]!.maxGives = times(17, i => ({ of: sha256(utf8('cap ' + i)), max: 1n }))
          .sort((x, y) => Buffer.compare(x.of, y.of))
      },
    })
    s.run('maxGives cap >= 2^128 refused', {
      asks: [tell(CHEST)],
    }, 'ask:malformed@1', {
      edit: b => {
        b.asks[0]!.maxGives = [{ of: usd.resourceId, max: 1n << 128n }]
      },
    })

    checkParity([s])

    // The review that people see reports it
    const pAlice = testSigner('r-alice'), pBob = testSigner('r-bob')
    const l = new TestLedger([pAlice, pBob], { assets: [usd], accounts: [has(pAlice, usd, 100n)] })
    const cap = [{ of: usd.resourceId, max: 42n }]
    const entry = l.sign({ asks: [tell(null, {}, { maxGives: cap })], signers: [pAlice.principalId] })
    const kitRev = reviewIntent(entry, pAlice.principalId, { isAccount: () => false, isTerms: () => false })
    expect(kitRev.asks[0]!.maxGives).toEqual(cap)
  }, 120_000)

  it('takes from several accounts under the same terms, apart and together, with exact conservation in all of them', () => {
    const usd = coin(alice, 'usd'), gold = coin(alice, 'gold')
    const s = new Scenario('one offer in several accounts', { assets: [usd, gold], accounts: [has(alice, usd, 100n), has(bob, gold, 100n)] })
    const open = (amount: bigint, more: Partial<terms.Terms> = {}) => terms.said({ owner: A, of: usd.resourceId, amount, ...more })
    const balance = (who: Uint8Array, of: { resourceId: Uint8Array }) => { const row = s.row(balanceKey(who, of.resourceId)); return row ? decodeBalance(row) : 0n }

    // 1. 10 in four accounts, 3, 3, 2 and 2, which anybody takes from
    const four = [3n, 3n, 2n, 2n].map((amount, i) => set(s, 'share ' + i, open(amount)))
    expect(four.map(a => left(s, a))).toEqual([3n, 3n, 2n, 2n])

    // 2. Each is taken from apart from the others
    s.run('bob takes all of the first, carol one of the fourth', { asks: [terms.asksFor(four[0]!, 3n, signs(B)), terms.asksFor(four[3]!, 1n, signs(C))] })
    expect(kept(s, four[0]!)).toBeNull()
    expect(left(s, four[3]!)).toBe(1n)

    // 3. More than any of them has goes through the fewest that have it, the fullest first
    s.run('bob takes five across what is left', terms.takeAcross(four.slice(1).map(a => lot(s, a)), 5n, signs(B)))
    expect(four.map(a => left(s, a))).toEqual([0n, 0n, 0n, 1n])
    expect([balance(B, usd), balance(C, usd), balance(A, usd)]).toEqual([8n, 1n, 90n])

    // 4. Whole pieces in each cost what one account of all would have cost: 11 in pieces of 3 are 4 pieces
    const price = { of: gold.resourceId, least: 5n, per: 3n, as: null }
    const lots = [6n, 3n, 2n].map((amount, i) => set(s, 'lot ' + i, open(amount, { price })))
    const across = terms.takeAcross(lots.map(a => lot(s, a)), 11n, signs(B))
    s.run('a piece short is refused', { ...across, gives: across.gives!.map((g, i) => i ? g : { ...g, amount: g.amount - 1n }) }, 'deal:underpaid@5')
    s.run('bob buys all eleven', across)
    expect(lots.map(a => left(s, a))).toEqual([0n, 0n, 0n])
    expect([balance(A, gold), balance(B, gold), balance(B, usd)]).toEqual([20n, 80n, 19n])

    checkParity([s])
  }, 120_000)

  it('lets an agent draw so much in each period and no more, and its owner take back all at once', () => {
    const usd = coin(alice, 'usd')
    const s = new Scenario('period limits under terms', { assets: [usd], accounts: [has(alice, usd, 200n)] })
    s.now = 50_000n
    const MINUTE = 60_000n
    const limit = (period: terms.Period) => terms.said({ owner: A, of: usd.resourceId, amount: 100n, takers: [B], period, fromMs: 2n * MINUTE, until: terms.forDays(30) })

    // 1. A period that lets nothing through is none
    const unfit = (name: string, period: terms.Period) => s.run(name, terms.setAside(terms.aside(program('terms').id, limit(period), sha256(utf8(name))), A), 'no:2@4')
    unfit('a period of no length', { ms: 0n, amount: 10n })
    unfit('nothing in a period', { ms: MINUTE, amount: 0n })
    unfit('more in a period than there can be', { ms: MINUTE, amount: 1n << 128n })

    // 2. An allowance for agent Bob: 100 in all, at most 25 in a minute, from the second minute on
    const first = set(s, 'alice sets up a period limit for agent bob', limit({ ms: MINUTE, amount: 25n }))
    const draw = (a: terms.Aside, amount: bigint) => terms.takeAside(a, amount, signs(B))
    const used = (a: terms.Aside) => terms.Kept.decode(kept(s, a)!).used

    s.run('draw before it begins refused', draw(first, 10n), 'no:3@4', { time: 119_999n })
    s.run('draw above the period refused', draw(first, 26n), 'no:3@4', { time: 120_000n })
    s.run('two parts that together are above the period refused', { asks: [terms.asksFor(first, 15n, { ...signs(B), also: [{ to: B, amount: 11n }] })] }, 'no:3@4', { time: 120_000n })
    s.run('a draw in the first period', draw(first, 20n), 'accepted', { time: 120_000n })
    expect(used(first)).toEqual({ all: 20n, latest: 20n, period: 2n })
    s.run('more than is left of the period refused', draw(first, 6n), 'no:3@4', { time: 179_999n })
    s.run('what is left of the period', draw(first, 5n), 'accepted', { time: 179_999n })
    s.run('the next period', draw(first, 25n), 'accepted', { time: 180_000n })
    expect(used(first)).toEqual({ all: 50n, latest: 25n, period: 3n })

    // 3. The owner takes back all that is left, within the period and above what it gives
    s.run('owner takes back all that is left', terms.takeAside(first, 50n, signs(A)), 'accepted', { time: 180_005n })
    expect(kept(s, first)).toBeNull()

    // 4. Periods in which nobody drew are gone: after ten of them there is what one gives, not ten times that
    const idle = set(s, 'a second allowance, not drawn from for ten periods', limit({ ms: MINUTE, amount: 25n }))
    s.run('no more than one period gives after ten idle ones', draw(idle, 26n), 'no:3@4', { time: 780_000n })
    s.run('one draw after ten idle periods', draw(idle, 25n), 'accepted', { time: 780_000n })
    expect(used(idle).period).toBe(13n)
    s.run('no second draw at once', draw(idle, 1n), 'no:3@4', { time: 780_001n })
    s.run('nor just before the next period', draw(idle, 1n), 'no:3@4', { time: 839_999n })
    s.run('the next period opens on its own beat', draw(idle, 25n), 'accepted', { time: 840_000n })

    checkParity([s])
  }, 120_000)
})
