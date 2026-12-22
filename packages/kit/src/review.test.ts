import { describe, expect, it } from 'vitest'
import type { ResourceEntry, VersionedObject } from '@chronolog-ledger/core'
import { accountOf, allow, asset, buildIntent, credit, defineAsset, makeOffer, offer, pay, asTreasury, payAll, recognize, reviewIntent, takeOffer, transfer, treasury, treasuryOf, vest, vesting, type IntentPlan } from './index.js'
import { owned, purchase, TEST_LEDGER, TestLedger, testSigner } from './testing.js'
import { sha256, utf8 } from '@chronolog-ledger/core'

const alice = testSigner('alice'), bob = testSigner('bob'), a = alice.principalId, b = bob.principalId
function world() {
  const l = new TestLedger([alice, bob], { programs: [offer, vesting, treasury] })
  const usd = asset(TEST_LEDGER, a, { name: 'usd' }), art = asset(TEST_LEDGER, b, { name: 'art', kind: 'non-fungible' })
  const $ = (amount: bigint): ResourceEntry => ({ resourceId: usd.resourceId, amount }), works = (...ns: number[]): ResourceEntry => ({ resourceId: art.resourceId, units: ns.map(n => new Uint8Array(32).fill(n)) })
  const [money] = l.apply(defineAsset(usd, [{ to: a, entry: $(100n) }])) as [VersionedObject], [pieces] = l.apply(defineAsset(art, [{ to: b, entry: works(1, 2) }])) as [VersionedObject]
  const known = [money, pieces]
  const review = (plan: IntentPlan, who = a) => reviewIntent(buildIntent(TEST_LEDGER, plan), who, ref => known.find(o => o.objectId.every((x, i) => x === ref.objectId[i])))
  return { l, usd, $, works, money, pieces, known, review }
}

describe('review before signing', () => {
  it('shows each side what they give and get, net of change', () => {
    const { $, money, review, works, pieces } = world(), plan = transfer([money], a, b, $(30n))
    expect(review(plan)).toMatchObject({ gives: [$(30n)], receives: [], pays: [{ to: b, resources: [$(30n)] }], concerns: [] })
    expect(review(plan, b)).toMatchObject({ gives: [], receives: [$(30n)], pays: [{ to: a, resources: [$(70n)] }] })
    expect(review(transfer([pieces], b, a, works(2)), b).gives).toEqual([works(2)])
    expect(review(pay({ from: a, to: b, resourceId: $(0n).resourceId, amount: 7n }))).toMatchObject({ gives: [$(7n)], pays: [{ to: b, resources: [$(7n)] }] })
    expect(review({ signers: [a], inputs: [{ object: money }], outputs: [credit(a, $(100n))] })).toMatchObject({ gives: [], receives: [], pays: [] })
  })
  it('names the rules value goes under and comes out of', () => {
    const { l, $, works, money, pieces, known, review } = world(), t = { maker: b, price: $(60n), expiresMs: 5000n }
    const put: IntentPlan = { signers: [b], inputs: [{ object: pieces }], outputs: [makeOffer(t, pieces.resources)] }
    expect(review(put, b)).toMatchObject({ gives: [works(1, 2)], locks: [{ rules: { module: 'offer', terms: t } }], concerns: [] })
    const [up] = l.apply(put) as [VersionedObject]
    known.push(up)
    expect(review(takeOffer(up, t, a, { from: [money], change: [$(40n)] }))).toMatchObject({ gives: [$(60n)], receives: [works(1, 2)], settles: [{ rules: { module: 'offer' } }] })
  })
  it('shows what comes out of a treasury\'s account', () => {
    const { l, $, usd, known, review } = world(), [fund] = l.apply({ signers: [a], outputs: [treasuryOf({ threshold: 1n, members: [{ who: a, weight: 1n }] }, {})] }) as [VersionedObject]
    known.push(fund)
    expect(review(pay({ from: a, to: accountOf(fund), resourceId: usd.resourceId, amount: 7n })).gives).toEqual([$(7n)])
    const out = payAll(asTreasury(fund, [a]), [{ to: b, resourceId: usd.resourceId, amount: 5n }])
    expect(review(out)).toMatchObject({ gives: [], receives: [], settles: [{ rules: { module: 'treasury' }, draws: [$(5n)] }], concerns: [] })
    expect(review(out, b).receives).toEqual([$(5n)])
  })
  it('reads an escrow and refuses to name altered terms', () => {
    const p = purchase(TEST_LEDGER, alice, bob), deal = p.agree(sha256(utf8('a desk'))), lock = p.lock(p.coins[0]!, deal).outputs![0]!
    const { documentDigest, ...terms } = deal.deal
    expect(documentDigest).toHaveLength(32)
    expect(recognize({ ownership: lock.ownership, datum: lock.datum! })).toMatchObject({ module: 'escrow', terms })
    expect(recognize({ ownership: lock.ownership, datum: lock.datum!.slice(0, -1) })).toBeNull()
  })
  it('raises what it cannot vouch for', () => {
    const { usd, $, money, review, known } = world(), all: IntentPlan = { signers: [a], inputs: [{ object: money }], outputs: [] }
    const kinds = (plan: IntentPlan) => review(plan).concerns.map(c => c.kind)
    const locked = vest({ beneficiary: b, canceller: null, resourceId: usd.resourceId, total: 100n, startMs: 1n, cliffMs: 1n, endMs: 2n })
    expect(kinds({ ...all, outputs: [locked] })).toEqual([])
    expect(kinds({ ...all, outputs: [{ ...locked, datum: Uint8Array.of(0xf6) }] })).toEqual(['unknown-guard'])
    expect(kinds({ ...all, outputs: [{ ownership: { kind: 'immutable' }, resources: [$(100n)] }] })).toEqual(['frozen'])
    expect(kinds(allow({ from: a, to: b, resourceIds: [usd.resourceId] }))).toEqual(['unlimited-power'])
    expect(kinds(allow({ from: a, to: b, resourceIds: [usd.resourceId], limits: { total: 5n } }))).toEqual([])
    known.length = 0
    expect(kinds({ ...all, outputs: [{ ownership: owned(alice), resources: [$(100n)] }] })).toEqual(['unknown-input'])
  })
})
