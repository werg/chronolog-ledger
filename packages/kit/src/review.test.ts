import { describe, expect, it } from 'vitest'
import { rowId, sha256, toHex, txId, utf8, type LaidRow, type VersionedObject } from '@chronolog-ledger/core'
import {
  accountOf, allow, asset, asTreasury, defineAsset, forDays, pay, payAll, recognize, reviewIntent, sell, setAside, takeFrom, treasury, treasuryOf, unitOf, vest, vesting, type IntentPlan, type VestingTerms,
} from './index.js'
import { draft, purchase, TEST_LEDGER, TestLedger, testSigner } from './testing.js'

const alice = testSigner('alice'), bob = testSigner('bob'), carol = testSigner('carol'), [a, b, c] = [alice, bob, carol].map(s => s.principalId) as [Uint8Array, Uint8Array, Uint8Array]
function world() {
  const l = new TestLedger([alice, bob, carol], { programs: [vesting, treasury] }), usd = asset(TEST_LEDGER, a, { name: 'usd' }), art = asset(TEST_LEDGER, b, { name: 'art', kind: 'non-fungible' })
  l.apply(defineAsset(usd, [{ to: a, amount: 100n }]))
  l.apply(defineAsset(art, [1, 2].map(n => ({ to: b, unit: new Uint8Array(32).fill(n) }))))
  const known: VersionedObject[] = [], rows = new Map<string, LaidRow>()
  const review = (plan: IntentPlan, who = a) => reviewIntent(draft(TEST_LEDGER, plan), who, { object: ref => known.find(o => toHex(o.objectId) === toHex(ref.objectId)), row: id => rows.get(toHex(id)) })
  const lay = (plan: IntentPlan) => { const t = l.transaction(plan), id = rowId(txId(t.intent.body), 0); l.submit(t); const row = l.state.lying(id)!; rows.set(toHex(id), row); return { rowId: id, row } }
  return { l, usd, known, rows, review, lay, $: (amount: bigint) => ({ resourceId: usd.resourceId, amount }), work: (n: number) => unitOf(art.resourceId, new Uint8Array(32).fill(n)) }
}
const nothing = { gives: [], receives: [], pays: [], lays: [], settles: [], locks: [], concerns: [] }

describe('review before signing', () => {
  it('shows each side what they give and get, net of what returns', () => {
    const { $, review } = world(), plan = pay({ from: a, to: b, ...$(30n) })
    expect([review(plan), review(plan, b), review(plan, c)]).toMatchObject([{ ...nothing, gives: [$(30n)], pays: [{ to: b, ...$(30n) }] }, { ...nothing, receives: [$(30n)] }, { ...nothing, pays: [{ to: b, ...$(30n) }] }])
    expect(review(payAll(a, [{ to: a, ...$(100n) }]))).toMatchObject(nothing)
    expect(review(payAll(a, [{ to: b, ...$(30n) }, { to: a, ...$(9n) }]))).toMatchObject({ gives: [$(30n)] })
  })
  it('shows what is put up for sale as still theirs, and what a buyer pays for it', () => {
    const { $, work, review, lay, rows } = world(), up = sell({ from: b, sum: work(1), price: $(60n), until: forDays(1) })
    expect(review(up, b)).toMatchObject({ ...nothing, lays: [{ owner: b, ...work(1), laid: { terms: { of: $(0n).resourceId, least: 60n } } }] })
    const lying = lay(up), buy = takeFrom(lying, 1n, a)
    expect([review(buy), review(buy, b)]).toMatchObject([{ gives: [$(60n)], receives: [work(1)], concerns: [] }, { gives: [work(1)], receives: [$(60n)], concerns: [] }])
    rows.clear()
    expect(review(buy)).toMatchObject({ gives: [$(60n)], receives: [], concerns: [{ kind: 'unknown-row', rowId: toHex(lying.rowId) }] })
  })
  it('names the rules value goes under, and shows what comes out of a treasury\'s account', () => {
    const { l, $, known, review } = world(), [fund] = l.apply({ signers: [a], outputs: [treasuryOf({ threshold: 1n, members: [{ who: a, weight: 1n }] })] }) as [VersionedObject]
    known.push(fund)
    const t: VestingTerms = { beneficiary: b, canceller: null, resourceId: $(0n).resourceId, total: 100n, startMs: 1n, cliffMs: 1n, endMs: 2n }
    expect(review(vest(a, t))).toMatchObject({ gives: [$(100n)], pays: [], locks: [{ rules: { module: 'vesting', terms: t }, sums: [$(100n)] }], concerns: [] })
    expect(review(pay({ from: a, to: accountOf(fund), ...$(7n) }))).toMatchObject({ gives: [$(7n)], settles: [] })
    const out = payAll(asTreasury(fund, [a]), [{ to: b, ...$(5n) }])
    expect(review(out)).toMatchObject({ gives: [], receives: [], settles: [{ rules: { module: 'treasury' }, sums: [$(5n)] }], concerns: [] })
    expect(review(out, b).receives).toEqual([$(5n)])
    known.length = 0
    expect(review(out).concerns).toEqual([{ kind: 'unknown-input', objectId: toHex(fund.objectId) }])
  })
  it('reads an escrow and refuses to name altered terms', () => {
    const p = purchase(TEST_LEDGER, alice, bob), deal = p.agree(sha256(utf8('a desk'))), { ownership, datum } = p.lock(deal).outputs![0]!, { documentDigest, ...terms } = deal.deal
    expect(documentDigest).toHaveLength(32)
    expect(recognize({ ownership, datum: datum! })).toMatchObject({ module: 'escrow', terms })
    expect(recognize({ ownership, datum: datum!.slice(0, -1) })).toBeNull()
  })
  it('raises what it cannot vouch for', () => {
    const { l, $, review, known } = world(), kinds = (plan: IntentPlan) => review(plan).concerns.map(x => x.kind)
    const locked = vest(a, { beneficiary: b, canceller: null, resourceId: $(0n).resourceId, total: 100n, startMs: 1n, cliffMs: 1n, endMs: 2n })
    expect(kinds({ ...locked, outputs: [{ ...locked.outputs![0]!, datum: Uint8Array.of(0xf6) }] })).toEqual(['unknown-guard'])
    // Something anybody may have for nothing
    const free = setAside({ from: a, sum: $(5n), by: b, until: forDays(1) }), [t] = free.takes!
    expect([kinds(free), kinds({ ...free, takes: [{ ...t!, laid: { ...t!.laid!, terms: { ...t!.laid!.terms, by: null } } }] })]).toEqual([[], ['for-anybody']])
    const [fund] = l.apply({ signers: [a], outputs: [treasuryOf({ threshold: 1n, members: [{ who: a, weight: 1n }] })] }) as [VersionedObject], from = asTreasury(fund, [a])
    known.push(fund)
    expect([{}, { limits: { total: 5n } }].map(more => kinds(allow({ from, to: b, resourceId: $(0n).resourceId, ...more })))).toEqual([['unlimited-power'], []])
  })
})
