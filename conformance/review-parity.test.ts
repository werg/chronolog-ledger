import { describe, expect, it } from 'vitest'
import { array, bytes, encodeLedgerCbor, equalBytes, fromHex, Gives, IntentBody, toCbor, toHex, txId, type LaidRow } from '@chronolog-ledger/core'
import { acting, asset, forDays, group, newAccount, ownerOf, pay, reviewIntent, rules, sell, setAside, sheet, takeFrom, type IntentPlan, type IntentReview, type Line, type Taking } from '@chronolog-ledger/kit'
import { program, TestLedger, TEST_LEDGER, testSigner } from '@chronolog-ledger/kit/testing'
import { encode, oracle, random } from './ledger-fixtures.js'

/**
 * What somebody is shown before they sign (`packages/kit/src/review.ts`), held against two others: what the program of a replica then does to everybody's accounts, and
 * the same sum in Lean, about which it is proved that no more leaves anybody than it says (`formal/lean/ChronologLedger/Review.lean`).
 */
const people = ['alice', 'bob', 'mallory'].map(testSigner), [alice, bob, mallory] = people.map(p => p.principalId) as [Uint8Array, Uint8Array, Uint8Array], account = program('account')
const assets = ['usd', 'gold'].map(name => asset(TEST_LEDGER, alice, { name }))
interface Seen { readonly body: IntentBody; readonly rows: ReadonlyMap<string, LaidRow>; readonly review: IntentReview }

/** Some 60 transactions of three people, an account of two of them and one of the third's. */
function world(seed: number) {
  const r = random(seed), l = new TestLedger(people, { programs: [account.bytes], assets, accounts: people.flatMap(p => assets.map(a => ({ owner: p.principalId, resourceId: a.resourceId, amount: 1_000n }))) })
  const open = (...who: Uint8Array[]) => ({ thing: l.apply({ asks: [newAccount(account.id, rules(group(1, ...who)))], signers: [who[0]!] })[0]!, program: account.id, who })
  const accounts = [open(mallory, alice), open(bob)], everybody = [...people.map(p => p.principalId), ...accounts.map(a => a.thing)]
  for (const a of accounts) l.apply({ takes: assets.flatMap(x => pay({ from: a.who[0]!, to: a.thing, resourceId: x.resourceId, amount: 300n }).takes!) })
  const lying = new Set<string>(), seen: Seen[] = [], counts = { accepted: 0, hiddenBefore: 0, lent: 0 }
  for (let i = 0; i < 120; i++) {
    const takes: Taking[] = [], sum = () => ({ resourceId: r.pick(assets).resourceId, amount: BigInt(1 + r.below(20)) })
    const parties = accounts.map(a => acting(a, { signers: [r.pick(a.who)] }, r.chance(0.5) ? { notes: { n: new Uint8Array([i]) } } : {})), asked = parties.filter(() => r.chance(0.4)), from = () => r.pick<Taking['by']>([...people.map(p => p.principalId), ...asked])
    for (let n = 1 + r.below(3); n > 0; n--) {
      const party = from(), id = r.chance(0.5) ? [...lying].find(() => r.chance(0.3)) : undefined, row = id && l.state.lying(fromHex(id))
      if (row) takes.push(...takeFrom({ rowId: fromHex(id), row }, 1n + BigInt(r.below(Number(row.amount))), party).takes!)
      else if (r.chance(0.15)) takes.push({ from: { supply: assets[0]!.resourceId }, amount: 5n, to: r.pick(everybody), by: alice })
      else if (r.chance(0.1)) takes.push({ from: { owner: alice, resourceId: assets[0]!.resourceId }, amount: 2n, to: { supply: assets[0]!.resourceId }, by: alice })
      else if (r.chance(0.3)) takes.push(...setAside({ from: party, sum: sum(), by: r.pick(['me' as const, r.pick(everybody)]), until: forDays(1 + r.below(9)), ...r.chance(0.5) ? { owner: r.pick(everybody) } : {} }).takes!)
      else if (r.chance(0.3)) takes.push(...sell({ from: party, sum: sum(), price: sum(), until: forDays(3) }).takes!)
      else takes.push(...pay({ from: party, to: r.pick(everybody), ...sum() }).takes!)
    }
    const plan: IntentPlan = { takes, asks: asked }, { transaction } = l.sign(plan), { body } = transaction.intent, before = l.state
    const rows = new Map(body.rows.flatMap(x => { const row = x.kind === 'row' && before.lying(x.rowId); return row ? [[toHex(x.rowId), row] as const] : [] }))
    const review = reviewIntent(body, alice, { row: id => rows.get(toHex(id)), isAccount: p => equalBytes(p, account.id) })
    seen.push({ body, rows, review })
    const done = l.run(transaction)
    if (!done.ok) continue
    counts.accepted++
    l.state = done.state
    for (const who of everybody) for (const { resourceId } of assets) {
      const said = sums(review.lines, who, resourceId)
      expect(done.state.balance(who, resourceId) - before.balance(who, resourceId), `${seed}/${i}`).toBe(said.arrives - said.leaves)
    }
    // Whoever loses something to another is told of just that, also where the other is asked too
    for (const x of review.lines) if (x.to && ownerOf(x) && !equalBytes(ownerOf(x)!, x.to)) {
      const mine = reviewIntent(body, ownerOf(x)!, { row: id => rows.get(toHex(id)), isAccount: () => true })
      expect(mine.pays.some(p => equalBytes(p.to, x.to!) && equalBytes(p.resourceId, x.resourceId) && p.amount === x.amount)).toBe(true)
      if (asked.some(a => equalBytes(a.thing!, x.to!))) counts.hiddenBefore++
      if (x.laid) counts.lent++
    }
    for (const id of [...lying]) if (!done.state.lying(fromHex(id))) lying.delete(id)
    for (const [topic] of done.state.rows.filter(([, table]) => table === 'rows')) lying.add(topic.slice(topic.indexOf('/') + 1))
  }
  return { seen, counts }
}
/** What `Review.leaves` and `Review.arrives` are. */
const sums = (lines: readonly Line[], who: Uint8Array, resourceId: Uint8Array) => {
  const of = lines.filter(x => equalBytes(x.resourceId, resourceId)), all = (xs: readonly Line[]) => xs.reduce((n, x) => n + x.amount, 0n)
  return { leaves: all(of.filter(x => x.from.kind === 'free' && equalBytes(x.from.owner, who))), arrives: all(of.filter(x => x.laid === null && x.to !== null && equalBytes(x.to, who))) }
}

describe('what somebody is shown before they sign', () => {
  it.each([1, 2, 3, 4])('is what the ledger then does, and what Lean says: world %i', seed => {
    const { seen, counts } = world(seed)
    // Enough of what matters came up: accepted ones, payments to somebody who is asked as well, and money that comes under terms
    expect(counts.accepted).toBeGreaterThan(20)
    expect(Math.min(counts.hiddenBefore, counts.lent)).toBeGreaterThan(2)
    const keys = [alice, bob, mallory].flatMap(p => assets.map(a => [p, a.resourceId] as const))
    const said = oracle(['review'], seen.map(({ body, rows, review }) => encodeLedgerCbor(array([bytes(IntentBody.encode(body)), toCbor([...rows].map(([id, row]) => [fromHex(id), [row.owner, row.resourceId]])),
      array(review.asks.flatMap(({ wish }) => wish && 'gives' in wish ? wish.gives : []).map(Gives.write)), toCbor(keys)]))))
    expect(said).toEqual(seen.map(({ review: { lines } }) => ({
      code: 'shown',
      lines: lines.map(x => ({ from: x.from.kind === 'made' ? { kind: 'made' } : { kind: x.from.kind, owner: toHex(x.from.owner) }, resourceId: toHex(x.resourceId), amount: String(x.amount), to: x.to && toHex(x.to), free: x.laid === null })),
      sums: keys.map(([p, a]) => { const { leaves, arrives } = sums(lines, p, a); return { leaves: String(leaves), arrives: String(arrives) } }),
    })))
  }, 60_000)
  it('is nothing where a row isn\'t known', () => {
    const l = new TestLedger(people, { assets, accounts: [{ owner: alice, resourceId: assets[0]!.resourceId, amount: 9n }] })
    const row = { owner: bob, resourceId: assets[0]!.resourceId, amount: 3n, laid: { terms: { by: null, of: assets[1]!.resourceId, least: 0n, per: 1n, only: null, from: 0n, until: { kind: 'day', number: 9n }, bound: false }, form: null, lanes: null, standing: null } } as LaidRow
    const { transaction: { intent: { body } } } = l.sign(takeFrom({ rowId: txId(l.sign({ signers: [alice] }).transaction.intent.body), row }, 1n, alice)), review = reviewIntent(body, alice, { row: () => null, isAccount: () => false })
    expect([review.lines, review.concerns.map(c => c.kind), sheet(review.lines, [alice])]).toEqual([[], ['unknown-row'], { gives: [], receives: [] }])
    expect(oracle(['review'], [encode([IntentBody.encode(body), [], [], []])])).toEqual([{ code: 'unexplained' }])
  })
  it('surfaces Ask.maxGives identically in canonical Wasm review and kit reviewIntent', () => {
    const l = new TestLedger(people, { programs: [account.bytes], assets, accounts: [{ owner: alice, resourceId: assets[0]!.resourceId, amount: 500n }] })
    const [thing] = l.apply({ asks: [newAccount(account.id, rules(group(1, alice)))], signers: [alice] }) as [Uint8Array]
    l.apply(pay({ from: alice, to: thing, resourceId: assets[0]!.resourceId, amount: 200n }))
    const cap = [{ of: assets[0]!.resourceId, max: 50n }]
    const plan: IntentPlan = {
      takes: [pay({ from: { ...acting({ thing, program: account.id }, { signers: [alice] }), maxGives: cap }, to: bob, resourceId: assets[0]!.resourceId, amount: 30n }).takes![0]!],
    }
    const { transaction: { intent: { body } } } = l.sign(plan)
    const kitReview = reviewIntent(body, [alice, thing], { row: () => null, isAccount: p => equalBytes(p, account.id) })
    const [wasmReview] = l.state.ask(l.rules, [{ kind: 'review', intent: body, principals: [alice, thing] }])
    expect(kitReview.asks[0]!.maxGives).toEqual(cap)
    expect(wasmReview.asks[0]!.maxGives).toEqual(cap)
    expect(wasmReview.asks[0]!.speaksToWho).toBe(kitReview.asks[0]!.speaksToMe)
  })
})
