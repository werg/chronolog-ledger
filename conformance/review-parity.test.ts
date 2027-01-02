import { describe, expect, it } from 'vitest'
import { array, bytes, encodeLedgerCbor, equalBytes, Deal, Give, ownHash, sha256, toCbor, toHex } from '@chronolog-ledger/core'
import { acting, asset, group, mayAsk, newAccount, ownerOf, pay, reviewIntent, rules, sheet, terms, type Asking, type Giving, type IntentPlan, type IntentReview, type Known, type Line, type Party, type Signable } from '@chronolog-ledger/kit'
import { program, TestLedger, TEST_LEDGER, testSigner } from '@chronolog-ledger/kit/testing'
import { answer, encode, obedient, oracle, random } from './ledger-fixtures.js'

/**
 * What somebody is shown before they sign (`packages/kit/src/review.ts`), held against two others: what the programs of a replica then do to everybody's accounts, and
 * the same sum in Lean, about which it is proved that no more leaves anybody than it says (`formal/lean/ChronologLedger/Review.lean`).
 */
const people = ['alice', 'bob', 'mallory'].map(testSigner), [alice, bob, mallory] = people.map(p => p.principalId) as [Uint8Array, Uint8Array, Uint8Array], account = program('account'), under = program('terms')
const assets = ['usd', 'gold'].map(name => asset(TEST_LEDGER, alice, { name }))
const find: Known = { isAccount: p => equalBytes(p, account.id), isTerms: p => equalBytes(p, under.id) }
interface Seen { readonly entry: Signable; readonly review: IntentReview }

/** Some 60 deals of three people, an account of two of them and one of the third's. */
function world(seed: number) {
  const r = random(seed), l = new TestLedger(people, { assets, accounts: people.flatMap(p => assets.map(a => ({ owner: p.principalId, resourceId: a.resourceId, amount: 1_000n }))) })
  const open = (...who: Uint8Array[]) => ({ at: l.apply({ asks: [newAccount(account.id, rules(group(1, ...who)))], signers: [who[0]!] })[0]!, program: account.id, who })
  const accounts = [open(mallory, alice), open(bob)], everybody = [...people.map(p => p.principalId), ...accounts.map(a => a.at)]
  for (const a of accounts) l.apply({ gives: assets.flatMap(x => pay({ from: a.who[0]!, to: a.at, resourceId: x.resourceId, amount: 300n }).gives!) })
  // Accounts for what is set aside: those where something lies, and all that there ever were
  const lying = new Map<string, terms.Aside>(), ever: Uint8Array[] = [], seen: Seen[] = [], counts = { accepted: 0, hiddenBefore: 0, lent: 0, taken: 0 }
  for (let i = 0; i < 120; i++) {
    const gives: Giving[] = [], asks: Asking[] = [], sum = () => ({ resourceId: r.pick(assets).resourceId, amount: BigInt(1 + r.below(20)) })
    const parties = accounts.map(a => acting(a, { signers: [r.pick(a.who)] }, r.chance(0.5) ? { notes: { n: new Uint8Array([i]) } } : {})), asked = parties.filter(() => r.chance(0.4))
    const from = () => r.pick<Party>([...people.map(p => p.principalId), ...asked]), idOf = (p: Party) => p instanceof Uint8Array ? p : p.at
    const partyOf = (id: Uint8Array): Party => parties.find(a => equalBytes(a.at, id)) ?? id
    const add = (plan: IntentPlan) => { gives.push(...plan.gives ?? []); asks.push(...plan.asks ?? []) }
    const taken = new Set<string>()
    for (let n = 1 + r.below(3); n > 0; n--) {
      const party = from(), at = r.chance(0.5) ? [...lying.keys()].find(x => !taken.has(x) && r.chance(0.3)) : undefined
      if (at) {
        taken.add(at)
        const a = lying.get(at)!, { terms: t, used } = terms.Kept.decode(l.state.said(a.at, terms.TERMS_KEY)!)
        const speaker = r.chance(0.3) ? partyOf(t.owner) : t.takers ? partyOf(r.pick(t.takers)) : party, taker = idOf(speaker)
        const to = equalBytes(taker, t.owner) ? r.pick(everybody) : t.to ?? (r.chance(0.6) ? taker : r.pick(everybody))
        add(terms.takeAside({ ...a, terms: t }, 1n + BigInt(r.below(Number(t.amount - used.all))), { taker, to, by: terms.speaking(speaker), payer: speaker }))
      } else if (r.chance(0.15)) gives.push({ from: { supply: assets[0]!.resourceId, by: alice }, amount: 5n, to: r.pick(everybody) })
      else if (r.chance(0.1)) gives.push({ from: { owner: alice, resourceId: assets[0]!.resourceId }, amount: 2n, to: { supply: assets[0]!.resourceId } })
      else if (r.chance(0.45)) {
        const owner = r.chance(0.5) ? idOf(party) : r.pick(everybody), until = terms.forDays(1 + r.below(9))
        const one = r.chance(0.5), what = sum()
        const said = one
          ? terms.said({ owner, of: what.resourceId, amount: what.amount, takers: [r.pick(everybody.filter(x => !equalBytes(x, owner)))], until })
          : terms.sale({ owner, sum: what, price: sum(), until })
        add(terms.setAside(terms.aside(under.id, said, sha256(new Uint8Array([seed, i, n]))), party))
      } else add(pay({ from: party, to: r.pick(everybody), ...sum() }))
    }
    const entry = l.sign({ gives, asks: [...asked, ...asks] }), before = l.state
    const review = reviewIntent(entry, alice, find)
    seen.push({ entry, review })
    // The last look of a window, which works it all out by itself, has nothing against what this review says, and does once the first thing that leaves somebody is gone from it
    const at = entry.deal.asks.map(a => a.at), near = reviewIntent(entry, [alice, ...at], find), shown = {
      goes: near.pays, destroys: near.destroys, concerns: 0, ambiguous: false, told: [], mayLeave: [], statements: [], shows: 0, reads: [], wants: near.wants,
      heard: entry.deal.asks.map((a, ask) => ({ ask, signers: a.forSigners ?? entry.deal.signers, accounts: a.forSigners ? [] : entry.deal.asks.slice(0, ask).map(x => x.at) })),
      salts: near.asks.flatMap((a, ask) => a.begins ? [{ ask, salt: entry.deal.asks[ask]!.first!.salt }] : []),
      nets: [[alice], ...at.map(a => [a])].map(of => { const { gives, receives } = sheet(near.lines, of); return { of, gives, gets: receives } }),
    }
    expect(mayAsk(entry.deal, [alice], find, () => true, shown), `${seed}/${i}`).toBe(true)
    if (near.pays.length > 0) expect(mayAsk(entry.deal, [alice], find, () => true, { ...shown, goes: near.pays.slice(1) }), `${seed}/${i}`).toBe(false)
    const done = l.run(entry)
    if (!done.ok) continue
    counts.accepted++
    l.state = done.state
    const begun = review.asks.filter(a => a.begins && a.terms)
    ever.push(...begun.map(a => a.at))
    for (const who of [...everybody, ...ever]) for (const { resourceId } of assets) {
      const said = sums(review.lines, who, resourceId)
      expect(done.state.balance(who, resourceId) - before.balance(who, resourceId), `${seed}/${i}`).toBe(said.arrives - said.leaves)
    }
    // Whoever loses something to another is told of just that, also where the other is asked too
    for (const x of review.lines) if (x.to && ownerOf(x) && !equalBytes(ownerOf(x)!, x.to)) {
      const mine = reviewIntent(entry, ownerOf(x)!, find)
      expect(mine.pays.some(p => equalBytes(p.to, x.to!) && equalBytes(p.resourceId, x.resourceId) && p.amount === x.amount)).toBe(true)
      if (asked.some(a => equalBytes(a.at, x.to!))) counts.hiddenBefore++
      if (review.asks.some(a => a.terms && equalBytes(a.at, x.to!))) counts.lent++
      if (ever.some(at => equalBytes(at, ownerOf(x)!))) counts.taken++
    }
    for (const a of begun) lying.set(toHex(a.at), { at: a.at, program: under.id, input: null, terms: a.terms! })
    for (const [at, a] of lying) if (!done.state.said(a.at, terms.TERMS_KEY)) lying.delete(at)
  }
  return { seen, counts }
}
/** What `Review.leaves` and `Review.arrives` are. */
const sums = (lines: readonly Line[], who: Uint8Array, resourceId: Uint8Array) => {
  const of = lines.filter(x => equalBytes(x.resourceId, resourceId)), all = (xs: readonly Line[]) => xs.reduce((n, x) => n + x.amount, 0n)
  return { leaves: all(of.filter(x => x.from.kind === 'account' && equalBytes(x.from.owner, who))), arrives: all(of.filter(x => x.to !== null && equalBytes(x.to, who))) }
}
/** What the accounts that are asked answer, as `Give`s out of the deal's sources, in the order of the review's lines. */
const answers = ({ entry: { deal }, review }: Seen): readonly Give[] => [
  ...review.asks.flatMap(({ wish }) => wish && 'gives' in wish ? wish.gives : []),
  ...review.asks.flatMap(({ at, takes }, i): Give[] => {
    const [pays] = deal.asks[i]!.pays
    if (!takes || !pays) return []
    const from = deal.from.findIndex(s => s.kind === 'account' && equalBytes(s.owner, at) && equalBytes(s.resourceId, pays.of))
    const parts = takes.kind === 'take' ? takes.parts : [{ to: pays.to, amount: takes.amount }]
    return parts.map(p => ({ to: { kind: 'account', owner: p.to }, from, owed: false, amount: p.amount }))
  }),
]

describe('what somebody is shown before they sign', () => {
  it.each([1, 2, 3, 4])('is what the ledger then does, and what Lean says: world %i', seed => {
    const { seen, counts } = world(seed)
    // Enough of what matters came up: accepted ones, payments to somebody who is asked as well, money that comes under terms and money that leaves them
    expect(counts.accepted).toBeGreaterThan(20)
    expect(Math.min(counts.hiddenBefore, counts.lent, counts.taken)).toBeGreaterThan(2)
    const keys = [alice, bob, mallory].flatMap(p => assets.map(a => [p, a.resourceId] as const))
    const said = oracle('review', seen.map(x => encodeLedgerCbor(array([bytes(Deal.encode(x.entry.deal)), bytes(ownHash(x.entry.own)), array(answers(x).map(Give.write)), toCbor(keys)]))))
    expect(said).toEqual(seen.map(({ review: { lines } }) => ({
      code: 'shown',
      lines: lines.map(x => ({ from: x.from.kind === 'made' ? { kind: 'made' } : { kind: x.from.kind, owner: toHex(x.from.owner) }, resourceId: toHex(x.resourceId), amount: String(x.amount), to: x.to && toHex(x.to) })),
      sums: keys.map(([p, a]) => { const { leaves, arrives } = sums(lines, p, a); return { leaves: String(leaves), arrives: String(arrives) } }),
    })))
  }, 60_000)
  it('says nothing of a give out of an account that the deal does not name, which is no deal', () => {
    const l = new TestLedger(people, { assets, accounts: [{ owner: alice, resourceId: assets[0]!.resourceId, amount: 9n }] })
    const { deal, own } = l.sign(pay({ from: alice, to: bob, resourceId: assets[0]!.resourceId, amount: 1n }))
    const wrong = { ...deal, gives: deal.gives.map(g => ({ ...g, from: 1 })) }, review = reviewIntent({ deal: wrong, own }, alice, find)
    expect([review.lines, sheet(review.lines, [alice]), l.enters({ deal: wrong })]).toEqual([[], { gives: [], receives: [] }, 'deal:malformed'])
    expect(oracle('review', [encode([Deal.encode(wrong), ownHash(own), [], []])])).toEqual([{ code: 'unexplained' }])
  })
  it.each([1, 2, 3])('says all that a contract nobody can read could let go, whatever it then answers: world %i', seed => {
    const r = random(seed), at = new Uint8Array(32).fill(41), readable: Known = { ...find, wordsOf: () => null }, everybody = [alice, bob, mallory, at], counts = { accepted: 0, capped: 0, refused: 0, left: 0 }
    const l = new TestLedger(people, { assets, standing: [{ at, program: obedient.id }], accounts: [alice, bob, at].flatMap(owner => assets.map(a => ({ owner, resourceId: a.resourceId, amount: 1_000n }))) })
    for (let i = 0; i < 150; i++) {
      const lies = r.chance(0.6), sum = () => ({ resourceId: r.pick(assets).resourceId, amount: BigInt(1 + r.below(20)) })
      // What the plan says it would give, and what it does answer: another sum, somebody else's money, somebody else who gets it, or it is destroyed
      const other = (g: Give, n: number): Give => ({ ...g, ...r.chance(0.4) && { amount: BigInt(1 + r.below(40)) }, ...r.chance(0.2) && { from: r.below(n) }, ...r.chance(0.3) && { to: { kind: 'account', owner: r.pick(everybody) } } })
      const ask: Asking = {
        at, program: obedient.id, signers: [alice], input: deal => answer({ gives: lies ? deal.gives.map(g => other(g, 4)) : deal.gives }),
        ...r.chance(0.5) && { maxGives: assets.map(a => ({ of: a.resourceId, max: BigInt(r.below(40)) })).sort((a, b) => toHex(a.of) < toHex(b.of) ? -1 : 1) },
      }
      const entry = l.sign({ asks: [ask], gives: [...Array.from({ length: 1 + r.below(3) }, () => pay({ from: ask, to: r.pick([alice, bob, mallory]), ...sum() }).gives![0]!), ...r.chance(0.4) ? pay({ from: bob, to: alice, ...sum() }).gives! : []] })
      const [part] = reviewIntent(entry, mallory, readable).asks, before = l.state, done = l.run(entry)
      expect(part!.told).not.toBe(null)
      if (!done.ok) { counts.refused++; continue }
      counts.accepted++
      l.state = done.state
      const own = entry.deal.gives.map(g => ({ ...g, source: entry.deal.from[g.from]! }))
      for (const { resourceId } of assets) {
        const may = part!.mayLeave.find(x => equalBytes(x.of, resourceId)), change = (who: Uint8Array) => done.state.balance(who, resourceId) - before.balance(who, resourceId)
        // What the signers give is theirs to answer for, line by line. The rest is the contract's
        const signed = (who: Uint8Array) => own.filter(g => g.source.kind === 'account' && equalBytes(g.source.resourceId, resourceId)).reduce((n, g) => n + (g.to.kind === 'account' && equalBytes(g.to.owner, who) ? g.amount : 0n) - (g.source.kind === 'account' && equalBytes(g.source.owner, who) ? g.amount : 0n), 0n)
        const left = -(change(at) - signed(at))
        if (left > 0n) counts.left++
        if (may?.most != null) counts.capped++
        expect(left <= (may ? may.most ?? left : 0n), `${seed}/${i}`).toBe(true)
        for (const who of [alice, bob, mallory]) if (change(who) !== signed(who)) expect(may!.to.some(x => equalBytes(x, who)), `${seed}/${i}`).toBe(true)
      }
    }
    expect(Math.min(counts.accepted, counts.capped, counts.refused, counts.left)).toBeGreaterThan(10)
  }, 60_000)
})
