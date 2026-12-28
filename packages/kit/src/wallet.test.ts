import { describe, expect, it } from 'vitest'
import { onceId, onceUntil, toHex } from '@chronolog-ledger/core'
import { asset, bookAsked, defineAsset, entryPayload, formatAmount, parseAmount, pay, swap, unsigned, Wallet, type Approve, type AskBelow, type IntentPlan, type IntentReview, type Signable, type SignedEntry } from './index.js'
import * as terms from './terms.js'
import { program, TEST_LEDGER, TestLedger, testSigner } from './testing.js'

const alice = testSigner('alice'), bob = testSigner('bob'), mallory = testSigner('mallory'), a = alice.principalId, b = bob.principalId
function world() {
  const l = new TestLedger([alice, bob, mallory]), usd = asset(TEST_LEDGER, a, { name: 'usd' }), $ = (amount: bigint) => ({ resourceId: usd.resourceId, amount })
  l.apply(defineAsset(usd, a, [{ to: a, amount: 100n }]))
  l.now = BigInt(Date.now())
  const submitted: string[] = []
  const reads = { accountProgram: null, termsProgram: program('terms').id }, needs = async (below: AskBelow) => l.needs(below), ledger = { terms: async () => l.ref, ...reads, needs, bound: async (entry: Parameters<TestLedger['bound']>[0]) => l.bound(entry),
    submit: async (entry: SignedEntry, { commandId }: { commandId: string }) => {
      submitted.push(commandId)
      const result = l.run(l.entry(entry))
      if (!result.ok) return result.code
      l.state = result.state
      return 'accepted'
    } }
  const wallet = (who: typeof alice, approve: Approve = () => true) => new Wallet(ledger, who, approve)
  return { l, $, reads: { ...reads, needs }, submitted, wallet, send: (n: bigint) => pay({ from: a, to: b, ...$(n) }) }
}

describe('a wallet', () => {
  it('shows what an intent does before the key signs it, and sends nothing when its person declines', async () => {
    const { $, submitted, wallet, send } = world(), seen: IntentReview[] = []
    const shy = wallet(alice, review => { seen.push(review); return false })
    expect(await shy.send(send(30n))).toBeNull()
    expect([seen[0]!.gives, submitted]).toEqual([[$(30n)], []])
    const rent = onceId(Math.floor(Date.now() / 60_000) + 20, new Uint8Array(28))
    expect(await wallet(alice).send({ ...send(30n), once: { id: rent } })).toBe('accepted')
    expect(submitted).toEqual([toHex(rent)])
  })
  it('gives every plan an id nobody can guess and that ends, and leaves one that has its own', async () => {
    const { wallet, send } = world(), ids: Uint8Array[] = [], plan = send(30n), watched: Approve = (_, { deal }) => { ids.push(deal.once.id); return false }
    const own = onceId(7, new Uint8Array(28).fill(7)), began = Math.floor(Date.now() / 60_000)
    for (const p of [plan, plan, { ...plan, once: { id: own } }, { ...plan, once: { id: own } }]) await wallet(alice, watched).send(p)
    expect(new Set(ids.map(toHex)).size).toBe(3)
    expect(ids.slice(2)).toEqual([own, own])
    for (const id of ids.slice(0, 2)) expect(Math.abs(onceUntil(id)! - began - 7 * 24 * 60)).toBeLessThan(2)
  })
  it('reviews what this device holds, and signs what it reviewed', async () => {
    const { l, $, wallet, send } = world(), told: IntentReview[] = []
    // This device knows the program of what is set aside, so money that anybody could have for nothing says so to whoever is asked
    const open = terms.aside(program('terms').id, terms.said({ owner: a, of: $(1n).resourceId, amount: 1n }))
    await wallet(alice, r => { told.push(r); return false }).send(terms.setAside(open, a))
    expect(told[0]!.concerns).toEqual([{ kind: 'for-anybody', ask: 0 }])
    // An app that changes the intent while the person is reading it gets a signature on what was shown
    const drawn = l.draw(send(1n)), redirect = ({ deal }: Signable) => { (deal.gives[0] as { to: unknown }).to = { kind: 'account', owner: mallory.principalId } }
    const signature = await wallet(alice, () => { redirect(drawn); return true }).sign(drawn)
    expect(signature).not.toBeNull()
    expect(l.run(l.entry({ ...drawn, signatures: [signature!] }))).toMatchObject({ ok: false, code: 'auth:invalid_signature' })
  })
  it('enters nothing but what was reviewed', async () => {
    const { l, $, submitted, wallet, send } = world()
    l.entering(alice)
    expect(await wallet(alice, () => false).send(send(30n))).toBeNull()
    expect(submitted).toEqual([])
    // Neither the app nor somebody who signs beside them can change it once it was shown
    const plan = pay({ from: a, to: b, ...$(30n) }) as unknown as IntentPlan & { gives: { to: unknown }[] }
    expect(await wallet(alice, () => { plan.gives[0]!.to = mallory.principalId; return true }).send(plan)).toBe('accepted')
    const both = { ...send(10n), signers: [b] }, sly = { principalId: b, publicKey: bob.publicKey, sign: async (what: Signable) => {
      const signature = await wallet(bob).sign(what)
      ;(what.deal.gives[0] as { to: unknown }).to = { kind: 'account', owner: mallory.principalId }
      return signature
    } }
    expect(await wallet(alice).send(both, { cosigners: [sly] })).toBe('accepted')
    expect([alice, bob, mallory].map(who => l.balance(who, $(0n)))).toEqual([60n, 40n, 0n])
  })
  it('asks nobody to sign what counts more than the ledger allows', async () => {
    const { l, reads, submitted, send } = world(), plan = { ...send(30n), once: { id: onceId(Math.floor(Date.now() / 60_000) + 9, new Uint8Array(28)) } }, asked: IntentReview[] = []
    const drawn = l.draw(plan), book = bookAsked(l.ref, drawn), work = l.bound(entryPayload(l.ref, unsigned(l.ref, drawn), book, l.needs(book)))
    // Signatures count by their size, which is known before
    expect(l.bound(l.sign(plan).payload)).toBe(work)
    const wallet = (maxFuel: bigint) => new Wallet({ terms: async () => ({ ...l.ref, maxFuel }), ...reads, bound: async payload => l.bound(payload), submit: async () => { submitted.push('sent'); return 'sent' } }, alice, r => { asked.push(r); return true })
    await expect(wallet(work - 1n).send(plan)).rejects.toThrow(`LEDGER_WORK_TOO_LARGE:${work}>${work - 1n}`)
    expect([asked, submitted]).toEqual([[], []])
    expect(await wallet(work).send(plan)).toBe('sent')
  })
  it('collects the signatures of others, each on their own review', async () => {
    const { l, $, wallet } = world(), eur = asset(TEST_LEDGER, b, { name: 'eur' }), theirs = { resourceId: eur.resourceId, amount: 5n }
    l.apply(defineAsset(eur, b, [{ to: b, amount: 5n }]))
    const plan = swap({ who: a, gives: [$(100n)] }, { who: b, gives: [theirs] })
    const views: IntentReview[] = [], bobs = wallet(bob, r => { views.push(r); return views.length > 1 })
    const cosigner = { principalId: b, publicKey: bob.publicKey, sign: (what: Signable) => bobs.sign(what) }
    expect(await wallet(alice).send(plan, { cosigners: [cosigner] })).toBeNull()
    expect(await wallet(alice).send(plan, { cosigners: [cosigner] })).toBe('accepted')
    expect([views[0]!.gives, views[0]!.receives]).toEqual([[theirs], [$(100n)]])
  })
})

it('reads and writes amounts as people do, exactly', () => {
  for (const [text, decimals, amount] of [['12.5', 2, 1250n], ['0.01', 2, 1n], ['7', 0, 7n], ['12345678901234567890.000000000000000001', 18, 12345678901234567890000000000000000001n]] as const) {
    expect([parseAmount(` ${text} `, decimals), formatAmount(amount, decimals)]).toEqual([amount, text])
  }
  for (const bad of ['', '0', '0.00', '-1', '1.', '.5', '1e3', '1,5', '1.005', '١', 'NaN']) expect(parseAmount(bad, 2), bad).toBeNull()
  expect([formatAmount(100n, 2), formatAmount(0n, 2), formatAmount(-150n, 2)]).toEqual(['1', '0', '-1.5'])
})
