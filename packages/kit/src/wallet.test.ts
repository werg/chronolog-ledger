import { describe, expect, it } from 'vitest'
import { feePayload, onceId, Payload, onceUntil, toHex, fromHex, Transaction, txId, type Cost, type IntentBody, type SignedFee } from '@chronolog-ledger/core'
import { verifies } from '@chronolog-ledger/ledger-program/world'
import { asset, buildIntent, defineAsset, drawUp, formatAmount, parseAmount, pay, swap, unsignedPayload, Wallet, type Approve, type IntentPlan, type IntentReview } from './index.js'
import { TEST_LEDGER, TestLedger, testSigner } from './testing.js'

const alice = testSigner('alice'), bob = testSigner('bob'), mallory = testSigner('mallory'), a = alice.principalId, b = bob.principalId
function world() {
  const l = new TestLedger([alice, bob, mallory]), usd = asset(TEST_LEDGER, a, { name: 'usd' }), $ = (amount: bigint) => ({ resourceId: usd.resourceId, amount })
  l.apply(defineAsset(usd, a, [{ to: a, amount: 100n }]))
  l.now = BigInt(Date.now())
  const submitted: string[] = []
  const reads = { accountProgram: null, cost: async (): Promise<Cost | null> => null, row: async (id: string) => l.state.lying(fromHex(id)) }, ledger = { terms: async () => l.ref, ...reads, bound: async (payload: Uint8Array) => l.bound(payload),
    submit: async ({ evidence, ...transaction }: Parameters<Wallet<string>['ledger']['submit']>[0], { commandId }: { commandId: string }) => {
      submitted.push(commandId)
      const result = l.run(transaction, evidence)
      if (!result.ok) return result.code
      l.state = result.state
      return 'accepted'
    } }
  const wallet = (who: typeof alice, approve: Approve = () => true) => new Wallet(ledger, who, approve)
  return { l, $, reads, submitted, wallet, send: (n: bigint) => pay({ from: a, to: b, ...$(n) }) }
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
    const { wallet, send } = world(), ids: Uint8Array[] = [], plan = send(30n), watched: Approve = (_, body) => { ids.push(body.once.id); return false }
    const own = onceId(7, new Uint8Array(28).fill(7)), began = Math.floor(Date.now() / 60_000)
    for (const p of [plan, plan, { ...plan, once: { id: own } }, { ...plan, once: { id: own } }]) await wallet(alice, watched).send(p)
    expect(new Set(ids.map(toHex)).size).toBe(3)
    expect(ids.slice(2)).toEqual([own, own])
    for (const id of ids.slice(0, 2)) expect(Math.abs(onceUntil(id)! - began - 7 * 24 * 60)).toBeLessThan(2)
  })
  it('reviews what this device holds, and signs what it reviewed', async () => {
    const { l, $, wallet, send } = world(), told: IntentReview[] = [], id = new Uint8Array(32).fill(9)
    // A row this device has never seen says so to whoever is asked
    await wallet(alice, r => { told.push(r); return false }).send({ takes: [{ from: { rowId: id, resourceId: $(1n).resourceId }, by: a, amount: 1n, to: a }] })
    expect(told[0]!.concerns).toEqual([{ kind: 'unknown-row', rowId: toHex(id) }])
    // An app that changes the intent while the person is reading it gets a signature on what was shown
    const body = buildIntent(l.ref, { ...send(1n), once: { id: onceId(null, new Uint8Array(28)) } }) as unknown as IntentBody & { takes: { to: unknown }[] }
    const signature = await wallet(alice, () => { Object.assign(body.takes[0]!, { to: { kind: 'one', principalId: mallory.principalId } }); return true }).sign(body)
    expect(signature).not.toBeNull()
    expect(l.run({ intent: { body, signatures: [signature!] }, statements: [] })).toMatchObject({ ok: false, code: 'auth:invalid_signature' })
  })
  it('puts no signature of its own into an entry that its person signs, and enters nothing but what was reviewed', async () => {
    const { l, $, submitted, wallet, send } = world()
    l.entering(alice)
    expect(l.transaction(send(1n))).toMatchObject({ intent: { signatures: [null] } })
    expect(await wallet(alice, () => false).send(send(30n))).toBeNull()
    expect(submitted).toEqual([])
    // Neither the app nor somebody who signs beside them can change it once it was shown
    const plan = pay({ from: a, to: b, ...$(30n) }) as unknown as IntentPlan & { takes: { to: unknown }[] }
    expect(await wallet(alice, () => { plan.takes[0]!.to = mallory.principalId; return true }).send(plan)).toBe('accepted')
    const both = { ...send(10n), signers: [b] }, sly = { principalId: b, publicKey: bob.publicKey, sign: async (body: IntentBody) => {
      const signature = await wallet(bob).sign(body)
      ;(body.takes[0] as unknown as { to: unknown }).to = { kind: 'one', principalId: mallory.principalId }
      return signature
    } }
    expect(await wallet(alice).send(both, { cosigners: [sly] })).toBe('accepted')
    expect([alice, bob, mallory].map(who => l.balance(who, $(0n)))).toEqual([60n, 40n, 0n])
  })
  it('asks nobody to sign what counts more than the ledger allows', async () => {
    const { l, reads, submitted, send } = world(), plan = { ...send(30n), once: { id: onceId(Math.floor(Date.now() / 60_000) + 9, new Uint8Array(28)) } }, asked: IntentReview[] = []
    const work = l.bound(unsignedPayload(l.ref, drawUp(l.ref, plan)))
    // Signatures count by their size, which is known before
    expect(l.bound(Payload.encode({ pays: null, transaction: Transaction.encode(l.transaction(plan)), evidence: [] }))).toBe(work)
    const wallet = (maxFuel: bigint) => new Wallet({ terms: async () => ({ ...l.ref, maxFuel }), ...reads, bound: async p => l.bound(p), submit: async () => { submitted.push('sent'); return 'sent' } }, alice, r => { asked.push(r); return true })
    await expect(wallet(work - 1n).send(plan)).rejects.toThrow(`LEDGER_WORK_TOO_LARGE:${work}>${work - 1n}`)
    expect([asked, submitted]).toEqual([[], []])
    expect(await wallet(work).send(plan)).toBe('sent')
  })
  it('says what it costs to enter it, and passes on that this was agreed to', async () => {
    const { l, reads, send } = world(), cost: Cost = { asset: new Uint8Array(32), most: 7n, by: a, number: null }, seen: unknown[] = []
    const wallet = new Wallet({ terms: async () => l.ref, ...reads, bound: async p => l.bound(p), cost: async () => cost, submit: async (_, { most }) => { seen.push(most); return 'sent' } }, alice, (_, __, c) => { seen.push(c); return true })
    expect(await wallet.send(send(30n))).toBe('sent')
    // Whoever only signs it pays nothing
    await wallet.sign(drawUp(l.ref, { ...send(30n), once: { id: onceId(null, new Uint8Array(28)) } }).body)
    expect(seen).toEqual([cost, 7n, null])
  })
  it('signs that this person pays, where another key enters it', async () => {
    const { l, reads, send } = world(), cost: Cost = { asset: new Uint8Array(32), most: 7n, by: a, number: 3n }, sent: { most: bigint; fee: SignedFee | null }[] = []
    let body: IntentBody | null = null
    const to = (agrees: boolean) => new Wallet({ terms: async () => ({ ...l.ref, author: b }), ...reads, bound: async p => l.bound(p), cost: async (_, payer) => { expect(payer).toEqual(a); return cost }, submit: async (t, o) => { body = t.intent.body; sent.push(o); return 'sent' } }, alice, () => agrees)
    expect(await to(false).send(send(30n))).toBeNull()
    expect(sent).toEqual([])
    expect(await to(true).send(send(30n))).toBe('sent')
    const { by, most, number, signature } = sent[0]!.fee!
    expect([by, most, number, sent[0]!.most]).toEqual([a, 7n, 3n, 7n])
    expect(verifies(a, feePayload(l.ref.logId, l.ref.domainId, txId(body!), 7n, 3n), signature)).toBe(true)
  })
  it('collects the signatures of others, each on their own review', async () => {
    const { l, $, wallet } = world(), eur = asset(TEST_LEDGER, b, { name: 'eur' }), theirs = { resourceId: eur.resourceId, amount: 5n }
    l.apply(defineAsset(eur, b, [{ to: b, amount: 5n }]))
    const plan = swap({ who: a, gives: [$(100n)] }, { who: b, gives: [theirs] })
    const views: IntentReview[] = [], bobs = wallet(bob, r => { views.push(r); return views.length > 1 })
    const cosigner = { principalId: b, publicKey: bob.publicKey, sign: (body: IntentBody) => bobs.sign(body) }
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
