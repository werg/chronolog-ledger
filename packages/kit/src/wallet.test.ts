import { describe, expect, it } from 'vitest'
import { encodePayload, encodeTransaction, onceId, onceUntil, toHex, type IntentBody, type VersionedObject } from '@chronolog-ledger/core'
import { asset, buildIntent, defineAsset, formatAmount, offer, parseAmount, transfer, unsignedPayload, Wallet, type Approve, type IntentReview } from './index.js'
import { owned, TEST_LEDGER, TestLedger, testSigner } from './testing.js'

const alice = testSigner('alice'), bob = testSigner('bob'), mallory = testSigner('mallory'), a = alice.principalId, b = bob.principalId
function world() {
  const l = new TestLedger([alice, bob, mallory], { programs: [offer] }), usd = asset(TEST_LEDGER, a, { name: 'usd' }), $ = (amount: bigint) => ({ resourceId: usd.resourceId, amount })
  const [mine] = l.apply(defineAsset(usd, [{ to: a, entry: $(100n) }])) as [VersionedObject]
  l.now = BigInt(Date.now())
  const submitted: string[] = []
  const ledger = { ref: l.ref, object: async (id: string) => l.state.objects.get(id) ?? null, bound: async (payload: Uint8Array) => l.bound(payload),
    submit: async ({ evidence, ...transaction }: Parameters<Wallet<string>['ledger']['submit']>[0], { commandId }: { commandId: string }) => {
      submitted.push(commandId)
      const result = l.run(transaction, evidence)
      if (!result.ok) return result.code
      l.state = result.state
      return 'accepted'
    } }
  const wallet = (who: typeof alice, approve: Approve = () => true) => new Wallet(ledger, who, approve)
  return { l, $, mine, submitted, wallet }
}

describe('a wallet', () => {
  it('shows what an intent does before the key signs it, and sends nothing when its person declines', async () => {
    const { $, mine, submitted, wallet } = world(), seen: IntentReview[] = []
    const shy = wallet(alice, review => { seen.push(review); return false })
    expect(await shy.send(transfer([mine], a, b, $(30n)))).toBeNull()
    expect([seen[0]!.gives, submitted]).toEqual([[$(30n)], []])
    const rent = onceId(Math.floor(Date.now() / 60_000) + 20, new Uint8Array(28))
    expect(await wallet(alice).send({ ...transfer([mine], a, b, $(30n)), once: { id: rent } })).toBe('accepted')
    expect(submitted).toEqual([toHex(rent)])
  })
  it('gives every plan an id nobody can guess and that ends, and leaves one that has its own', async () => {
    const { mine, $, wallet } = world(), ids: Uint8Array[] = [], plan = transfer([mine], a, b, $(30n)), watched: Approve = (_, body) => { ids.push(body.once.id); return false }
    const own = onceId(7, new Uint8Array(28).fill(7)), began = Math.floor(Date.now() / 60_000)
    for (const p of [plan, plan, { ...plan, once: { id: own } }, { ...plan, once: { id: own } }]) await wallet(alice, watched).send(p)
    expect(new Set(ids.map(toHex)).size).toBe(3)
    expect(ids.slice(2)).toEqual([own, own])
    for (const id of ids.slice(0, 2)) expect(Math.abs(onceUntil(id)! - began - 7 * 24 * 60)).toBeLessThan(2)
  })
  it('reviews what this device holds, not what it was told, and signs what it reviewed', async () => {
    const { l, $, mine, wallet } = world()
    // The caller claims the object holds less than it does
    const plan = transfer([{ ...mine, resources: [$(30n)] }], a, b, $(30n)), told: IntentReview[] = []
    expect(await wallet(alice, r => { told.push(r); return true }).send(plan)).toBe('conservation:mismatch')
    expect(told[0]!.gives).toEqual([$(100n)])
    // An app that changes the intent while the person is reading it gets a signature on what was shown
    const body = buildIntent(l.ref, { ...transfer([mine], a, b, $(1n)), once: { id: onceId(null, new Uint8Array(28)) } }) as IntentBody & { proposedOutputs: { ownership: unknown }[] }
    const signature = await wallet(alice, () => { body.proposedOutputs[0]!.ownership = owned(mallory); return true }).sign(body)
    expect(signature).not.toBeNull()
    expect(l.run({ intent: { body, signatures: [signature!] }, keys: [alice.publicKey], statements: [], imports: [] })).toMatchObject({ ok: false, code: 'auth:invalid_signature' })
  })
  it('asks nobody to sign what counts more than the ledger allows', async () => {
    const { l, $, mine, submitted } = world(), plan = { ...transfer([mine], a, b, $(30n)), once: { id: onceId(Math.floor(Date.now() / 60_000) + 9, new Uint8Array(28)) } }, asked: IntentReview[] = []
    const work = l.bound(unsignedPayload(l.ref, plan, buildIntent(l.ref, plan)))
    // Signatures count by their size, which is known before
    expect(l.bound(encodePayload(encodeTransaction(l.transaction(plan)), []))).toBe(work)
    const wallet = (maxFuel: bigint) => new Wallet({ ref: { ...l.ref, maxFuel }, object: async (id: string) => l.state.objects.get(id) ?? null, bound: async p => l.bound(p), submit: async () => { submitted.push('sent'); return 'sent' } }, alice, r => { asked.push(r); return true })
    await expect(wallet(work - 1n).send(plan)).rejects.toThrow(`LEDGER_WORK_TOO_LARGE:${work}>${work - 1n}`)
    expect([asked, submitted]).toEqual([[], []])
    expect(await wallet(work).send(plan)).toBe('sent')
  })
  it('collects the signatures of others, each on their own review', async () => {
    const { l, $, mine, wallet } = world(), eur = asset(TEST_LEDGER, b, { name: 'eur' })
    const [theirs] = l.apply(defineAsset(eur, [{ to: b, entry: { resourceId: eur.resourceId, amount: 5n } }])) as [VersionedObject]
    const swap = { signers: [a, b], inputs: [{ object: mine }, { object: theirs }],
      outputs: [{ ownership: owned(bob), resources: [$(100n)] }, { ownership: owned(alice), resources: theirs.resources }] }
    const views: IntentReview[] = [], bobs = wallet(bob, r => { views.push(r); return views.length > 1 })
    const cosigner = { principalId: b, publicKey: bob.publicKey, sign: (body: IntentBody) => bobs.sign(body) }
    expect(await wallet(alice).send(swap, { cosigners: [cosigner] })).toBeNull()
    expect(await wallet(alice).send(swap, { cosigners: [cosigner] })).toBe('accepted')
    expect([views[0]!.gives, views[0]!.receives]).toEqual([theirs.resources, [$(100n)]])
  })
})

it('reads and writes amounts as people do, exactly', () => {
  for (const [text, decimals, amount] of [['12.5', 2, 1250n], ['0.01', 2, 1n], ['7', 0, 7n], ['12345678901234567890.000000000000000001', 18, 12345678901234567890000000000000000001n]] as const) {
    expect([parseAmount(` ${text} `, decimals), formatAmount(amount, decimals)]).toEqual([amount, text])
  }
  for (const bad of ['', '0', '0.00', '-1', '1.', '.5', '1e3', '1,5', '1.005', '١', 'NaN']) expect(parseAmount(bad, 2), bad).toBeNull()
  expect([formatAmount(100n, 2), formatAmount(0n, 2), formatAmount(-150n, 2)]).toEqual(['1', '0', '-1.5'])
})
