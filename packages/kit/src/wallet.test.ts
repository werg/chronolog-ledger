import { describe, expect, it } from 'vitest'
import { encodeLedgerCbor, encodeTransitionIntent, toHex, type IntentBody, type VersionedObject } from '@chronolog-ledger/core'
import { asset, buildIntent, defineAsset, formatAmount, offer, parseAmount, transfer, Wallet, withCommandId, type Approve, type IntentReview } from './index.js'
import { owned, TEST_LEDGER, TestLedger, testSigner } from './testing.js'
import { executeTransition } from '@chronolog-ledger/ledger-program'

const alice = testSigner('alice'), bob = testSigner('bob'), mallory = testSigner('mallory'), a = alice.principalId, b = bob.principalId
function world() {
  const l = new TestLedger([alice, bob, mallory], { programs: [offer] }), usd = asset(TEST_LEDGER, a, { name: 'usd' }), $ = (amount: bigint) => ({ resourceId: usd.resourceId, amount })
  const [mine] = l.apply(defineAsset(usd, [{ to: a, entry: $(100n) }])) as [VersionedObject]
  const submitted: string[] = []
  const ledger = { ref: l.ref, object: async (id: string) => l.state.objects.get(id) ?? null,
    submit: async (t: Parameters<Wallet<string>['ledger']['submit']>[0], { commandId }: { commandId: string }) => {
      submitted.push(commandId)
      const result = executeTransition(l.state, t.intent, l.context(t.intent, t))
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
    expect(await wallet(alice).send(transfer([mine], a, b, $(30n)), { commandId: 'rent' })).toBe('accepted')
    expect(submitted).toEqual(['rent'])
  })
  it('gives every request an id nobody can guess, and the same request the same one', async () => {
    const { mine, $ } = world(), ids: string[] = [], plan = transfer([mine], a, b, $(30n))
    const watched = (): Approve => (_, body) => { ids.push(toHex(body.commandId!)); return false }, { wallet } = world()
    for (const options of [{}, {}, { commandId: 'one' }, { commandId: 'one' }, { commandId: 'two' }]) await wallet(alice, watched()).send(plan, options)
    expect(new Set(ids).size).toBe(4)
    expect(ids[2]).toBe(ids[3])
    await wallet(alice, watched()).send({ ...plan, commandId: new Uint8Array(32).fill(7) }, { commandId: 'one' })
    expect(ids[5]).toBe('07'.repeat(32))
  })
  it('reviews what this device holds, not what it was told, and signs what it reviewed', async () => {
    const { l, $, mine, wallet } = world()
    // The caller claims the object holds less than it does
    const plan = transfer([{ ...mine, resources: [$(30n)] }], a, b, $(30n)), told: IntentReview[] = []
    expect(await wallet(alice, r => { told.push(r); return true }).send(plan)).toBe('conservation:mismatch')
    expect(told[0]!.gives).toEqual([$(100n)])
    // An app that changes the intent while the person is reading it gets a signature on what was shown
    const body = buildIntent(l.ref, transfer([mine], a, b, $(1n))) as IntentBody & { proposedOutputs: { ownership: unknown }[] }
    const signature = await wallet(alice, () => { body.proposedOutputs[0]!.ownership = owned(mallory); return true }).sign(body)
    expect(signature).not.toBeNull()
    expect(executeTransition(l.state, { body, signatures: [signature!] }, l.context({ body, signatures: [signature!] }))).toMatchObject({ ok: false, code: 'auth:invalid_signature' })
  })
  it('asks nobody to sign what counts more than the ledger allows', async () => {
    const { l, $, mine, submitted } = world(), plan = withCommandId(transfer([mine], a, b, $(30n))), asked: IntentReview[] = []
    // 2,000, three objects and two entries, and a byte each: the intent with its signature, and the key
    const work = 34_000n + BigInt(encodeLedgerCbor(encodeTransitionIntent(l.sign(plan))).length + alice.publicKey.length)
    const wallet = (maxFuel: bigint) => new Wallet({ ref: { ...l.ref, maxFuel }, object: async (id: string) => l.state.objects.get(id) ?? null, submit: async () => { submitted.push('sent'); return 'sent' } }, alice, r => { asked.push(r); return true })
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
