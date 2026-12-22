import { describe, expect, it } from 'vitest'
import type { ResourceEntry, VersionedObject } from '@chronolog-ledger/core'
import {
  accountOf, allow, approve, asPerson, asset, asTreasury, buildIntent, changePerson, credit, defineAsset, empower, escrow, finishRecovery, pay, payAll, person, personOf, readPerson,
  reviewIntent, revoke, signEscrowAgreement, lockEscrow, settleEscrow, startRecovery, treasury, treasuryOf, type IntentPlan, type NewOutput, type Recovery,
} from './index.js'
import { owned, TEST_LEDGER, TestLedger, testSigner } from './testing.js'

const [phone, laptop, tablet, bob, carol, dave] = ['phone', 'laptop', 'tablet', 'bob', 'carol', 'dave'].map(testSigner) as [Signer, Signer, Signer, Signer, Signer, Signer]
type Signer = ReturnType<typeof testSigner>
const [p, l, t, b, c, d] = [phone, laptop, tablet, bob, carol, dave].map(s => s.principalId) as [Uint8Array, Uint8Array, Uint8Array, Uint8Array, Uint8Array, Uint8Array]
const notDevice = 'predicate:rejected(1332)', wrongAction = 'predicate:rejected(1331)', disagreed = 'predicate:rejected(1333)', soon = 'predicate:rejected(1334)', wrongNext = 'predicate:rejected(1335)'
const friends: Recovery = { threshold: 2n, members: [b, c, d].map(who => ({ who, weight: 1n })), waitMs: 1000n }

/** Alice, by her phone and laptop, has 100 usd in the account of her person; Dave issues usd. */
function world(recovery: Recovery | null = friends) {
  const ledger = new TestLedger([phone, laptop, tablet, bob, carol, dave], { programs: [person, treasury, escrow] }), usd = asset(TEST_LEDGER, d, { name: 'usd' })
  const $ = (amount: bigint): ResourceEntry => ({ resourceId: usd.resourceId, amount })
  const [alice] = ledger.apply({ signers: [p], outputs: [personOf({ devices: [p, l], recovery })] }) as [VersionedObject]
  ledger.apply(defineAsset(usd, [{ to: accountOf(alice), entry: $(100n), toAccount: true }]))
  const send = (from: Parameters<typeof pay>[0]['from'], amount: bigint, to = b) => pay({ from, to, resourceId: usd.resourceId, amount })
  const held = () => ledger.balance({ ...phone, principalId: accountOf(alice) }, usd)
  return { ledger, usd, $, alice, send, held }
}

describe('a person with several devices', () => {
  it('pays from any device, out of one account that only devices draw on', () => {
    const { ledger, usd, alice, send, held } = world()
    ledger.apply(send(asPerson(alice, p), 10n))
    ledger.apply(send(asPerson(alice, l), 20n))
    ledger.apply(payAll(asPerson(alice, l), [{ to: b, resourceId: usd.resourceId, amount: 3n }, { to: c, resourceId: usd.resourceId, amount: 2n }]))
    expect([held(), ledger.balance(bob, usd), ledger.balance(carol, usd)]).toEqual([65n, 33n, 2n])
    expect(ledger.outcome(send(asPerson(alice, t), 1n))).toBe(notDevice)
    expect(ledger.outcome({ ...send(asPerson(alice, p), 1n), refs: [] })).toBe('auth:missing_owner_signature')
    // A plan one device approved can be carried out by anyone
    const plan = send(asPerson(alice, d), 5n)
    expect(ledger.outcome(plan)).toBe(notDevice)
    expect(ledger.outcome({ ...plan, statements: [approve(buildIntent(TEST_LEDGER, plan), laptop)] })).toBe('accepted')
  })
  it('adds and removes devices, and stays the account it was', () => {
    const { ledger, alice, send, held } = world()
    expect(ledger.outcome(changePerson(alice, { devices: [t] }, t))).toBe(notDevice)
    const [three] = ledger.apply(changePerson(alice, { devices: [p, l, t] }, p)) as [VersionedObject]
    expect(accountOf(three)).toEqual(accountOf(alice))
    // The phone is stolen, and the tablet removes it
    const [safe] = ledger.apply(changePerson(three, { devices: [l, t] }, t)) as [VersionedObject]
    expect(ledger.outcome(send(asPerson(safe, p), 1n))).toBe(notDevice)
    expect(ledger.outcome(send(asPerson(alice, p), 1n))).toBe('object:not_found')
    ledger.apply(send(asPerson(safe, t), 1n))
    expect(held()).toBe(99n)
    expect(readPerson(safe)).toEqual({ devices: [l, t].sort((x, y) => Buffer.compare(x, y)), recovery: readPerson(alice)!.recovery, pending: null })
  })
  it('gives an allowance from any device, and takes it back from any other', () => {
    const { ledger, usd, alice, held } = world(), terms = { to: d, resourceIds: [usd.resourceId], limits: { period: { amount: 10n, lengthMs: 100n } } }
    expect(ledger.outcome(allow({ ...terms, from: asPerson(alice, d) }))).toBe(notDevice)
    expect(ledger.outcome({ ...allow({ ...terms, from: asPerson(alice, d) }), refs: [] })).toBe('capability:grantor_unsigned')
    const [cap] = ledger.apply(allow({ ...terms, from: asPerson(alice, p) })) as [VersionedObject]
    const collect = (amount: bigint) => pay({ from: accountOf(alice), to: d, resourceId: usd.resourceId, amount, allowance: { capability: cap, by: d } })
    ledger.apply(collect(10n))
    expect([held(), ledger.outcome(collect(1n))]).toEqual([90n, 'capability:quantitative_exceeded'])
    ledger.now += 100n
    expect(ledger.outcome(collect(10n))).toBe('accepted')
    expect([ledger.outcome(revoke(d, cap)), ledger.outcome(revoke(asPerson(alice, d), cap))]).toEqual(['capability:revoker_unsigned', notDevice])
    // It outlives the device that gave it, and the devices there are now decide about it
    const [now] = ledger.apply(changePerson(alice, { devices: [l] }, l)) as [VersionedObject]
    expect(ledger.outcome(collect(10n))).toBe('accepted')
    expect(ledger.outcome(revoke(asPerson(now, p), cap))).toBe(notDevice)
    ledger.apply(revoke(asPerson(now, l), cap))
    expect(ledger.outcome(collect(1n))).toBe('capability:revoked')
  })
  it('acts in contracts that take a power to act', () => {
    const { ledger, $, alice, usd } = world(), agreement = { buyer: b, seller: c, arbiter: accountOf(alice), asset: $(20n), deadlineMs: 9000n, documentDigest: new Uint8Array(32) }
    ledger.apply(pay({ from: asPerson(alice, p), to: b, resourceId: usd.resourceId, amount: 20n }))
    const agreed = signEscrowAgreement(TEST_LEDGER, agreement, bob, carol)
    const [box] = ledger.apply({ signers: [b], withdrawals: [{ principalId: b, resourceId: usd.resourceId, amount: 20n }], outputs: [lockEscrow(TEST_LEDGER, agreement, agreed)], statements: [agreed] }) as [VersionedObject]
    const { input, output } = settleEscrow(box, agreement, 'Release'), release: IntentPlan = { signers: [l], inputs: [input], outputs: [output] }
    expect(ledger.outcome(release)).toBe('predicate:rejected(1006)')
    const [power] = ledger.apply(empower({ from: asPerson(alice, p), to: l, scope: 'escrow.release', target: box.objectId })) as [VersionedObject]
    expect(ledger.outcome({ ...release, refs: [power], uses: [{ capability: power, act: box, amount: 20n }] })).toBe('accepted')
  })
})

describe('a person who lost every device', () => {
  it('gets back in after the wait, by those they chose', () => {
    const { ledger, alice, send, held } = world(), begin = (...by: Uint8Array[]) => startRecovery(alice, [t], ledger.now + 1000n, by)
    expect([ledger.outcome(begin(b)), ledger.outcome(begin(p, l)), ledger.outcome(startRecovery(alice, [t], ledger.now + 999n, [b, c]))]).toEqual([disagreed, disagreed, soon])
    const plan = begin(b)
    expect(ledger.outcome({ ...plan, statements: [approve(buildIntent(TEST_LEDGER, plan), carol)] })).toBe('accepted')
    const [waiting] = ledger.apply(begin(c, d)) as [VersionedObject]
    // Nothing changes hands meanwhile: the devices still decide
    expect([ledger.outcome(send(asPerson(waiting, t), 1n)), ledger.outcome(send(asPerson(waiting, p), 1n)), ledger.outcome(finishRecovery(waiting, t))]).toEqual([notDevice, 'accepted', soon])
    ledger.now += 1000n
    const [back] = ledger.apply(finishRecovery(waiting, t)) as [VersionedObject]
    expect(readPerson(back)).toEqual({ devices: [t], recovery: readPerson(alice)!.recovery, pending: null })
    ledger.apply(send(asPerson(back, t), 1n))
    expect([held(), ledger.outcome(send(asPerson(back, p), 1n))]).toEqual([99n, notDevice])
  })
  it('stops one nobody asked for', () => {
    const { ledger, alice } = world(), [waiting] = ledger.apply(startRecovery(alice, [t], ledger.now + 1000n, [b, c])) as [VersionedObject]
    expect(ledger.outcome(changePerson(waiting, {}, b))).toBe(notDevice)
    const [kept] = ledger.apply(changePerson(waiting, {}, l)) as [VersionedObject]
    ledger.now += 5000n
    expect(readPerson(kept)).toEqual(readPerson(alice))
    expect(() => finishRecovery(kept, t)).toThrow('no recovery')
    expect(ledger.outcome({ ...finishRecovery(waiting, t), inputs: [{ ...finishRecovery(waiting, t).inputs![0]!, object: kept }], outputs: [{ ...finishRecovery(waiting, t).outputs![0]!, successorOf: kept }] })).toBe(soon)
    const [alone] = ledger.apply(changePerson(kept, { recovery: null }, p)) as [VersionedObject]
    expect(ledger.outcome(startRecovery(alone, [t], ledger.now + 1000n, [b, c, d]))).toBe(disagreed)
  })
  it('lets those who recover do nothing else', () => {
    const { ledger, $, usd, alice, send } = world(), good = startRecovery(alice, [t], ledger.now + 1000n, [b, c]), [next] = good.outputs as [NewOutput]
    const recovering = good.inputs![0]!.redeemer!, outcome = (o: Partial<NewOutput> | null, more: Partial<IntentPlan> = {}) => ledger.outcome({ ...good, outputs: o ? [{ ...next, ...o }] : [], ...more })
    expect(outcome({})).toBe('accepted')
    // Other devices at once, other friends, another guard, a new object instead of this one, or none
    const other = { devices: [t], recovery: friends }
    expect(outcome({ datum: personOf(other).datum! })).toBe(wrongNext)
    expect(outcome({ datum: startRecovery({ ...alice, datum: personOf({ devices: [p, l] }).datum! }, [t], ledger.now + 1000n, []).outputs![0]!.datum! })).toBe(wrongNext)
    expect(outcome({ ownership: owned(bob) })).toBe(wrongNext)
    expect(ledger.outcome({ ...good, outputs: [{ ownership: next.ownership, datum: next.datum! }] })).toBe(wrongNext)
    expect(outcome(null)).toBe(wrongNext)
    // Money of the account, or an allowance over it, in the same transition
    const taking: IntentPlan = { ...good, withdrawals: [{ principalId: accountOf(alice), resourceId: usd.resourceId, amount: 5n, redeemer: recovering }], outputs: [next, credit(b, $(5n))] }
    expect(ledger.outcome(taking)).toBe(wrongAction)
    expect(ledger.outcome({ ...taking, withdrawals: [{ ...taking.withdrawals![0]!, redeemer: asPerson(alice, b).redeemer }] })).toBe(notDevice)
    const [grant] = allow({ from: asPerson(alice, b), to: b, resourceIds: [usd.resourceId] }).outputs as [NewOutput]
    expect(ledger.outcome({ ...good, outputs: [next, { ...grant, grant: { redeemer: recovering } }] })).toBe(wrongAction)
    expect(ledger.outcome({ ...good, outputs: [next, grant] })).toBe(notDevice)
    expect(ledger.outcome({ ...good, outputs: [next, { ...grant, grant: {} }] })).toBe('predicate:missing_redeemer')
    expect(ledger.outcome(send(asPerson(alice, b), 1n))).toBe(notDevice)
  })
  it('keeps what the account object itself holds', () => {
    const { ledger, $, usd, alice } = world()
    ledger.apply(pay({ from: asPerson(alice, p), to: b, resourceId: usd.resourceId, amount: 30n }))
    const [rich] = ledger.apply({ signers: [b], withdrawals: [{ principalId: b, resourceId: usd.resourceId, amount: 30n }], outputs: [personOf({ devices: [p], recovery: friends }, { resources: [$(30n)] })] }) as [VersionedObject]
    const good = startRecovery(rich, [t], ledger.now + 1000n, [b, c]), [next] = good.outputs as [NewOutput]
    expect(ledger.outcome(good)).toBe('accepted')
    expect(ledger.outcome({ ...good, outputs: [{ ...next, resources: [$(20n)] }, credit(b, $(10n))] })).toBe(wrongNext)
  })
  it('refuses terms that make no sense', () => {
    for (const bad of [{ devices: [] }, { devices: [p, p] }, { devices: Array.from({ length: 17 }, (_, i) => new Uint8Array(32).fill(i)) }, { devices: [p], recovery: { ...friends, waitMs: 0n } },
      { devices: [p], recovery: { ...friends, threshold: 4n } }]) expect(() => personOf(bad)).toThrow(TypeError)
    const { alice } = world()
    expect(readPerson({ ...alice, datum: treasuryOf({ threshold: 1n, members: [{ who: p, weight: 1n }] }, {}).datum! })).toBeNull()
  })
})

describe('shared money that gives allowances', () => {
  it('needs as many members as a payment does', () => {
    const { ledger, usd, $ } = world(), [fund] = ledger.apply({ signers: [b], outputs: [treasuryOf({ threshold: 2n, members: [b, c, d].map(who => ({ who, weight: 1n })) }, {})] }) as [VersionedObject]
    ledger.apply({ signers: [d], definitions: [asset(TEST_LEDGER, d, { name: 'eur' })], deltas: [{ entry: { ...$(9n), resourceId: asset(TEST_LEDGER, d, { name: 'eur' }).resourceId }, direction: 'mint', capability: null }],
      outputs: [credit(accountOf(fund), { ...$(9n), resourceId: asset(TEST_LEDGER, d, { name: 'eur' }).resourceId })] })
    const eur = asset(TEST_LEDGER, d, { name: 'eur' }).resourceId, terms = (...signers: Uint8Array[]) => allow({ from: asTreasury(fund, signers), to: l, resourceIds: [eur, usd.resourceId], limits: { total: 5n } })
    expect(ledger.outcome(terms(b))).toBe('predicate:rejected(1302)')
    const [cap] = ledger.apply(terms(b, c)) as [VersionedObject]
    ledger.apply(pay({ from: accountOf(fund), to: l, resourceId: eur, amount: 5n, allowance: { capability: cap, by: l } }))
    expect(ledger.outcome(revoke(asTreasury(fund, [c]), cap))).toBe('predicate:rejected(1302)')
    expect(ledger.outcome(revoke(asTreasury(fund, [c, d]), cap))).toBe('accepted')
  })
})

describe('the review of what a device signs', () => {
  it('counts the account as the person\'s own, and warns of a power without a limit over it', () => {
    const { alice, usd, $, send } = world(), look = (plan: IntentPlan, who: Uint8Array | readonly Uint8Array[]) => reviewIntent(buildIntent(TEST_LEDGER, plan), who, () => alice)
    const paying = send(asPerson(alice, p), 7n), granting = allow({ from: asPerson(alice, p), to: b, resourceIds: [usd.resourceId] })
    expect(look(paying, [p, accountOf(alice)])).toMatchObject({ gives: [$(7n)], pays: [{ to: b, resources: [$(7n)] }], settles: [{ rules: { module: 'person' }, draws: [$(7n)] }], concerns: [] })
    expect(look(paying, p)).toMatchObject({ gives: [], settles: [{ draws: [$(7n)] }] })
    // Whoever's account it is, their signature may be what grants it
    for (const who of [p, [p, accountOf(alice)]]) expect(look(granting, who)).toMatchObject({ settles: [{ rules: { module: 'person' } }], powers: [{ holder: { principalId: b } }], concerns: [{ kind: 'unlimited-power', output: 0 }] })
    expect(look(allow({ from: asPerson(alice, p), to: b, resourceIds: [usd.resourceId], limits: { total: 5n } }), p).concerns).toEqual([])
  })
})
