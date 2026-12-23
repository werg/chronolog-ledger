import { describe, expect, it } from 'vitest'
import { onceId, rowId, txId, type VersionedObject } from '@chronolog-ledger/core'
import {
  accountOf, allow, approve, asPerson, addDevices, asset, asTreasury, buildIntent, changeNow, defineAsset, empower, escrow, finishChange, pay, payAll, person, personOf, proposeChange, readPerson, stopChange, takeFrom, setAside, forDays, usePerson,
  reviewIntent, revoke, rootCapability, signEscrowAgreement, lockEscrow, settleEscrow, treasury, treasuryOf, type IntentPlan, type NewOutput, type Group, type PersonRules,
} from './index.js'
import { wire } from './codec.js'
import { draft, owned, TEST_LEDGER, TestLedger, testSigner } from './testing.js'

const [phone, laptop, tablet, bob, carol, dave] = ['phone', 'laptop', 'tablet', 'bob', 'carol', 'dave'].map(testSigner) as [Signer, Signer, Signer, Signer, Signer, Signer]
type Signer = ReturnType<typeof testSigner>
const [p, l, t, b, c, d] = [phone, laptop, tablet, bob, carol, dave].map(s => s.principalId) as [Uint8Array, Uint8Array, Uint8Array, Uint8Array, Uint8Array, Uint8Array]
const notDevice = 'predicate:rejected(1332)', wrongAction = 'predicate:rejected(1331)', disagreed = 'predicate:rejected(1333)', soon = 'predicate:rejected(1334)', wrongNext = 'predicate:rejected(1335)'
const friends: Group = { threshold: 2n, members: [b, c, d].map(who => ({ who, weight: 1n })) }, waitMs = 1000n
const sorted = (...ids: Uint8Array[]) => ids.sort((x, y) => Buffer.compare(x, y))

/** Alice, by her phone and laptop, has 100 usd in the account of her person; Dave issues usd. */
function world(recovery: Group | null = friends) {
  const ledger = new TestLedger([phone, laptop, tablet, bob, carol, dave], { programs: [person, treasury, escrow] }), usd = asset(TEST_LEDGER, d, { name: 'usd' })
  const $ = (amount: bigint) => ({ resourceId: usd.resourceId, amount })
  const [alice] = ledger.apply({ signers: [p], outputs: [personOf({ devices: [p, l], recovery, waitMs })] }) as [VersionedObject]
  ledger.apply(defineAsset(usd, [{ to: accountOf(alice), amount: 100n }]))
  const send = (from: Parameters<typeof pay>[0]['from'], amount: bigint, to = b) => pay({ from, to, resourceId: usd.resourceId, amount })
  const held = () => ledger.balance({ ...phone, principalId: accountOf(alice) }, usd)
  return { ledger, usd, $, alice, send, held }
}

describe('a person with several devices', () => {
  it('goes on with people for recovery in whatever order they were written', () => {
    const { ledger } = world(), down = { ...friends, members: [...friends.members].sort((x, y) => Buffer.compare(y.who, x.who)) }
    const rules = { devices: [p], members: down.members.map(m => ({ weight: m.weight, who: m.who })), threshold: down.threshold, waitMs }
    const [mine] = ledger.apply({ signers: [p], outputs: [{ ...personOf({ devices: [p], recovery: friends, waitMs }), datum: wire({ pending: null, rules }) }] }) as [VersionedObject]
    expect(readPerson(mine)!.recovery).toEqual(down)
    const [two] = ledger.apply(addDevices(mine, [t], p)) as [VersionedObject]
    expect(readPerson(two)).toMatchObject({ devices: sorted(p, t), recovery: down })
    expect(ledger.outcome(changeNow(two, { devices: [t] }, [t, b, c]))).toBe('accepted')
  })
  it('pays from any device, out of one account that only devices draw on', () => {
    const { ledger, usd, alice, send, held } = world()
    ledger.apply(send(asPerson(alice, p), 10n))
    ledger.apply(send(asPerson(alice, l), 20n))
    ledger.apply(payAll(asPerson(alice, l), [{ to: b, resourceId: usd.resourceId, amount: 3n }, { to: c, resourceId: usd.resourceId, amount: 2n }]))
    expect([held(), ledger.balance(bob, usd), ledger.balance(carol, usd)]).toEqual([65n, 33n, 2n])
    expect(ledger.outcome(send(asPerson(alice, t), 1n))).toBe(notDevice)
    expect(ledger.outcome({ ...send(asPerson(alice, p), 1n), refs: [] })).toBe('row:not_signed')
    // A plan one device approved can be carried out by anyone
    const sent = send(asPerson(alice, d), 5n), plan = { ...sent, once: { ...sent.once, id: onceId(null, new Uint8Array(28)) } }
    expect(ledger.outcome(plan)).toBe(notDevice)
    expect(ledger.outcome({ ...plan, statements: [approve(buildIntent(TEST_LEDGER, plan), laptop)] })).toBe('accepted')
  })
  it('adds a device at once, removes one after the wait, and stays the account it was', () => {
    const { ledger, alice, send, held } = world(), ready = () => ledger.now + waitMs
    expect(ledger.outcome(addDevices(alice, [t], t))).toBe(notDevice)
    const [three] = ledger.apply(addDevices(alice, [t], p)) as [VersionedObject]
    expect([accountOf(three), readPerson(three)!.devices]).toEqual([accountOf(alice), sorted(p, l, t)])
    // The phone is lost, and the tablet has it removed
    expect(ledger.outcome(proposeChange(three, { devices: [l, t] }, ready() - 1n, [t]))).toBe(soon)
    const [waiting] = ledger.apply(proposeChange(three, { devices: [l, t] }, ready(), [t])) as [VersionedObject]
    expect([ledger.outcome(send(asPerson(waiting, p), 1n)), ledger.outcome(finishChange(waiting, d))]).toEqual(['accepted', soon])
    ledger.now += waitMs
    const [safe] = ledger.apply(finishChange(waiting, d)) as [VersionedObject]
    expect(readPerson(safe)).toEqual({ devices: sorted(l, t), recovery: readPerson(alice)!.recovery, waitMs, pending: null })
    expect([ledger.outcome(send(asPerson(safe, p), 1n)), ledger.outcome(send(asPerson(alice, p), 1n))]).toEqual([notDevice, 'object:not_found'])
    ledger.apply(send(asPerson(safe, t), 1n))
    expect(held()).toBe(99n)
  })
  it('gives an allowance from any device, and takes it back from any other', () => {
    const { ledger, usd, alice, held } = world(), terms = { to: d, resourceId: usd.resourceId, limits: { period: { amount: 10n, lengthMs: 100n } } }
    expect(ledger.outcome(allow({ ...terms, from: asPerson(alice, d) }))).toBe(notDevice)
    expect(ledger.outcome({ ...allow({ ...terms, from: asPerson(alice, d) }), refs: [] })).toBe('capability:grantor_unsigned')
    const [cap] = ledger.apply(allow({ ...terms, from: asPerson(alice, p) })) as [VersionedObject]
    const collect = (amount: bigint, of = alice) => pay({ from: { ...asPerson(of, d), signers: [] }, to: d, resourceId: usd.resourceId, amount, allowance: { capability: cap, by: d } })
    ledger.apply(collect(10n))
    expect([held(), ledger.outcome(collect(1n))]).toEqual([90n, 'capability:quantitative_exceeded'])
    ledger.now += 100n
    expect(ledger.outcome(collect(10n))).toBe('accepted')
    expect([ledger.outcome(revoke(d, cap)), ledger.outcome(revoke(asPerson(alice, d), cap))]).toEqual(['capability:revoker_unsigned', notDevice])
    // It outlives the device that gave it, and the devices there are now decide about it
    const [now] = ledger.apply(changeNow(alice, { devices: [l] }, sorted(l, b, c))) as [VersionedObject]
    expect(ledger.outcome(collect(10n, now))).toBe('accepted')
    expect(ledger.outcome(revoke(asPerson(now, p), cap))).toBe(notDevice)
    ledger.apply(revoke(asPerson(now, l), cap))
    expect(ledger.outcome(collect(1n, now))).toBe('capability:revoked')
  })
  it('acts in contracts that take a power to act', () => {
    const { ledger, $, alice, usd } = world(), agreement = { buyer: b, seller: c, arbiter: accountOf(alice), asset: $(20n), deadlineMs: 9000n, documentDigest: new Uint8Array(32) }
    ledger.apply(pay({ from: asPerson(alice, p), to: b, resourceId: usd.resourceId, amount: 20n }))
    const agreed = signEscrowAgreement(TEST_LEDGER, agreement, bob, carol)
    const [box] = ledger.apply(lockEscrow(agreement, agreed)) as [VersionedObject], release = settleEscrow(box, agreement, 'Release', [l])
    expect(ledger.outcome(release)).toBe('predicate:rejected(1006)')
    const [power] = ledger.apply(empower({ from: asPerson(alice, p), to: l, scope: 'escrow.release', target: box.objectId })) as [VersionedObject]
    expect(ledger.outcome({ ...release, refs: [power], uses: [{ capability: power, act: { take: 0 }, amount: 20n }] })).toBe('accepted')
  })
  it('uses a right that the account object itself holds, and puts the object back', () => {
    const { ledger } = world(), eur = asset(TEST_LEDGER, d, { name: 'eur' }), right = rootCapability(d, { kind: 'MintCap', resourceIds: [eur.resourceId] })
    const [rich] = ledger.apply({ signers: [d], definitions: [eur], outputs: [personOf({ devices: [p], recovery: friends, waitMs }, { capability: right })] }) as [VersionedObject], { input, output } = usePerson(rich)
    const plan = (o: NewOutput, by = p): IntentPlan => ({ signers: [by], inputs: [input], outputs: [o], takes: [{ from: { supply: eur.resourceId }, amount: 10n, to: b, mint: rich }] })
    expect([plan(output), plan(output, b), plan({ ...output, datum: personOf({ devices: [b], waitMs }).datum! }), plan({ ownership: owned(phone), datum: output.datum!, capability: right, successorOf: rich }), { ...plan(output), outputs: [] }].map(x => ledger.outcome(x)))
      .toEqual(['accepted', notDevice, wrongNext, wrongNext, wrongNext])
    // Whoever only changes the rules leaves what it holds
    const next = proposeChange(rich, { devices: [t] }, ledger.now + waitMs, [b, c])
    expect([ledger.outcome(next), ledger.outcome({ ...next, outputs: [{ ...next.outputs![0]!, capability: null }] })]).toEqual(['accepted', wrongNext])
  })
  it('lets go what waits for their word, from any device', () => {
    const { ledger, $, usd, alice, send } = world()
    ledger.apply(send(asPerson(alice, p), 9n, c))
    const plan = setAside({ from: c, sum: $(9n), by: accountOf(alice), only: b, until: forDays(1), bound: true }), t = ledger.transaction(plan), rowIdOf = rowId(txId(t.intent.body), 0)
    ledger.submit(t)
    const row = { rowId: rowIdOf, row: ledger.state.lying(rowIdOf)! }
    expect(ledger.outcome(takeFrom(row, 9n, asPerson(alice, d), b))).toBe(notDevice)
    ledger.apply(takeFrom(row, 9n, asPerson(alice, l), b))
    expect(ledger.balance(bob, usd)).toBe(9n)
  })
})

describe('a person who lost every device', () => {
  it('gets back in after the wait, by those they chose', () => {
    const { ledger, alice, send, held } = world(), begin = (...by: Uint8Array[]) => proposeChange(alice, { devices: [t] }, ledger.now + waitMs, sorted(...by))
    expect([ledger.outcome(begin(b)), ledger.outcome(begin(t)), ledger.outcome(proposeChange(alice, { devices: [t] }, ledger.now + 999n, sorted(b, c)))]).toEqual([disagreed, disagreed, soon])
    const plan = { ...begin(b), once: { id: onceId(null, new Uint8Array(28)) } }
    expect(ledger.outcome({ ...plan, statements: [approve(buildIntent(TEST_LEDGER, plan), carol)] })).toBe('accepted')
    const [waiting] = ledger.apply(begin(c, d)) as [VersionedObject]
    // Nothing changes hands meanwhile: the devices still decide
    expect([ledger.outcome(send(asPerson(waiting, t), 1n)), ledger.outcome(send(asPerson(waiting, p), 1n)), ledger.outcome(finishChange(waiting, t))]).toEqual([notDevice, 'accepted', soon])
    ledger.now += waitMs
    const [back] = ledger.apply(finishChange(waiting, t)) as [VersionedObject]
    expect(readPerson(back)).toEqual({ devices: [t], recovery: readPerson(alice)!.recovery, waitMs, pending: null })
    ledger.apply(send(asPerson(back, t), 1n))
    expect([held(), ledger.outcome(send(asPerson(back, p), 1n))]).toEqual([99n, notDevice])
  })
  it('stops one nobody asked for', () => {
    const { ledger, alice } = world(), [waiting] = ledger.apply(proposeChange(alice, { devices: [t] }, ledger.now + waitMs, sorted(b, c))) as [VersionedObject]
    expect(ledger.outcome(stopChange(waiting, [b]))).toBe(disagreed)
    const [kept] = ledger.apply(stopChange(waiting, [l])) as [VersionedObject]
    ledger.now += 5000n
    expect(readPerson(kept)).toEqual(readPerson(alice))
    expect(() => finishChange(kept, t)).toThrow('no change')
    const late = finishChange(waiting, t)
    expect(ledger.outcome({ ...late, inputs: [{ ...late.inputs![0]!, object: kept }], outputs: [{ ...late.outputs![0]!, successorOf: kept }] })).toBe(soon)
  })
  it('lets those who recover do nothing else', () => {
    const { ledger, usd, alice, send } = world(), good = proposeChange(alice, { devices: [t] }, ledger.now + waitMs, sorted(b, c)), [next] = good.outputs as [NewOutput]
    const proposing = good.inputs![0]!.redeemer!, outcome = (o: Partial<NewOutput> | null) => ledger.outcome({ ...good, outputs: o ? [{ ...next, ...o }] : [] })
    expect(outcome({})).toBe('accepted')
    // Other rules at once, another guard, a new object instead of this one, or none
    expect(outcome({ datum: personOf({ devices: [t], recovery: friends, waitMs }).datum! })).toBe(wrongNext)
    expect(outcome({ datum: proposeChange({ ...alice, datum: personOf({ devices: [p, l], waitMs }).datum! }, { devices: [t] }, ledger.now + waitMs, []).outputs![0]!.datum! })).toBe(wrongNext)
    expect(ledger.outcome({ ...good, outputs: [{ ownership: owned(bob), datum: next.datum!, successorOf: alice }] })).toBe(wrongNext)
    const { successorOf: _, ...fresh } = next
    expect(ledger.outcome({ ...good, outputs: [fresh] })).toBe(wrongNext)
    expect(outcome(null)).toBe(wrongNext)
    // Money of the account, or an allowance over it, in the same transition
    const taking: IntentPlan = { ...good, takes: [{ from: { owner: accountOf(alice), resourceId: usd.resourceId }, amount: 5n, to: b, redeemer: proposing }] }
    expect(ledger.outcome(taking)).toBe(wrongAction)
    expect(ledger.outcome({ ...taking, takes: [{ ...taking.takes![0]!, redeemer: asPerson(alice, b).redeemer }] })).toBe(notDevice)
    const [grant] = allow({ from: asPerson(alice, b), to: b, resourceId: usd.resourceId }).outputs as [NewOutput]
    expect(ledger.outcome({ ...good, outputs: [next, { ...grant, grant: { redeemer: proposing } }] })).toBe(wrongAction)
    expect(ledger.outcome({ ...good, outputs: [next, grant] })).toBe(notDevice)
    expect(ledger.outcome({ ...good, outputs: [next, { ...grant, grant: {} }] })).toBe('predicate:missing_redeemer')
    expect(ledger.outcome(send(asPerson(alice, b), 1n))).toBe(notDevice)
    // Together with no device they change nothing at once
    expect(ledger.outcome(changeNow(alice, { devices: [t] }, sorted(b, c, d)))).toBe(notDevice)
  })
})

describe('a person one of whose devices was stolen', () => {
  it('is not shut out by it, nor by devices it adds', () => {
    const { ledger, alice } = world()
    const [added] = ledger.apply(addDevices(alice, [t], p)) as [VersionedObject], both = sorted(p, t)
    // The thief has the phone and a tablet of their own: neither removes the laptop or the friends at once, by any action
    const wants: Partial<PersonRules>[] = [{ devices: both }, { recovery: null }, { waitMs: 1n }, { devices: both, recovery: { threshold: 1n, members: [{ who: t, weight: 1n }] } }]
    for (const change of wants) {
      expect(ledger.outcome(changeNow(added, change, both))).toBe(disagreed)
      expect(ledger.outcome(proposeChange(added, change, ledger.now + waitMs - 1n, both))).toBe(soon)
      const now = changeNow(added, change, both), as = (name: string) => ({ ...now, inputs: [{ ...now.inputs![0]!, redeemer: name === 'Use' ? asPerson(added, p).redeemer : name === 'Add' ? addDevices(alice, [t], p).inputs![0]!.redeemer!
        : stopChange(added, both).inputs![0]!.redeemer! }] })
      expect(['Use', 'Add', 'Stop'].map(name => ledger.outcome(as(name)))).toEqual([wrongNext, wrongNext, wrongNext])
    }
  })
  it('stops what the thief proposes, and with those they chose removes the device at once', () => {
    const { ledger, alice, send } = world(), [theirs] = ledger.apply(proposeChange(alice, { devices: [p], recovery: null }, ledger.now + waitMs, [p])) as [VersionedObject]
    for (const by of [[l], sorted(b, c)]) expect(ledger.outcome(stopChange(theirs, by))).toBe('accepted')
    // The thief could stop the owner's proposals too, so it takes the friends, and a device with them
    expect([[l], sorted(l, b), sorted(b, c)].map(by => ledger.outcome(changeNow(theirs, { devices: [l] }, by)))).toEqual([disagreed, disagreed, notDevice])
    const [safe] = ledger.apply(changeNow(theirs, { devices: [l, t] }, sorted(l, b, c))) as [VersionedObject]
    expect(readPerson(safe)).toEqual({ devices: sorted(l, t), recovery: readPerson(alice)!.recovery, waitMs, pending: null })
    expect(ledger.outcome(send(asPerson(safe, p), 1n))).toBe(notDevice)
  })
  it('can read whatever the thief proposed, to stop it', () => {
    const { ledger, alice } = world(), good = proposeChange(alice, { devices: [p] }, ledger.now + waitMs, [p]), odd = { devices: [p, p], recovery: { threshold: 99n, members: [] }, waitMs: 0n }
    // The builders refuse such rules, the ledger does not
    expect(() => proposeChange(alice, odd, ledger.now + waitMs, [p])).toThrow(TypeError)
    const datum = wire({ pending: [1, { readyAtMs: ledger.now + waitMs, rules: { devices: [p, p], members: [], threshold: 99n, waitMs: 0n } }], rules: { devices: sorted(p, l), members: sorted(b, c, d).map(who => ({ weight: 1n, who })), threshold: 2n, waitMs } })
    const [strange] = ledger.apply({ ...good, outputs: [{ ...good.outputs![0]!, datum }] }) as [VersionedObject]
    expect(readPerson(strange)!.pending).toEqual({ ...odd, readyAtMs: ledger.now + waitMs })
    expect(ledger.outcome(stopChange(strange, [l]))).toBe('accepted')
  })
  it('refuses rules that make no sense', () => {
    for (const bad of [{ devices: [] }, { devices: [p, p] }, { devices: Array.from({ length: 17 }, (_, i) => new Uint8Array(32).fill(i)) }, { devices: [p], waitMs: 0n },
      { devices: [p], recovery: { ...friends, threshold: 4n } }]) expect(() => personOf({ waitMs, ...bad })).toThrow(TypeError)
    const { alice } = world()
    expect(readPerson({ ...alice, datum: treasuryOf({ threshold: 1n, members: [{ who: p, weight: 1n }] }).datum! })).toBeNull()
  })
})

describe('shared money that gives allowances', () => {
  it('needs as many members as a payment does', () => {
    const { ledger, usd } = world(), [fund] = ledger.apply({ signers: [b], outputs: [treasuryOf({ threshold: 2n, members: [b, c, d].map(who => ({ who, weight: 1n })) })] }) as [VersionedObject]
    const eur = asset(TEST_LEDGER, d, { name: 'eur' }), terms = (...signers: Uint8Array[]) => allow({ from: asTreasury(fund, signers), to: l, resourceId: eur.resourceId, limits: { total: 5n } })
    ledger.apply(defineAsset(eur, [{ to: accountOf(fund), amount: 9n }]))
    expect(ledger.outcome(terms(b))).toBe('predicate:rejected(1302)')
    const [cap] = ledger.apply(terms(b, c)) as [VersionedObject]
    const collect = (of: Uint8Array, amount: bigint) => pay({ from: asTreasury(fund, []), to: l, resourceId: of, amount, allowance: { capability: cap, by: l } })
    // For the asset it names, and no other
    expect(ledger.outcome(collect(usd.resourceId, 1n))).not.toBe('accepted')
    ledger.apply(collect(eur.resourceId, 5n))
    expect(ledger.outcome(revoke(asTreasury(fund, [c]), cap))).toBe('predicate:rejected(1302)')
    expect(ledger.outcome(revoke(asTreasury(fund, [c, d]), cap))).toBe('accepted')
  })
})

describe('the review of what a device signs', () => {
  it('counts the account as the person\'s own, and warns of a power without a limit over it', () => {
    const { alice, usd, $, send } = world(), look = (plan: IntentPlan, who: Uint8Array | readonly Uint8Array[]) => reviewIntent(draft(TEST_LEDGER, plan), who, { object: () => alice })
    const paying = send(asPerson(alice, p), 7n), granting = allow({ from: asPerson(alice, p), to: b, resourceId: usd.resourceId })
    expect(look(paying, [p, accountOf(alice)])).toMatchObject({ gives: [$(7n)], pays: [{ to: b, ...$(7n) }], settles: [{ rules: { module: 'person' }, sums: [$(7n)] }], concerns: [] })
    expect(look(paying, p)).toMatchObject({ gives: [], settles: [{ sums: [$(7n)] }] })
    // Whoever's account it is, their signature may be what grants it
    for (const who of [p, [p, accountOf(alice)]]) expect(look(granting, who)).toMatchObject({ settles: [{ rules: { module: 'person' } }], powers: [{ holder: { principalId: b } }], concerns: [{ kind: 'unlimited-power', output: 0 }] })
    expect(look(allow({ from: asPerson(alice, p), to: b, resourceId: usd.resourceId, limits: { total: 5n } }), p).concerns).toEqual([])
  })
})
