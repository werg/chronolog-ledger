import { describe, expect, it } from 'vitest'
import { committeeOf, sha256, u256ToBytes, utf8, type ObjectImport, type ResourceEntry, type VersionedObject } from '@chronolog-ledger/core'
import { asset, Bridge, buildIntent, defineAsset, reviewIntent, transfer, type IntentPlan, type LedgerRef, type NewOutput } from './index.js'
import { wire } from './codec.js'
import { owned, TEST_LEDGER, TestLedger, testSigner } from './testing.js'

const [alice, bob, carol] = ['alice', 'bob', 'carol'].map(testSigner) as [ReturnType<typeof testSigner>, ReturnType<typeof testSigner>, ReturnType<typeof testSigner>]
const members = [1, 2, 3, 4].map(n => testSigner('member ' + n)), committee = committeeOf(members)
const [a, b, c] = [alice, bob, carol].map(s => s.principalId) as [Uint8Array, Uint8Array, Uint8Array]
const AWAY: LedgerRef = { logId: sha256(utf8('other-log')), domainId: 'market', authorityCutMs: 1n }
const UNIT = wire({ _unit: true })

/** Alice has 1000 usd at home; each ledger believes the other's committee. */
function world() {
  const usd = asset(TEST_LEDGER, a, { name: 'usd' })
  const bridge = new Bridge({ home: { ...TEST_LEDGER, resourceId: usd.resourceId }, away: { ...AWAY, issuer: c, name: 'usd from home' } })
  const home = new TestLedger([alice, bob, carol], { programs: [bridge.guard.program] })
  const away = new TestLedger([alice, bob, carol], { programs: [bridge.guard.program, bridge.policy.program], resources: [bridge.wrapped] }, AWAY)
  home.sources = [{ ...AWAY, committee }]
  away.sources = [{ ...TEST_LEDGER, committee }]
  const [money] = home.apply(defineAsset(usd, [{ to: a, entry: { resourceId: usd.resourceId, amount: 1000n } }]))
  const $ = (amount: bigint): ResourceEntry => ({ resourceId: usd.resourceId, amount }), w = (amount: bigint): ResourceEntry => ({ resourceId: bridge.wrapped.resourceId, amount })
  const exported = (l: TestLedger, o: VersionedObject) => l.export(o, committee, members.slice(0, 3))
  /** Send 100 to Bob on the away ledger and mint it there. */
  async function sent() {
    const [message, reserve, rest] = home.apply(bridge.send([money!], a, { to: b, amount: 100n })) as [VersionedObject, VersionedObject, VersionedObject]
    const x = await exported(home, message), [coin] = away.apply(bridge.receive(x, c))
    return { message, reserve, rest, x, coin: coin! }
  }
  return { usd, bridge, home, away, money: money!, $, w, exported, sent }
}
const supply = (l: TestLedger, r: Uint8Array) => l.state.supply.get(Buffer.from(r).toString('hex'))!.circulating

describe('a bridge between two ledgers', () => {
  it('sends an asset away, moves it there, and brings part of it back', async () => {
    const { bridge, home, away, exported, sent, $, w } = world()
    const { message, reserve, rest, coin } = await sent()
    expect([bridge.readMessage(message), bridge.reserveIn(reserve), rest.resources]).toEqual([{ to: b, amount: 100n }, 100n, [$(900n)]])
    expect([coin.ownership, coin.resources, supply(away, bridge.wrapped.resourceId)]).toEqual([owned(bob), [w(100n)], 100n])
    const [given, kept] = away.apply(transfer([coin], b, c, w(30n)))
    const [back] = away.apply(bridge.sendBack([given!], c, { to: a, amount: 20n }))
    expect([supply(away, bridge.wrapped.resourceId), kept!.resources]).toEqual([80n, [w(70n)]])
    const [paid, left] = home.apply(bridge.payOut(await exported(away, back!), [reserve], b))
    expect([paid!.ownership, paid!.resources, bridge.reserveIn(left!)]).toEqual([owned(alice), [$(20n)], 80n])
  })
  it('uses a message once, whichever later state proves it', async () => {
    const { bridge, home, away, exported, sent, money } = world(), { message, x, rest } = await sent()
    expect(away.outcome(bridge.receive(x, a))).toBe('import:already_used')
    home.now += 50n
    home.apply(transfer([rest], a, b, rest.resources[0]!))
    const again = await exported(home, message)
    expect(again.attestation.domainStateRoot).not.toEqual(x.attestation.domainStateRoot)
    expect(away.outcome(bridge.receive(again, a))).toBe('import:already_used')
    expect(home.outcome(bridge.send([money], a, { to: b, amount: 1n }))).toBe('object:already_consumed')
  })
  it('believes only the pinned committee, about objects that are there', async () => {
    const { bridge, home, away, sent, money, exported } = world(), { x } = await sent()
    const fresh = () => home.apply(bridge.send([home.apply(transfer([home.state.objects.keys().map(k => home.state.objects.get(k)!)
      .find(o => o.ownership.kind === 'ownedByPrincipal')!], a, a, { ...money.resources[0]!, amount: 50n } as ResourceEntry))[0]!], a, { to: b, amount: 50n }))[0]!
    const message = fresh(), good = await exported(home, message), plan = (y: ObjectImport) => away.outcome(bridge.receive(y, c))
    expect(plan(good)).toBe('accepted')
    expect(plan(await home.export(message, committee, members.slice(0, 2)))).toBe('qc:insufficient_weight')
    const others = [5, 6, 7].map(n => testSigner('member ' + n))
    expect(plan(await home.export(message, committeeOf(others), others))).toBe('qc:context_mismatch')
    expect(plan(await home.export(message, committee, members, { logId: sha256(utf8('third log')) }))).toBe('import:unknown_source')
    expect(plan({ ...good, attestation: { ...good.attestation, executedThroughMs: 7n } })).toBe('qc:invalid_signature')
    const forged = { ...message, datum: wire(['Message', { amount: u256ToBytes(5000n), to: b }]) }
    expect(plan({ ...good, object: forged })).toBe('import:not_in_state')
    expect(plan({ ...good, object: { ...good.object, version: 1n } })).toBe('import:not_in_state')
    expect(plan({ ...good, proof: x.proof })).toBe('import:not_in_state')
    away.sources = []
    expect(plan(good)).toBe('import:unknown_source')
  })
  it('lets nobody announce what did not happen', () => {
    const { bridge, home, away, money, $, w } = world(), send = bridge.send([money], a, { to: b, amount: 100n }), [message, reserve, rest] = send.outputs! as [NewOutput, NewOutput, NewOutput]
    const tryHome = (outputs: NewOutput[], more: Partial<IntentPlan> = {}) => home.outcome({ ...send, outputs, ...more }), datum = (n: bigint) => wire(['Message', { amount: u256ToBytes(n), to: b }])
    expect(tryHome([message, reserve, rest])).toBe('accepted')
    // Without the money, for more than the money, twice for the same money, for nothing, or carrying value itself
    expect(tryHome([message, { ownership: owned(alice), resources: [$(1000n)] }])).toBe('predicate:rejected(1505)')
    expect(tryHome([{ ...message, datum: datum(101n) }, reserve, rest])).toBe('predicate:rejected(1505)')
    expect(tryHome([message, { ...message, datum: datum(100n) }, reserve, rest])).toBe('predicate:rejected(1504)')
    expect(tryHome([{ ...message, datum: datum(0n) }, { ownership: owned(alice), resources: [$(1000n)] }])).toBe('predicate:rejected(1503)')
    expect(tryHome([{ ...message, resources: [$(100n)] }, rest])).toBe('predicate:rejected(1503)')
    // Money the message counts must be in a reserve the bridge judged
    const unjudged: NewOutput = { ...reserve, ownership: { ...reserve.ownership, checkOnInit: false } as NewOutput['ownership'] }
    delete (unjudged as { redeemer?: unknown }).redeemer
    expect(tryHome([message, unjudged, rest])).toBe('predicate:rejected(1505)')
    // Away, a message needs a burn, and a burn a message
    expect(away.outcome({ signers: [a], outputs: [message] })).toBe('predicate:rejected(1505)')
    expect(away.outcome({ signers: [a], deltas: [{ entry: w(5n), direction: 'mint', capability: null, redeemer: UNIT }],
      outputs: [{ ownership: owned(alice), resources: [w(5n)] }] })).toBe('predicate:rejected(1506)')
  })
  it('is explained before it is signed', async () => {
    const { bridge, home, away, money, exported, $, w } = world(), plan = bridge.send([money], a, { to: b, amount: 100n })
    const find = () => money, body = buildIntent(TEST_LEDGER, plan), seen = reviewIntent(body, a, find, [bridge])
    expect(seen).toMatchObject({ gives: [$(100n)], receives: [], concerns: [], locks: [{ rules: { module: 'bridge', terms: { message: { to: b, amount: 100n } } } },
      { resources: [$(100n)], rules: { module: 'bridge', terms: { message: null } } }] })
    expect(reviewIntent(body, a, find).concerns.map(x => x.kind)).toEqual(['unknown-guard', 'unknown-guard'])
    const [message] = home.apply(plan), arrival = reviewIntent(buildIntent(AWAY, bridge.receive(await exported(home, message!), b)), b, find, [bridge])
    expect([arrival.receives, arrival.imports.length, arrival.concerns, away.balance(bob, bridge.wrapped)]).toEqual([[w(100n)], 1, [], 0n])
  })
  it('believes no object that only looks like a message', async () => {
    const { bridge, home, away, exported, money } = world(), [message] = bridge.send([money], a, { to: b, amount: 100n }).outputs!
    // The guard never judged this one, and this one is under no guard at all
    const { redeemer: _, ...rest } = message!, plain = (ownership: NewOutput['ownership']): NewOutput => ({ ...rest, ownership })
    const fakes = home.apply({ signers: [a], outputs: [plain({ ...message!.ownership, checkOnInit: false } as NewOutput['ownership']), plain({ kind: 'immutable' })] })
    const good = bridge.receive(await exported(home, home.apply(bridge.send([money], a, { to: b, amount: 100n }))[0]!), c)
    for (const fake of fakes) expect(away.outcome({ ...good, imports: [await exported(home, fake)] })).toBe('predicate:rejected(1506)')
  })
  it('mints exactly what was sent, for whom it was sent to, and pays out no more than was burned', async () => {
    const { bridge, home, away, exported, w, $, money } = world()
    const [message, reserve] = home.apply(bridge.send([money], a, { to: b, amount: 100n })) as [VersionedObject, VersionedObject]
    const plan = bridge.receive(await exported(home, message), c), [mint] = plan.deltas!
    const mints = (n: bigint, outputs: NewOutput[], deltas = [{ ...mint!, entry: w(n) }]) => away.outcome({ ...plan, deltas, outputs })
    expect(mints(101n, [{ ownership: owned(bob), resources: [w(101n)] }])).toBe('predicate:rejected(1507)')
    expect(mints(200n, [{ ownership: owned(bob), resources: [w(200n)] }], [mint!, mint!])).toBe('predicate:rejected(1507)')
    expect(mints(100n, [{ ownership: owned(carol), resources: [w(100n)] }])).toBe('predicate:rejected(1508)')
    const [coin] = away.apply(plan), [back] = away.apply(bridge.sendBack([coin!], b, { to: a, amount: 60n })), x = await exported(away, back!)
    const pay = bridge.payOut(x, [reserve], c), [paid, left] = pay.outputs! as [NewOutput, NewOutput]
    const pays = (outputs: NewOutput[], more: Partial<IntentPlan> = {}) => home.outcome({ ...pay, outputs, ...more })
    expect(pays([paid, left])).toBe('accepted')
    expect(pays([{ ...paid, resources: [$(61n)] }, { ...left, resources: [$(39n)] }])).toBe('predicate:rejected(1507)')
    expect(pays([{ ...paid, ownership: owned(carol) }, left])).toBe('predicate:rejected(1508)')
    expect(pays([{ ...paid, ownership: paid.ownership, allocatedTo: undefined } as unknown as NewOutput, left])).toBe('predicate:rejected(1508)')
    // The rest cannot go where the bridge does not answer for it, and nothing leaves without a message
    expect(pays([paid, { ownership: owned(carol), resources: [$(40n)] }])).toBe('predicate:rejected(1507)')
    expect(pays([left], { imports: [], outputs: [{ ...left, resources: [$(100n)] }] })).toBe('predicate:rejected(1506)')
    // A message itself is never spent
    expect(home.outcome({ signers: [a], inputs: [{ object: message, redeemer: UNIT }] })).toBe('predicate:rejected(1501)')
  })
})
