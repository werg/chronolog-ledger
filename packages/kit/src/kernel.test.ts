import { describe, expect, it } from 'vitest'
import { onceId, sha256, toHex, utf8, type ResourceEntry, type VersionedObject } from '@chronolog-ledger/core'
import { recordTy, U256Ty, UnitTy, vec } from '@chronolog-ledger/crl-ref'
import { predicate, reject, rules, total, tx, u256 } from './dsl.js'
import { u256ToBytes } from '@chronolog-ledger/core'
import { judgedBy, UNIT, wire } from './codec.js'
import { escrow, lockEscrow, settleEscrow, signEscrowAgreement, type EscrowAgreement } from './escrow.js'
import type { IntentPlan, NewOutput } from './intent.js'
import { capability, owned, TestLedger, testSigner } from './testing.js'

const alice = testSigner('alice'), bob = testSigner('bob'), carol = testSigner('carol'), dave = testSigner('dave')
const unit = (n: number) => sha256(utf8('unit-' + n))
const units = (...ns: number[]) => ns.map(unit).sort((a, b) => toHex(a) < toHex(b) ? -1 : 1)

function world() {
  const l = new TestLedger([alice, bob, carol, dave], { programs: [escrow] })
  const usd = l.descriptor(alice, 'usd'), art = l.descriptor(alice, 'art', { kind: 'non-fungible' })
  const cash = (n: bigint): ResourceEntry => ({ resourceId: usd.resourceId, amount: n })
  const pieces = (...ns: number[]): ResourceEntry => ({ resourceId: art.resourceId, units: units(...ns) })
  const [money, more, works, mint] = l.apply({ signers: [alice.principalId], definitions: [usd, art],
    deltas: [{ entry: cash(150n), direction: 'mint', capability: null }, { entry: pieces(1, 2), direction: 'mint', capability: null }],
    outputs: [{ ownership: owned(alice), resources: [cash(100n)] }, { ownership: owned(alice), resources: [cash(50n)] },
      { ownership: owned(alice), resources: [pieces(1, 2)] },
      { ownership: owned(alice), capability: capability(alice, { kind: 'MintCap', resourceIds: [usd.resourceId, art.resourceId].sort((a, b) => toHex(a) < toHex(b) ? -1 : 1) },
        { delegationDepth: 2, limits: { total: 100n, perTx: 60n, period: null } }) }] }) as [VersionedObject, VersionedObject, VersionedObject, VersionedObject]
  return { l, usd, art, cash, pieces, money, more, works, mint }
}

describe('resources', () => {
  it('defines a resource once, by its issuer, and never outside its own preimage', () => {
    const { l, usd } = world()
    expect(l.outcome({ signers: [alice.principalId], definitions: [usd] })).toBe('resource:already_defined')
    const euro = l.descriptor(bob, 'euro')
    expect(l.outcome({ signers: [alice.principalId], definitions: [euro] })).toBe('resource:issuer_unsigned')
    // Another by the same name is another resource: what it is called says all of it
    expect(toHex(l.descriptor(bob, 'euro', { displayDecimals: 2 }).resourceId)).not.toBe(toHex(euro.resourceId))
    expect(l.outcome({ signers: [bob.principalId], definitions: [euro] })).toBe('accepted')
  })
  it('conserves amounts', () => {
    const { l, cash, money } = world()
    const pay = (n: bigint): IntentPlan => ({ signers: [alice.principalId], inputs: [{ object: money }],
      outputs: [{ ownership: owned(bob), resources: [cash(n)] }] })
    expect(l.outcome(pay(100n))).toBe('accepted')
    expect(l.outcome(pay(99n))).toBe('conservation:mismatch')
    expect(l.outcome(pay(101n))).toBe('conservation:mismatch')
    expect(l.outcome(pay(0n))).toBe('conservation:zero_dust')
  })
  it('conserves units one to one and never mints one twice, not even after it was burned', () => {
    const { l, art, pieces, works } = world()
    const move = (...out: ResourceEntry[]): IntentPlan => ({ signers: [alice.principalId], inputs: [{ object: works }],
      outputs: out.map(r => ({ ownership: owned(bob), resources: [r] })) })
    expect(l.outcome(move(pieces(1), pieces(2)))).toBe('accepted')
    expect(l.outcome(move(pieces(1, 2), pieces(2)))).toBe('conservation:duplicate_unit')
    expect(l.outcome(move(pieces(1, 3)))).toBe('conservation:mismatch')
    expect(l.outcome(move({ resourceId: art.resourceId, amount: 2n }))).toBe('conservation:mismatch')
    const pass = l.descriptor(alice, 'pass', { kind: 'non-fungible' }), one: ResourceEntry = { resourceId: pass.resourceId, units: units(7) }
    const caps = capability(alice, { kind: 'BurnCap', resourceIds: [pass.resourceId] })
    const [ticket, burn, mint] = l.apply({ signers: [alice.principalId], definitions: [pass], deltas: [{ entry: one, direction: 'mint', capability: null }],
      outputs: [{ ownership: owned(alice), resources: [one] }, { ownership: owned(alice), capability: caps },
        { ownership: owned(alice), capability: capability(alice, { kind: 'MintCap', resourceIds: [pass.resourceId] }) }] })
    l.apply({ signers: [alice.principalId], inputs: [{ object: ticket! }], refs: [burn!], deltas: [{ entry: one, direction: 'burn', capability: burn! }] })
    expect(l.outcome({ signers: [alice.principalId], refs: [mint!], deltas: [{ entry: one, direction: 'mint', capability: mint! }],
      outputs: [{ ownership: owned(alice), resources: [one] }] })).toBe('conservation:unit_already_minted')
  })
  it('keeps a fixed supply fixed', () => {
    const { l } = world()
    const gold = l.descriptor(bob, 'gold', { supplyPolicy: 'fixed' }), entry: ResourceEntry = { resourceId: gold.resourceId, amount: 5n }
    const define: IntentPlan = { signers: [bob.principalId], definitions: [gold], deltas: [{ entry, direction: 'mint', capability: null }],
      outputs: [{ ownership: owned(bob), resources: [entry] }] }
    const cap: NewOutput = { ownership: owned(bob), capability: capability(bob, { kind: 'MintCap', resourceIds: [gold.resourceId] }) }
    expect(l.outcome({ ...define, outputs: [...define.outputs!, cap] })).toBe('capability:not_issuable')
    l.apply(define)
    expect(l.outcome({ ...define, definitions: [] })).toBe('capability:not_found')
  })
})

describe('capabilities', () => {
  it('counts uses against a total and a per-transition limit without consuming the capability', () => {
    const { l, cash, mint } = world()
    const issue = (...amounts: bigint[]): IntentPlan => ({ signers: [alice.principalId], refs: [mint],
      deltas: amounts.map(n => ({ entry: cash(n), direction: 'mint' as const, capability: mint })),
      outputs: [{ ownership: owned(bob), resources: [cash(amounts.reduce((a, b) => a + b))] }] })
    expect(l.outcome(issue(61n))).toBe('capability:quantitative_exceeded')
    expect(l.outcome(issue(30n, 31n))).toBe('capability:quantitative_exceeded')
    expect(l.outcome({ ...issue(10n), signers: [bob.principalId] })).toBe('capability:not_held')
    // Two signed at once against the same version both apply
    const [first, second] = [{ ...issue(60n), once: { id: onceId(null, new Uint8Array(28)) } }, issue(40n)]
    l.apply(first)
    expect(l.outcome(issue(41n))).toBe('capability:quantitative_exceeded')
    expect(l.outcome(first)).toBe('once:done')
    l.apply(second)
    expect(l.outcome(issue(1n))).toBe('capability:quantitative_exceeded')
    expect(l.state.grants.get(toHex(mint.objectId))).toMatchObject({ used: 100n, revoked: false })
    // A successor is the same capability: it moves to another holder and gains nothing
    const move = (c = mint.capability!): IntentPlan => ({ signers: [alice.principalId], inputs: [{ object: mint }], outputs: [{ ownership: owned(bob), successorOf: mint, capability: c }] })
    expect(l.outcome(move({ ...mint.capability!, limits: { total: null, perTx: null, period: null } }))).toBe('capability:successor_mismatch')
    const [moved] = l.apply(move())
    expect(l.outcome({ ...issue(1n), signers: [bob.principalId], refs: [moved!], deltas: [{ entry: cash(1n), direction: 'mint', capability: moved! }] }))
      .toBe('capability:quantitative_exceeded')
  })
  it('delegates only what the parent can do, and charges every ancestor', () => {
    const { l, usd, cash, mint } = world()
    const c = mint.capability!
    const child = (more: object = {}): IntentPlan => ({ signers: [alice.principalId], refs: [mint], outputs: [
      { ownership: owned(bob), capability: { ...c, spec: { kind: 'MintCap', resourceIds: [usd.resourceId] }, lineage: [mint.objectId], delegationDepth: 1,
        limits: { total: null, perTx: null, period: null }, ...more } }] })
    expect(l.outcome({ ...child(), signers: [bob.principalId] })).toBe('capability:not_held')
    expect(l.outcome(child({ delegationDepth: 2 }))).toBe('capability:not_attenuated')
    expect(l.outcome(child({ spec: { kind: 'BurnCap', resourceIds: [usd.resourceId] } }))).toBe('capability:not_attenuated')
    expect(l.outcome(child({ spec: { kind: 'MintCap', resourceIds: [unit(3)] } }))).toBe('capability:not_attenuated')
    expect(l.outcome(child({ lineage: [unit(3)] }))).toBe('capability:not_found')
    expect(l.outcome(child({ lineage: [] }))).toBe('capability:not_issuable')
    const [given] = l.apply(child()) as [VersionedObject]
    const use = (n: bigint): IntentPlan => ({ signers: [bob.principalId], refs: [given], deltas: [{ entry: cash(n), direction: 'mint', capability: given }],
      outputs: [{ ownership: owned(bob), resources: [cash(n)] }] })
    // The child has no limits of its own; its parent's bind it
    expect(l.outcome(use(61n))).toBe('capability:quantitative_exceeded')
    l.apply(use(60n))
    expect(l.outcome(use(41n))).toBe('capability:quantitative_exceeded')
    expect([mint, given].map(o => l.state.grants.get(toHex(o.objectId))!.used)).toEqual([60n, 0n])
  })
  it('revokes from the next use on, for everything under it, by whoever granted or delegated it', () => {
    const { l, usd, money, cash } = world()
    const grant = capability(alice, { kind: 'SpendCap', grantor: alice.principalId, resourceIds: [usd.resourceId], allowedRecipients: null }, { delegationDepth: 1 })
    const [cap] = l.apply({ signers: [alice.principalId], outputs: [{ ownership: owned(bob), capability: grant }] }) as [VersionedObject]
    const [helper] = l.apply({ signers: [bob.principalId], refs: [cap],
      outputs: [{ ownership: owned(carol), capability: { ...grant, delegationDepth: 0, lineage: [cap.objectId] } }] }) as [VersionedObject]
    const spend = (by: typeof alice, o: VersionedObject): IntentPlan => ({ signers: [by.principalId], inputs: [{ object: money }], refs: [o],
      uses: [{ capability: o, spend: money, resourceId: usd.resourceId }], outputs: [{ ownership: owned(by), resources: [cash(100n)] }] })
    const revoke = (by: typeof alice, ...what: VersionedObject[]): IntentPlan => ({ signers: [by.principalId], revoke: what })
    expect(l.outcome(spend(carol, helper))).toBe('accepted')
    // Neither a holder nor a stranger revokes what was granted to them
    expect(l.outcome(revoke(carol, helper))).toBe('capability:revoker_unsigned')
    expect(l.outcome(revoke(bob, cap))).toBe('capability:revoker_unsigned')
    expect(l.outcome(revoke(alice, { ...money, capability: grant }))).toBe('capability:not_found')
    for (const by of [alice, bob]) expect(l.outcome(revoke(by, helper))).toBe('accepted')
    // In the same transition, before the use
    expect(l.outcome({ ...spend(carol, helper), signers: [bob.principalId, carol.principalId], revoke: [helper] })).toBe('capability:revoked')
    l.apply(revoke(alice, cap))
    expect(l.outcome(spend(bob, cap))).toBe('capability:revoked')
    expect(l.outcome(spend(carol, helper))).toBe('capability:revoked')
    expect(l.outcome(revoke(alice, cap))).toBe('capability:revoked')
    expect(l.outcome({ signers: [bob.principalId], refs: [cap], outputs: [{ ownership: owned(dave), capability: { ...grant, delegationDepth: 0, lineage: [cap.objectId] } }] }))
      .toBe('capability:revoked')
  })
  it('never lets a holder use up a capability that has no total', () => {
    const { l } = world(), most = 2n ** 256n - 1n
    const grant = capability(alice, { kind: 'ActCap', grantor: alice.principalId, scope: 'anything', targetObjectId: null, boundDigest: null }, { delegationDepth: 1 })
    const [cap] = l.apply({ signers: [alice.principalId], outputs: [{ ownership: owned(bob), capability: grant }] }) as [VersionedObject]
    const [child] = l.apply({ signers: [bob.principalId], refs: [cap],
      outputs: [{ ownership: owned(carol), capability: { ...grant, delegationDepth: 0, lineage: [cap.objectId] } }] }) as [VersionedObject]
    const [note] = l.apply({ signers: [carol.principalId], outputs: [{ ownership: owned(carol) }] }) as [VersionedObject]
    const act = (by: typeof alice, o: VersionedObject, amount: bigint): IntentPlan => ({ signers: [by.principalId, carol.principalId], refs: [o],
      inputs: [{ object: note }], uses: [{ capability: o, act: note, amount }] })
    const [again] = l.apply({ ...act(alice, child, most), outputs: [{ ownership: owned(carol) }] }) as [VersionedObject]
    expect(l.outcome({ ...act(bob, cap, 1n), inputs: [{ object: again }], uses: [{ capability: cap, act: again, amount: 1n }] })).toBe('accepted')
  })
  it('limits each period, and never reopens an earlier one', () => {
    const { l } = world()
    const token = l.descriptor(bob, 'token'), entry = (n: bigint): ResourceEntry => ({ resourceId: token.resourceId, amount: n })
    const [cap] = l.apply({ signers: [bob.principalId], definitions: [token], outputs: [{ ownership: owned(bob), capability: capability(bob,
      { kind: 'MintCap', resourceIds: [token.resourceId] }, { limits: { total: 250n, perTx: null, period: { lengthMs: 1000n, amount: 100n } } }) }] }) as [VersionedObject]
    const mint = (n: bigint): IntentPlan => ({ signers: [bob.principalId], refs: [cap], deltas: [{ entry: entry(n), direction: 'mint', capability: cap }],
      outputs: [{ ownership: owned(bob), resources: [entry(n)] }] })
    l.now = 1999n
    l.apply(mint(100n))
    expect(l.outcome(mint(1n))).toBe('capability:quantitative_exceeded')
    l.now = 2000n
    l.apply(mint(100n))
    // Dated back into the period before, whether or not that one was used up
    l.now = 1999n
    expect(l.outcome(mint(1n))).toBe('capability:period_closed')
    l.now = 9000n
    expect(l.outcome(mint(51n))).toBe('capability:quantitative_exceeded')
    expect(l.outcome(mint(50n))).toBe('accepted')
  })
  it('lets a grantor allow spending, to named recipients, and nobody else grant it', () => {
    const { l, usd, cash, money } = world()
    const spec = { kind: 'SpendCap' as const, grantor: alice.principalId, resourceIds: [usd.resourceId], allowedRecipients: [carol.principalId] }
    const grant = (by: typeof alice): IntentPlan => ({ signers: [by.principalId], outputs: [{ ownership: owned(bob), capability: capability(alice, spec) }] })
    expect(l.outcome(grant(bob))).toBe('capability:grantor_unsigned')
    const [cap] = l.apply(grant(alice))
    const spend = (to: typeof alice, uses = [{ capability: cap!, spend: money, resourceId: usd.resourceId }]): IntentPlan => ({ signers: [bob.principalId],
      inputs: [{ object: money }], refs: [cap!], uses, outputs: [{ ownership: owned(to), resources: [cash(100n)] }] })
    expect(l.outcome(spend(carol))).toBe('accepted')
    expect(l.outcome(spend(bob))).toBe('capability:scope_violation')
    expect(l.outcome(spend(carol, []))).toBe('auth:missing_owner_signature')
    expect(l.outcome({ ...spend(carol), signers: [dave.principalId] })).toBe('capability:not_held')
  })
})

describe('escrow', () => {
  function locked(asset: (w: ReturnType<typeof world>) => { entry: ResourceEntry; from: VersionedObject; rest: ResourceEntry[] }) {
    const w = world(), { entry, from, rest } = asset(w)
    const deal: EscrowAgreement = { buyer: alice.principalId, seller: bob.principalId, arbiter: carol.principalId, asset: entry, deadlineMs: 2000n,
      documentDigest: sha256(utf8('contract')) }
    const agreement = signEscrowAgreement(w.l.ref, deal, alice, bob)
    const plan: IntentPlan = { signers: [alice.principalId], inputs: [{ object: from }], statements: [agreement],
      outputs: [lockEscrow(w.l.ref, deal, agreement), ...rest.map(r => ({ ownership: owned(alice), resources: [r] }))] }
    return { ...w, deal, agreement, plan }
  }
  const inCash = () => locked(w => ({ entry: w.cash(60n), from: w.money, rest: [w.cash(40n)] }))
  const settle = (s: ReturnType<typeof inCash>, box: VersionedObject, how: 'Release' | 'Refund', by: typeof alice, more: Partial<IntentPlan> = {}): IntentPlan => {
    const { input, output } = settleEscrow(box, s.deal, how)
    return { signers: [by.principalId], inputs: [input], outputs: [output], ...more }
  }

  it('locks only under the agreement both parties signed', () => {
    const s = inCash()
    expect(s.l.outcome(s.plan)).toBe('accepted')
    expect(s.l.outcome({ ...s.plan, statements: [] })).toBe('predicate:rejected(1003)')
    const other = signEscrowAgreement(s.l.ref, { ...s.deal, deadlineMs: 9000n }, alice, bob)
    expect(s.l.outcome({ ...s.plan, statements: [other], outputs: [lockEscrow(s.l.ref, s.deal, other), ...s.plan.outputs!.slice(1)] })).toBe('predicate:rejected(1003)')
  })
  it('releases to the seller before the deadline and refunds the buyer after it', () => {
    const s = inCash(), [box] = s.l.apply(s.plan) as [VersionedObject]
    expect(s.l.outcome(settle(s, box, 'Release', alice))).toBe('accepted')
    expect(s.l.outcome(settle(s, box, 'Release', carol))).toBe('accepted')
    expect(s.l.outcome(settle(s, box, 'Release', bob))).toBe('predicate:rejected(1006)')
    expect(s.l.outcome(settle(s, box, 'Refund', alice))).toBe('predicate:rejected(1007)')
    expect(s.l.outcome(settle(s, box, 'Refund', bob))).toBe('accepted')
    const theft: IntentPlan = { ...settle(s, box, 'Release', carol) }
    expect(s.l.outcome({ ...theft, outputs: [{ ...theft.outputs![0]!, ownership: owned(carol) }] })).toBe('predicate:rejected(1008)')
    s.l.now = 2000n
    expect(s.l.outcome(settle(s, box, 'Release', alice))).toBe('predicate:rejected(1005)')
    expect(s.l.outcome(settle(s, box, 'Refund', dave))).toBe('accepted')
  })
  it('lets the arbiter hand one decision to someone else', () => {
    const s = inCash(), [box] = s.l.apply(s.plan) as [VersionedObject]
    const [cap] = s.l.apply({ signers: [carol.principalId], outputs: [{ ownership: owned(dave), capability: capability(carol,
      { kind: 'ActCap', grantor: carol.principalId, scope: 'escrow.release', targetObjectId: box.objectId, boundDigest: null }) }] }) as [VersionedObject]
    expect(s.l.outcome(settle(s, box, 'Release', dave, { refs: [cap], uses: [{ capability: cap, act: box, amount: 60n }] }))).toBe('accepted')
    expect(s.l.outcome(settle(s, box, 'Release', dave, { refs: [cap], uses: [{ capability: cap, act: box, amount: 59n }] }))).toBe('predicate:rejected(1006)')
    expect(s.l.outcome(settle(s, box, 'Release', dave))).toBe('predicate:rejected(1006)')
  })
  it('settles two escrows in one transition, and never lets both count one payout', () => {
    const s = inCash(), [first] = s.l.apply(s.plan) as [VersionedObject]
    const [money] = s.l.apply({ signers: [alice.principalId], inputs: [{ object: s.more }], 
      outputs: [{ ownership: owned(alice), resources: [s.cash(50n)] }] }) as [VersionedObject]
    const [cash] = s.l.apply({ signers: [alice.principalId], inputs: [{ object: money }], refs: [s.mint],
      deltas: [{ entry: s.cash(10n), direction: 'mint', capability: s.mint }], outputs: [{ ownership: owned(alice), resources: [s.cash(60n)] }] }) as [VersionedObject]
    const [second] = s.l.apply({ ...s.plan, inputs: [{ object: cash }], outputs: [s.plan.outputs![0]!] }) as [VersionedObject]
    const a = settleEscrow(first, s.deal, 'Release'), b = settleEscrow(second, s.deal, 'Release')
    const both: IntentPlan = { signers: [alice.principalId], inputs: [a.input, b.input], outputs: [a.output, b.output] }
    expect(s.l.outcome(both)).toBe('accepted')
    // One payout for two escrows, the other 60 to a thief
    expect(s.l.outcome({ ...both, outputs: [a.output, { ownership: owned(dave), resources: [s.cash(60n)] }] })).toBe('predicate:rejected(1008)')
    expect(s.l.outcome({ ...both, outputs: [a.output, { ...b.output, ownership: owned(dave) }] })).toBe('predicate:rejected(1008)')
    expect(s.l.outcome({ ...both, outputs: [a.output, { ownership: owned(dave), resources: [s.cash(60n)], allocatedTo: first }] })).toBe('predicate:rejected(1008)')
  })
  it('holds units as it holds amounts, and records what a settlement did', () => {
    const s = locked(w => ({ entry: w.pieces(1), from: w.works, rest: [w.pieces(2)] })), [box] = s.l.apply(s.plan) as [VersionedObject]
    const result = s.l.try(settle(s, box, 'Release', alice))
    if (!result.ok) throw new Error(result.code)
    expect([...result.state.intentions.values()]).toMatchObject([{ topic: 'ledger.consumed', payload: { objectId: toHex(box.objectId), version: '0',
      outputs: [{ owner: toHex(bob.principalId), resources: [{ quantity: '1', units: [toHex(unit(1))] }] }] } }])
  })
})

describe('programs', () => {
  it('runs only programs the ledger holds, and takes new ones only when open', () => {
    const { l, cash, money } = world()
    const bare = new TestLedger([alice])
    const guard = { kind: 'ownedByPredicate' as const, predicateRef: ['cas', unit(1)] as const, paramsDigest: unit(1), checkOnInit: false }
    expect(l.outcome({ signers: [alice.principalId], inputs: [{ object: money }], outputs: [{ ownership: guard, resources: [cash(100n)] }] })).toBe('predicate:unknown_program')
    expect(bare.outcome({ signers: [alice.principalId], programs: [escrow] })).toBe('predicate:programs_closed')
    bare.programs = 'open'
    bare.apply({ signers: [alice.principalId], programs: [escrow] })
    expect(bare.state.programs.size).toBe(1)
  })
  it('says of a sum that it is none where a program could not hold it, and leaves nothing out', () => {
    const all = (1n << 256n) - 1n, shares = predicate(recordTy({ shares: vec(U256Ty, 4) }), UnitTy, d => tx.target.cases({
      OutputInit: () => total(d.get('shares'), x => x).match(reject(1), sum => rules([sum.eq(u256(all)), 2])) }, reject(3)))
    const { l } = world(), take = (...of: bigint[]) => l.outcome({ signers: [alice.principalId], programs: [shares.program],
      outputs: [{ ownership: judgedBy(shares.ref), datum: wire({ shares: of.map(u256ToBytes) }), redeemer: UNIT }] })
    l.programs = 'open'
    expect([take(all), take(all - 1n, 1n), take(0n, all, 0n)]).toEqual(['accepted', 'accepted', 'accepted'])
    expect([take(all, 1n), take(1n, all), take(all, all, 5n), take(1n << 255n, 1n << 255n)]).toEqual(Array(4).fill('predicate:rejected(1)'))
    expect(take(5n)).toBe('predicate:rejected(2)')
  })
})
