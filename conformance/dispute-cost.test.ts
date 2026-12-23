import { afterAll, beforeAll, describe, expect, it } from 'vitest'
import { CRL_INTERPRETER_SHA256, LEDGER_BUILTINS, LEDGER_FACT_FUEL, transitionPayload } from '@chronolog-ledger/runtime'
import { Bridge, credit, followHandover, predicate, rules, signHandover, tx, u64, vault, type IntentPlan, type Signer, type Term } from '@chronolog-ledger/kit'
import { UnitTy } from '@chronolog-ledger/crl-ref'
import { guardedBy, UNIT } from '../packages/kit/src/codec.js'
import { signTransition } from '../packages/kit/src/intent.js'
import { purchase, TEST_LEDGER, TestLedger, testSigner } from '@chronolog-ledger/kit/testing'
import { committeeConfigHash, committeeOf, decodeStepInput, encodeEvidence, fromHex, MAX_COMMITTEE, sha256, toHex, utf8, type LedgerRules, type StepInput, type VersionedObject } from '@chronolog-ledger/core'
import { CHECKABLE_FUEL, defaultTablesBackend, LEDGER_PROGRAM_FORMAT, ledgerStateRoot, type LedgerProgramConfig, type LedgerStateJson } from '@chronolog-ledger/ledger-program'
import { createBuiltinRuntime, sqliteProvider } from '@chronolog/peer-session'
import { QuickJsSandbox, type ContentAddressedStore } from '@chronolog/peer-session/kernel'
import { isProllyBoundary } from '@chronolog/prolly'
import { bundleLedgerReducer } from '../packages/ledger-program/src/bundle.js'
import { binary } from './interpreter-fixture.js'

/** What it costs every replica of a home to be shown a step of another ledger: the production reducer in Chronolog's sandbox. */
const cas = (defaultTablesBackend() as unknown as { cas: ContentAddressedStore }).cas
const sandbox = new QuickJsSandbox({ builtins: createBuiltinRuntime({ providers: [sqliteProvider()] }) })
const [alice, bob] = [testSigner('alice'), testSigner('bob')] as [Signer, Signer]
let module: string, crl: string
beforeAll(async () => {
  module = 'cas:sha256-' + await cas.put(utf8(await bundleLedgerReducer()), [], 'public')
  crl = 'cas:sha256-' + await cas.put(binary, [], 'public')
}, 60_000)
afterAll(() => sandbox.dispose())

const configOf = (l: TestLedger, more: Partial<LedgerProgramConfig> = {}): LedgerProgramConfig => ({ format: LEDGER_PROGRAM_FORMAT, crl, predicates: 'wasm', logId: toHex(l.ref.logId), domainId: l.ref.domainId,
  authorityCutMs: '1', maxFuel: more.checkable ? '4000000' : '10000000', revokedPrincipals: [], roles: [], programs: 'genesis', sources: [], ...more })
async function reduce(l: TestLedger, state: LedgerStateJson, plan: IntentPlan, config: LedgerProgramConfig, fact: Partial<StepInput> = {}) {
  const payload = transitionPayload(signTransition(l.ref, plan, l.signers)), started = performance.now()
  const r = await sandbox.invoke({ imports: {}, builtins: LEDGER_BUILTINS, moduleSpecifier: module, exportName: 'default', method: 'reduce', logId: toHex(l.ref.logId), state, payload, config,
    tx: { opId: 'x', intent: 'transition', author: fact.author ?? 'aa', commandId: fact.commandId ?? 'c', authorTimestampMs: Number(l.now), operationId: 'x', factId: toHex(fact.factId ?? sha256(utf8('x'))), payload },
    effectIdentity: { request: { logId: toHex(l.ref.logId), topic: 'application', partition: 'public', author: fact.author ?? 'aa', commandId: fact.commandId ?? 'c' }, prefix: '' },
    executionState: null, publicOnly: false, topics: {}, cas, casPartition: 'public', readOnly: false, maxMemoryBytes: 256 << 20, maxFuel: 1e9, reportUsage: true } as never) as { ok: boolean; value?: { ok: boolean; code?: string; state?: { tables: string } }; code?: string; detail?: string; usage?: Record<string, number> }
  return { outcome: r.ok ? r.value!.ok ? 'accepted' : r.value!.code! : r.code + ' ' + r.detail, tables: r.value?.state?.tables, ms: Math.round(performance.now() - started), usage: r.usage, payload: JSON.stringify(payload).length }
}
const checkable = (l: TestLedger, home: TestLedger) => configOf(l, { checkable: { holders: [], home: { logId: toHex(home.ref.logId), domainId: home.ref.domainId } } })
/** The least fuel a fact has anywhere: on one of Tendriller's pages. */
const LEAST_FUEL = 1_000_000
/** What it costs `home` to be shown a finding. */
const found = (home: TestLedger, f: NonNullable<IntentPlan['findings']>[number]) => reduce(home, home.state.toJson(), { signers: [bob.principalId], findings: [f], outputs: [] }, configOf(home))
/** Runs `plan` on `away` there, and then has a home be shown that step. */
async function shown(name: string, away: TestLedger, plan: IntentPlan, more: Partial<LedgerRules> = {}) {
  const home = new TestLedger([alice, bob], {}, { ...TEST_LEDGER, logId: sha256(utf8('home')) })
  away.checkable(home, { crl: fromHex(crl.slice(-64)), maxFuel: 4_000_000n, ...more })
  const before = away.state.toJson(), ran = away.try(plan)
  away.apply(plan)
  const h = away.history!, there = await reduce(away, before, plan, checkable(away, home), decodeStepInput(h.steps[0]!.input))
  const claim = h.claim(0, 1, away.now), step = h.showStep(claim, 0)
  const here = await found(home, step)
  const { outcome, tables, ...cost } = there
  console.info(name, JSON.stringify({ statementFuel: Number(ran.fuelUsed), evidence: encodeEvidence(step.evidence).length, there: cost, here: { ms: here.ms, usage: here.usage, payload: here.payload, outcome: here.outcome } }))
  expect([outcome, tables]).toEqual(['accepted', 'cas:sha256-' + toHex(ledgerStateRoot(away.state))])
  expect(here.outcome).toBe('accepted')
  return { fuel: Number(ran.fuelUsed), there, here }
}
const id = (n: number, s: string) => sha256(utf8(s + n))

describe('what a disputed step costs', () => {
  it('a payment', async () => {
    const p = purchase(TEST_LEDGER, alice, bob, { coins: 1 })
    const l = new TestLedger([alice, bob], { ...p.genesis, accounts: [{ principalId: alice.principalId, resourceId: p.usd.resourceId, amount: 1000n }] })
    await shown('payment', l, { signers: [alice.principalId], withdrawals: [{ principalId: alice.principalId, resourceId: p.usd.resourceId, amount: 1n }], outputs: [credit(bob.principalId, { resourceId: p.usd.resourceId, amount: 1n })] })
  }, 300_000)
  it('as many payments into the fullest leaves there can be as a step may read, and one more', async () => {
    const p = purchase(TEST_LEDGER, alice, bob, { coins: 1 }), accounts: { principalId: Uint8Array; resourceId: Uint8Array; amount: bigint }[] = [], targets: Uint8Array[] = [], entry = { resourceId: p.usd.resourceId, amount: 1n }
    for (let r = 0; r < 31; r++) {
      const base = id(r, 'region')
      for (let i = 0, k = 0; k < 256; i++) {
        const who = base.slice()
        new DataView(who.buffer).setUint32(20, i)
        if (isProllyBoundary(utf8('accounts/' + toHex(who) + toHex(p.usd.resourceId)), 0)) continue
        accounts.push({ principalId: who, ...entry })
        if (k++ === 100) targets.push(who)
      }
    }
    const genesis = { ...p.genesis, accounts: [...accounts, { principalId: alice.principalId, ...entry, amount: 1000n }] }
    const to = (n: number): IntentPlan => ({ signers: [alice.principalId], withdrawals: [{ principalId: alice.principalId, ...entry, amount: BigInt(n) }], outputs: targets.slice(0, n).map(t => credit(t, entry)) })
    const l = new TestLedger([alice, bob], genesis), home = new TestLedger([alice, bob], {}, { ...TEST_LEDGER, logId: sha256(utf8('home')) })
    l.checkable(home, { crl: fromHex(crl.slice(-64)), maxFuel: 4_000_000n })
    const run = async (n: number) => (await reduce(l, l.state.toJson(), to(n), checkable(l, home))).outcome
    let n = 31
    for (let step = 16; step; step >>= 1) if (n - step > 0 && await run(n - step) !== 'accepted') n -= step
    expect([await run(n), await run(n - 1)]).toEqual(['bounds:not_checkable', 'accepted'])
    await shown(n - 1 + ' full leaves', new TestLedger([alice, bob], genesis), to(n - 1))
  }, 600_000)
  it('as much of a contract as a transaction may run', async () => {
    // Every output counts what every output counts, and so on
    const deep = (n: number): Term => tx.outputs.fold(u64(0n), (_, m) => (n ? deep(n - 1) : u64(1n)).add(m).match(m, x => x))
    const { program, ref } = predicate(UnitTy, UnitTy, () => rules(...Array.from({ length: 8 }, (_, i): [Term, number] => [u64(BigInt(i)).lt(deep(2)), 9])))
    const guarded = { ownership: guardedBy(ref), datum: UNIT }
    const plain = { ownership: { kind: 'ownedByPrincipal' as const, principalId: alice.principalId } }
    for (const n of [24, 32]) {
      const l = new TestLedger([alice, bob], { programs: [program] }), [object] = l.apply({ signers: [alice.principalId], outputs: [guarded] }) as [VersionedObject]
      const { fuel, here } = await shown('fuel ' + n, l, { signers: [alice.principalId], inputs: [{ object, redeemer: UNIT, fuel: 3_600_000n }], outputs: Array.from({ length: n }, () => plain) } as never)
      // All that a step may run fits twice, at 10,000 instructions a fuel: home's own contracts need some too
      expect(here.usage!.wasmOps! / 1e4 / fuel * Number(CHECKABLE_FUEL) * 2).toBeLessThan(LEAST_FUEL)
    }
  }, 600_000)
  it('whatever may be asked about the largest committee: its handover as a step, one that is refused, and a state it signed', async () => {
    const [many, strangers] = ['one of many ', 'stranger '].map(s => Array.from({ length: MAX_COMMITTEE }, (_, i) => testSigner(s + i))) as [Signer[], Signer[]], from = committeeOf(many), everyone = [alice, bob, ...many, ...strangers]
    const bridge = new Bridge({ home: { ...TEST_LEDGER, logId: sha256(utf8('home')), resourceId: id(0, 'usd'), vault: id(0, 'vault') }, away: { ...TEST_LEDGER, issuer: alice.principalId, name: 'claim' }, trust: committeeConfigHash(from) })
    const ledger = () => new TestLedger(everyone, { programs: [vault], objects: [bridge.peer] })
    const hands = (signers: Signer[]) => followHandover(bridge.peer, signHandover(TEST_LEDGER, { contract: bridge.peer.objectId, era: 0n, from, last: { root: id(0, 'root'), throughMs: 1n }, to: committeeOf(strangers) }, signers), bob.principalId)
    const fits = (fuel: number, here: { usage?: { wasmOps?: number } }) => expect(here.usage!.wasmOps! / 1e4 / fuel * Number(CHECKABLE_FUEL) * 2).toBeLessThan(LEAST_FUEL)
    const { fuel, here } = await shown('a handover all ' + MAX_COMMITTEE + ' sign', ledger(), hands(many))
    fits(fuel, here)
    // Requested, and refused only when all of it was looked at: one signature too few is a member's, the rest are strangers'
    const l = ledger(), home = new TestLedger(everyone, {}, { ...TEST_LEDGER, logId: sha256(utf8('home')) })
    l.checkable(home, { crl: fromHex(crl.slice(-64)), maxFuel: 4_000_000n })
    l.apply({ signers: [bob.principalId], outputs: [{ ownership: { kind: 'ownedByPrincipal', principalId: bob.principalId } }] } as never)
    const plan = hands([...many.slice(0, 38), ...strangers.slice(0, 20)])
    expect(l.outcome(plan)).toBe('predicate:rejected(1512)')
    const refused = l.history!.showRefused(l.history!.claim(0, 1, l.now), l.transaction(plan))
    const { attestation, certificate, committee } = await l.export(bridge.peer, from, many)
    const signed = { finding: { kind: 'signed', log: l.ref.logId, domain: sha256(utf8(l.ref.domainId)), committee: attestation.committeeConfigHash, root: attestation.domainStateRoot, throughMs: attestation.executedThroughMs },
      evidence: { kind: 'signed', certified: { attestation, certificate, committee } } } as const
    for (const [name, f] of [['that handover refused', refused], ['a state all sign', signed]] as const) {
      const r = await found(home, f)
      console.info(name, JSON.stringify({ evidence: encodeEvidence(f.evidence).length, here: { ms: r.ms, usage: r.usage, payload: r.payload, outcome: r.outcome } }))
      expect(r.outcome).toBe('accepted')
      expect(r.usage!.wasmOps! / 1e4 * 2).toBeLessThan(LEAST_FUEL)
    }
  }, 600_000)
})
