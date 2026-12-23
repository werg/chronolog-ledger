import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { afterEach, beforeAll, describe, expect, it, vi } from 'vitest'
import { array, bytes, decodeConsumedMarker, decodeLedgerCbor, decodeLedgerImport, decodeSignedStatement, decodeTransitionIntent, encodeLedgerCbor, fromHex, MAX_CBOR_BYTES, sha256, text, toHex, utf8 } from '@chronolog-ledger/core'
import { evalProgram } from '@chronolog-ledger/crl-ref'
import {
  defaultTablesBackend, EMPTY_TABLES_ROOT, encodeCrlRequest, LedgerState, type LedgerStateJson, type LedgerTablesBackend,
} from '@chronolog-ledger/ledger-program'
import { createLedgerLog, LEDGER_FACT_FUEL, openLedger } from '@chronolog-ledger/runtime'
import { createLogIdentity } from '@chronolog/peer-session'
import { ContentAddressedStore, FuelMeter, MemoryBytesStore, WasmSandbox } from '@chronolog/peer-session/kernel'
import { native } from './rust-oracle.js'
import { bundleLedgerReducer } from '../packages/ledger-program/src/bundle.js'
import { binary, escrowLedger, invocations, nodeInvokeJson, type Invocation } from './interpreter-fixture.js'
import {
  alice, asLean, bob, fixtureSign, fixtureVerify, kernelGenesis, kernelRows, kernelStep, leanGenesis, leanRows, LEDGER, named, oracle, ORACLE_BIN, programConfig, reducerRows, refusal, stepPayload,
  type Row, type Scenario,
} from './ledger-fixtures.js'
import { byteOrderMark, generated, refusedGeneses, vectors } from './ledger-scenarios.js'

/**
 * Three-way parity on ledger transitions: the Lean oracle (formal/lean/Oracle/Main.lean), the kernel
 * with the reference CRL evaluator and with the pinned wasm interpreter, and the production reducer,
 * in Node and bundled in Chronolog's QuickJS sandbox on a hostless page log. They get the same bytes
 * and agree on outcome, code, stage, statement fuel, effects and the tables root after every step.
 */
const crypto = new URL('./fixture-crypto.mjs', import.meta.url)
const VECTORS = vectors()
/** Generated scenarios, a few to a test: a worker that computes for a minute without a pause fails its run. */
const BATCHES = 10, SEEDS = 4, STEPS = 25

const known = new WeakMap<Scenario, Row[]>()
/** The kernel's rows with the reference evaluator, computed once for each scenario. */
function reference(s: Scenario): Row[] {
  let rows = known.get(s)
  if (!rows) known.set(s, rows = kernelRows(s))
  return rows
}

function sameEverywhere(s: Scenario) {
  expect(named(s, kernelRows(s, 'wasm'))).toEqual(named(s, reference(s)))
  const rows = named(s, reference(s).map(({ code, root }) => ({ code, root })))
  for (const predicates of ['reference', 'wasm'] as const) expect(named(s, reducerRows(s, predicates)), predicates).toEqual(rows)
  return reference(s)
}
function sameInLean(scenarios: readonly Scenario[]) {
  const lean = leanRows(scenarios)
  expect(lean).toHaveLength(scenarios.length)
  scenarios.forEach((s, i) => expect(named(s, lean[i]!)).toEqual(named(s, reference(s).map(asLean))))
}

// These tests compute without a pause; vitest's worker answers its host only when the event loop turns
afterEach(() => new Promise<void>(done => { setImmediate(done) }))

describe('transition parity: Lean oracle, kernel (reference and wasm CRL), reducer (Node and QuickJS)', () => {
  it('runs the fixture signature double identically in the bundle module and the kernel verifier', async () => {
    const { verifyMLDSA65 } = await import(crypto.href) as { verifyMLDSA65(pk: string, message: Uint8Array, sig: string): boolean }
    const digest = sha256(utf8('digest')), sig = fixtureSign(alice.publicKey, digest)
    for (const [pk, message, s, expected] of [
      [alice.publicKey, digest, sig, true], [bob.publicKey, digest, sig, false],
      [alice.publicKey, sha256(utf8('other')), sig, false], [alice.publicKey, digest.slice(1), sig, false],
      [alice.publicKey, digest, Uint8Array.from(sig, (b, i) => i === 40 ? 1 : b), false],
    ] as const) {
      expect(verifyMLDSA65(toHex(pk), message, toHex(s))).toBe(expected)
      expect(fixtureVerify(pk, message, s)).toBe(expected)
    }
  })

  it.each(VECTORS.map(s => [s.name, s] as const))('decides as written, in every engine: %s', (_name, s) => {
    expect(named(s, sameEverywhere(s).map(({ code }) => ({ code })))).toEqual(named(s, s.steps.map(x => ({ code: x.expected }))))
    sameInLean([s])
  }, 60_000)

  it('takes a byte order mark as a character, but for TypeScript until Chronolog 0.4.0', () => {
    const s = byteOrderMark()
    expect(reference(s).map(r => r.code)).toEqual(['codec:invalid_cbor@0'])
    expect(leanRows([s])[0]!.map(r => r.code)).toEqual(['accepted'])
  })

  it('takes a genesis of 16 MiB and no more', () => {
    // Made here from this description: nothing in it, and a name as long as fits
    const none = array([]), of = (n: number) => array([bytes(LEDGER.logId), text('a'.repeat(n)), none, none, none, none])
    const n = MAX_CBOR_BYTES - (encodeLedgerCbor(of(1 << 20)).length - (1 << 20)), largest = encodeLedgerCbor(of(n))
    expect([largest.length, toHex(sha256(largest))]).toEqual([MAX_CBOR_BYTES, '53beaaf6091666f559d805dff5507f04647be1adf1d27a48430b9239cf198ccf'])
    expect(oracle(['genesis'], [largest])).toEqual([{ code: 'accepted', root: EMPTY_TABLES_ROOT.slice(-64) }])
    // One byte more, which the encoder here does not make: a longer name, with its length in the four bytes before it
    expect(() => encodeLedgerCbor(of(n + 1))).toThrow('byte cap')
    const over = new Uint8Array(largest.length + 1).fill(97), at = largest.length - 4 - n
    over.set(largest.subarray(0, at))
    over.set(largest.subarray(-4), over.length - 4)
    new DataView(over.buffer).setUint32(at - 4, n + 1)
    expect(toHex(sha256(over))).toBe('c0c9706d294d547be55e10e87e00d628edb2254c9ef78dfc16cab4aab2faaa1d')
    expect(() => decodeLedgerCbor(over)).toThrow('byte cap')
    const says = (ask: () => unknown) => { try { return ask() } catch (e) { return JSON.parse((e as { stdout: string }).stdout) as unknown } }
    expect(says(() => native('genesis', [over]))).toEqual({ error: 'oracle:request' })
    expect(says(() => execFileSync(ORACLE_BIN, ['genesis'], { input: toHex(over), stdio: 'pipe', encoding: 'utf8' }))).toEqual({ error: 'codec:byte_limit' })
  }, 120_000)

  it('has a vector for every refusal the kernel can give', () => {
    const sources = ['kernel', 'accounts', 'capabilities', 'conservation', 'imports', 'view', 'rules'].map(f =>
      readFileSync(new URL(`../packages/ledger-program/src/${f}.ts`, import.meta.url), 'utf8')).join('\n')
    const codes = new Set([...sources.matchAll(/'([a-z]+:[a-z0-9_]+)'/g)].map(m => m[1]!))
    const covered = new Set(VECTORS.flatMap(s => s.steps.map(x => x.expected!.split('@')[0]!)))
    // Only a ledger that checks another's step asks whether an import is so; its own transitions never do (`packages/kit/src/checked.test.ts`)
    covered.add('import:not_so')
    const without = [...codes].filter(c => !covered.has(c)).sort()
    expect(without).toEqual([])
  })

  it('starts a ledger alike in Lean and the kernel, and refuses the same geneses', () => {
    const geneses = [...new Set(VECTORS.map(s => s.genesis))], refused = refusedGeneses()
    const lean = leanGenesis([...geneses, ...refused.map(([, , g]) => g)])
    geneses.forEach((g, i) => {
      expect(kernelGenesis(g).code).toBe('accepted')
      expect(lean[i]).toEqual(kernelGenesis(g))
    })
    refused.forEach(([name, code, g], i) => {
      expect({ name, ...kernelGenesis(g) }).toEqual({ name, code })
      expect({ name, ...lean[geneses.length + i]! }).toEqual({ name, code })
    })
  })

  describe('generated transitions', () => {
    const codes: string[] = []
    it.each(Array.from({ length: BATCHES }, (_, i) => i))('are decided alike in every engine: batch %i', batch => {
      const scenarios = Array.from({ length: SEEDS }, (_, i) => generated(batch * SEEDS + i, STEPS))
      codes.push(...scenarios.flatMap(sameEverywhere).map(r => r.code))
      sameInLean(scenarios)
    }, 60_000)
    it('are accepted in good part, and refused in many ways', () => {
      expect(codes).toHaveLength(BATCHES * SEEDS * STEPS)
      expect(codes.filter(c => c === 'accepted').length).toBeGreaterThan(codes.length / 3)
      expect(new Set(codes).size).toBeGreaterThan(20)
    })
  })

  describe('the bundled reducer in Chronolog\'s QuickJS sandbox', () => {
    let program: Uint8Array
    beforeAll(async () => { program = utf8(await bundleLedgerReducer({ cryptoModule: fileURLToPath(crypto) })) }, 60_000)

    /** The entries a replica must agree on whatever Chronolog's fact ids and effect ids are. */
    function entries(state: LedgerStateJson, tables: LedgerTablesBackend) {
      const all = tables.range(state.tables, ''), ledger = new LedgerState(LEDGER.logId, LEDGER.domainId, state, tables)
      return {
        intentions: all.filter(e => e.key.startsWith('intentions/')).map(e => ledger.intentions.get(e.key.slice('intentions/'.length))!)
          .map(({ topic, payload }) => JSON.stringify([topic, payload])).sort(),
        tables: all.filter(e => !e.key.startsWith('intentions/')).map(({ key, value }) => {
          if (!key.startsWith('consumed/')) return [key, value]
          const { factId: _factId, ...marker } = decodeConsumedMarker(fromHex(value))
          return [key, marker]
        }),
      }
    }
    /**
     * Author what the scenario accepts on a page log and simulate what it refuses. Returns how many of each.
     * `submit` simulates a transition first only when it consumes an object, to release the effects that
     * writes. Every other accepted transition is simulated here too, which must find none.
     */
    async function onPageLog(s: Scenario) {
      const clock = { t: 100 }, owner = createLogIdentity(), ran = { accepted: 0, refused: 0, unsimulated: [] as string[] }
      const { genesis, facts } = createLedgerLog({ creator: owner, createdAtMs: clock.t, finality: { signers: { roles: ['owner'] }, slackMs: 1000, intervalMs: 0 } })
      const ledger = await openLedger({ genesis, identity: owner, now: () => clock.t, content: { program, interpreter: binary } })
      await ledger.session.ingestPeerFacts('authority', facts)
      // The scenario's log id and domain, as Lean runs it, though the page log's own differ. A replica
      // refuses such a binding (runtime/src/ledger-session.test.ts covers that), so this one is told not to look
      vi.spyOn(ledger, 'registrationRefusal').mockReturnValue(null)
      const { format: _format, crl: _crl, ...config } = programConfig(s.binding, 'wasm')
      await ledger.bind({ ...LEDGER, ...s.genesis }, { config: ledger.config(config) })
      let state = s.start()
      const want = reference(s)
      for (const [i, step] of s.steps.entries()) {
        const at = `${s.name}: ${i} ${step.name}`, { code } = want[i]!, authorTimeMs = Number(step.time)
        if (!step.onLog) {
          if (code === 'accepted') throw new Error(at + ': the scenario goes on where a page log cannot')
          continue
        }
        clock.t = authorTimeMs
        if (code === 'accepted') {
          const { body } = decodeTransitionIntent(step.intent)
          if (!body.consumedInputs.length) {
            const { outcomes, topicStates } = await ledger.session.simulateCommand({ domain: ledger.domain, commandId: 'step-' + i, authorTimeMs,
              parts: [{ topic: 'ledger', command: 'transition', input: stepPayload(step) }] } as never)
            expect(outcomes[0]!.status, at).toBe('accepted')
            const effects = (s: LedgerStateJson) => [...ledger.tables(s).intentions.keys()].sort()
            expect(effects(topicStates.ledger as unknown as LedgerStateJson), at).toEqual(effects(await ledger.read()))
            ran.unsimulated.push(...new Set(body.redeemersByTarget.map(r => r.target.kind)))
          }
          const r = await ledger.submit({ intent: decodeTransitionIntent(step.intent), keys: step.keys, statements: step.statements.map(x => decodeSignedStatement(x)),
            imports: step.imports.map(x => decodeLedgerImport(x.bytes)) },
            { commandId: 'step-' + i, authorTimeMs })
          expect(at + ': ' + (r.detail ?? r.outcome)).toBe(at + ': accepted')
          const { result } = kernelStep(state, step)
          if (!result.ok) throw new Error(at)
          state = result.state
          expect(r.effects).toHaveLength(result.effects.length)
          expect(entries(await ledger.read(), ledger.tables(await ledger.read()).backend), at).toEqual(entries(state.toJson(), defaultTablesBackend()))
          ran.accepted++
        } else {
          const { outcomes: [o] } = await ledger.session.simulateCommand({ domain: ledger.domain, commandId: 'step-' + i, authorTimeMs,
            parts: [{ topic: 'ledger', command: 'transition', input: stepPayload(step) }] } as never)
          const [, refused, detail] = /^(.*?)(?:: (stage \d))?$/.exec(o?.reason ?? String(o?.status))!
          expect(at + ': ' + refusal(refused!, detail)).toBe(at + ': ' + code)
          ran.refused++
        }
      }
      return ran
    }
    it.each(['syntax, bytes', 'syntax', 'signatures', 'references', 'open to programs', 'capabilities', 'conservation', 'accounts', 'allowances', 'guarded value and accounts', 'accounts of objects', 'granted by objects', 'handed on by an object', 'imports', 'imports that prove nothing', 'imports, by who acts on them', 'a supply its predicate decides', 'predicates',
      'escrow, settled together', 'escrow of units', 'acts'])('%s', async name => {
      const s = VECTORS.find(x => x.name === name)!
      const ran = await onPageLog(s)
      expect(ran.accepted + ran.refused).toBe(s.steps.filter(x => x.onLog).length)
      if (name !== 'syntax, bytes') expect(ran.accepted).toBeGreaterThan(0)
      ran.unsimulated.forEach(kind => unsimulated.add(kind))
    }, 240_000)
    const unsimulated = new Set<string>()
    it.each([0, 1, 2, 3])('generated %i', async seed => {
      const s = generated(seed, STEPS), ran = await onPageLog(s)
      expect(ran.accepted + ran.refused).toBe(s.steps.filter(x => x.onLog).length)
      ran.unsimulated.forEach(kind => unsimulated.add(kind))
    }, 240_000)
    it('ran predicates of every other kind in transitions that consume nothing', () => {
      expect([...unsimulated].sort()).toEqual(['grant', 'output', 'resourceDelta', 'revocation', 'withdrawal'])
    })
  })

  it('measures what the escrow predicates cost a page-log fact in wasm', async () => {
    const cas = new ContentAddressedStore({ store: new MemoryBytesStore() }), hash = await cas.put(binary, [], 'public'), sandbox = new WasmSandbox()
    const { ledger, p, deal, lock } = escrowLedger(), measured: Record<string, number> = {}
    async function measure(name: string, { program, view, redeemer, limit }: Invocation) {
      const fuel = new FuelMeter(1e9), request = toHex(encodeCrlRequest(program, view, redeemer, limit))
      const call = () => sandbox.invokeJson(hash, 'eval_crl_json', request, { cas, readPartition: 'any', writePartition: 'public', readOnly: false,
        maxMemoryBytes: 256 << 20, fuel, onMissingCas: (h: string) => { throw new Error('missing CAS ' + h) } })
      // A large module compiles off the call, which then runs again (`PendingWasmCompileError`)
      let out: unknown
      try { out = call() } catch (error) {
        const pending = error as { code?: string; compile?: () => Promise<void> }
        if (pending.code !== 'PENDING_WASM_COMPILE') throw error
        await pending.compile!()
        out = call()
      }
      // The metered call answers what the reference evaluator answers
      expect(out).toBe(nodeInvokeJson('', 'eval_crl_json', request))
      expect(evalProgram(program, view, redeemer, limit).ok, name).toBe(true)
      measured[name] = fuel.usage().wasmOps
    }
    await measure('Lock', invocations(ledger, lock)[0]!)
    const [box] = ledger.apply(lock)
    await measure('Release', invocations(ledger, p.settle(box!, deal, 'Release'))[0]!)
    ledger.now = 500n
    await measure('Refund', invocations(ledger, p.settle(box!, deal, 'Refund'))[0]!)
    console.info('escrow predicate wasm instructions:', JSON.stringify(measured))
    // Deterministic under the pinned interpreter. Chronolog charges a fuel per 10,000 instructions, so
    // a predicate takes a few hundred of the ledger domain's `factFuel`.
    expect(measured).toEqual({ Lock: 1_945_284, Release: 1_809_549, Refund: 1_802_586 })
    for (const n of Object.values(measured)) expect(n / 10_000).toBeLessThan(LEDGER_FACT_FUEL / 1000)
  })
})
