import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { bundleLedgerReducer } from './bundle.js'
import { CRL_ARENA_EXHAUSTED, crlViaInvokeJson, encodeCrlRequest } from './crl-call.js'
import { } from '@chronolog-ledger/core'
import { createLedgerReducer, LEDGER_PROGRAM_FORMAT, readConfig, readSources, type LedgerProgramConfig } from './reducer.js'
import { emptyState, LedgerState, type EffectIntention } from './state.js'
import './index.js'

const binary = new Uint8Array(readFileSync(new URL('../../../crates/crl-interpreter/target/wasm32-unknown-unknown/release/crl_interpreter.wasm', import.meta.url)))
/** `chronolog:wasm` invokeJson on a fresh instance, as Chronolog calls it (unmetered here). */
function nodeInvokeJson(_ref: string, exportName: string, input: unknown): unknown {
  const abi = new WebAssembly.Instance(new WebAssembly.Module(binary)).exports as unknown as
    { memory: WebAssembly.Memory; alloc(n: number): number } & Record<string, (p: number, n: number) => bigint>
  const data = new TextEncoder().encode(JSON.stringify(input))
  const ptr = abi.alloc(data.length)
  new Uint8Array(abi.memory.buffer, ptr, data.length).set(data)
  const out = abi[exportName]!(ptr, data.length)
  return JSON.parse(new TextDecoder().decode(new Uint8Array(abi.memory.buffer, Number(out >> 32n), Number(out & 0xffffffffn))))
}
const config: LedgerProgramConfig = {
  format: LEDGER_PROGRAM_FORMAT, crl: 'cas:sha256-' + '00'.repeat(32), predicates: 'wasm', logId: '01'.repeat(32), domainId: 'ledger', programs: 'genesis',
  authorityCutMs: '1', maxFuel: '120000', revokedPrincipals: [], roles: [], sources: [],
}
const reducer = createLedgerReducer({ verifySignature: () => true, invokeJson: nodeInvokeJson })
const ctx = { config, effectId: (slot: string) => slot, can: () => false }
const tx = (payload: unknown, intent = 'transition') => ({ intent, payload, factId: '11'.repeat(32), authorTimestampMs: 200 })

describe('ledger reducer', () => {
  it('refuses an unknown command and an undecodable payload, and crashes on an invalid signed config', () => {
    expect(reducer.reduce(emptyState(), tx({}, 'mint'), ctx)).toEqual({ ok: false, code: 'ledger:unknown_command', detail: 'mint' })
    expect(reducer.reduce(emptyState(), tx({ intent: 'zz', keys: [] }), ctx)).toEqual({ ok: false, code: 'codec:invalid_cbor' })
    expect(reducer.reduce(emptyState(), tx({ intent: 'a0', keys: [] }), ctx)).toEqual({ ok: false, code: 'codec:invalid_cbor' })
    expect(() => reducer.reduce(emptyState(), tx({}), { ...ctx, config: { ...config, predicates: 'native' } })).toThrow('config:invalid')
    expect(() => reducer.reduce(emptyState(), tx({}), { ...ctx, config: { ...config, maxFuel: '-1' } })).toThrow('config:decimal')
  })

  it('takes only sources that name another ledger and a committee, each once', () => {
    const source = { logId: '02'.repeat(32), domainId: 'ledger', committee: '03'.repeat(32) }, check = (...sources: unknown[]) => () => readConfig({ ...config, sources })
    // A ledger may be named with two committees, while one takes over from the other
    expect(check(source, { ...source, domainId: 'other' }, { ...source, committee: '04'.repeat(32) })).not.toThrow()
    expect(readSources([source])).toEqual([{ logId: new Uint8Array(32).fill(2), domainId: 'ledger', committeeConfigHash: new Uint8Array(32).fill(3) }])
    for (const bad of [[source, source], [{ ...source, logId: config.logId }], [{ ...source, committee: [] }], [{ ...source, committee: 'ab' }], [null]])
      expect(check(...bad)).toThrow('config:invalid')
    const { sources: _, ...without } = config
    expect(() => readConfig(without)).toThrow('config:invalid')
  })

  it('takes roles by name, sorted and each once', () => {
    for (const roles of [[], ['administrator', 'escrow.arbiter', 'writer']]) expect(readConfig({ ...config, roles }).roles).toEqual(roles)
    for (const roles of [undefined, ['writer', 'agent'], ['writer', 'writer'], ['Writer'], [''], ['x'.repeat(65)], [['01'.repeat(32), 'writer']], Array.from({ length: 17 }, (_, i) => 'r' + String.fromCharCode(97 + i))])
      expect(() => readConfig({ ...config, roles })).toThrow('config:invalid')
  })

  it('takes for checkable only what others can run by its config alone', () => {
    const checkable = { holders: [['05'.repeat(32), 'administrator']], home: { logId: '02'.repeat(32), domainId: 'ledger' } }
    const check = (more: object) => () => readConfig({ ...config, checkable, ...more })
    expect(check({ maxFuel: '4000000' })).not.toThrow()
    // The log's authority is nobody a vault's ledger could ask for a role
    for (const bad of [{ roles: ['administrator'] }, { maxFuel: '4000001' }, { checkable: null }, { checkable: { holders: [] } }, { checkable: { ...checkable, holders: [['05', 'administrator']] } }, { checkable: { ...checkable, holders: [['05'.repeat(32), 'Agent']] } }])
      expect(check(bad)).toThrow('config:invalid')
  })

  it('answers the effects program its intention and nothing for an unknown id', () => {
    const written: EffectIntention = { id: 'ab'.repeat(32), topic: 'ledger.consumed', payload: { version: '0', outputs: [{ units: [] }] } }
    const ledger = new LedgerState(new Uint8Array(32), 'ledger')
    ledger.intentions.set(written.id, written)
    const state = ledger.toJson()
    expect(reducer.query(state, { query: 'intention', arguments: { effectId: 'ab'.repeat(32) } })).toEqual(written)
    expect(reducer.query(state, { query: 'intention', arguments: { effectId: 'cd'.repeat(32) } })).toBeNull()
    expect(() => reducer.query(state, { query: 'intention', arguments: { effectId: 'x' } })).toThrow('query:argument')
  })

  it('maps an interpreter trap to the charged arena refusal and rethrows any other failure', () => {
    const trap = crlViaInvokeJson(() => { throw new Error('RuntimeError: unreachable') }, config.crl)
    expect(trap.evalRequest(new Uint8Array([0xa0]), 77n)).toEqual({ ok: false, code: CRL_ARENA_EXHAUSTED, fuelUsed: 77n })
    const fuel = crlViaInvokeJson(() => { throw new Error('vm:fuel_exhausted') }, config.crl)
    expect(() => fuel.evalRequest(new Uint8Array([0xa0]), 77n)).toThrow('vm:fuel_exhausted')
    // A malformed request reaches the interpreter and comes back as its canonical refusal, unmetered
    expect(crlViaInvokeJson(nodeInvokeJson, config.crl).evalRequest(new Uint8Array([0xa0]), 5n)).toEqual({ ok: false, code: 'type:mismatch', fuelUsed: 0n })
    expect(encodeCrlRequest).toBeTypeOf('function')
  })

  it('builds the same module twice, whose top level evaluates no kernel code', async () => {
    const [x, y] = await Promise.all([bundleLedgerReducer(), bundleLedgerReducer()])
    expect(x).toBe(y)
    expect(x).toMatch(/^\/\/ chronolog-ledger reducer/)
    const imports = [...x.matchAll(/^import .* from ["']([^"']+)["'];?$/gm)].map(m => m[1])
    expect(imports.sort()).toEqual(['chronolog:cas', 'chronolog:crypto', 'chronolog:prolly', 'chronolog:wasm'])
  }, 30_000)
})
