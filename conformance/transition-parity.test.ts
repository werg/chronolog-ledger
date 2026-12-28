import { execFileSync } from 'node:child_process'
import { readdirSync, readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { array, bytes, decodeLedgerCbor, encodeGenesis, encodeLedgerCbor, MAX_CBOR_BYTES, text, toHex } from '@chronolog-ledger/core'
import { bookRow } from '@chronolog-ledger/ledger-program/world'
import { badTransactions } from './bad-transactions.js'
import { alice, configOf, encode, leanRows, LEDGER, named, oracle, ORACLE_BIN, fixed, Scenario } from './ledger-fixtures.js'
import { generated, vectors } from './ledger-scenarios.js'
import { generatedDeals, rowVectors } from './row-scenarios.js'
import { rust } from './rust-oracle.js'
import { turn } from './turn.js'

/**
 * A ledger twice, its rules, its money book and what its contracts are asked: the model in Lean (formal/lean/Oracle/Main.lean) and the crates in Rust. `leanRows` gives both the same bytes, and
 * they have to agree on outcome, code, stage, what it counts, the topics that it uses and the roots after every step. The modules that replicas run, in the runner that runs them there, are
 * compared with the same crates in `rust-parity.test.ts`.
 */
const VECTORS = [...vectors(), ...rowVectors()]
/** Generated scenarios, a few to a test: a worker that computes for a minute without a pause fails its run. */
const BATCHES = 10, SEEDS = 4, STEPS = 25

/** Whether both decide as is written beside each step, where something is. */
const decide = (scenarios: readonly Scenario[]) => {
  const rows = leanRows(scenarios)
  expect(rows).toHaveLength(scenarios.length)
  scenarios.forEach((s, i) => {
    expect(named(s, rows[i]!.map(({ code }, j) => ({ code: s.steps[j]!.expected === null ? null : code })))).toEqual(named(s, s.steps.map(x => ({ code: x.expected }))))
    // What is refused leaves nothing behind
    rows[i]!.forEach((row, j) => { if (row.code !== 'accepted') expect(row.root, `${s.name}: ${j}`).toBe(rows[i]![j - 1]?.root ?? row.root) })
  })
  return rows.flat()
}

describe('a ledger in Lean and in Rust', () => {
  it.each(VECTORS.map(s => [s.name, s] as const))('decide as written: %s', (_, s) => { decide([s]) }, 60_000)
  it('decide alike what no wallet would send', async () => {
    const all = badTransactions()
    for (let i = 0; i < all.length; i += 16) { decide(all.slice(i, i + 16)); await turn() }
  }, 240_000)

  it('take a request of 16 MiB and no more', () => {
    // A genesis with one thing that keeps nothing but zeros, and as long as fits
    const [, , , row] = bookRow(configOf(new Scenario('any', {}).binding)), keeping = (n: number) => encodeGenesis({ things: [{ program: fixed(1), state: [{ key: Uint8Array.of(1), value: new Uint8Array(n) }] }] })
    const zeros = (n: number) => encodeLedgerCbor(array([bytes(LEDGER.logId), text(LEDGER.domainId), bytes(alice.principalId), bytes(row), bytes(keeping(n))]))
    const n = MAX_CBOR_BYTES - (zeros(1 << 20).length - (1 << 20)), largest = zeros(n)
    expect(largest.length).toBe(MAX_CBOR_BYTES)
    expect(oracle('genesis', [largest])).toEqual([{ code: 'thing:malformed' }])
    // One byte more, which the encoder here does not make: a zero more, and the length before the zeros and before the genesis one higher
    expect(() => zeros(n + 1)).toThrow('byte cap')
    const lengthAt = (size: number) => { const head = Buffer.alloc(5); head[0] = 0x5a; head.writeUInt32BE(size, 1); return Buffer.from(largest.subarray(0, 4096)).indexOf(head) + 1 }
    const value = lengthAt(n), genesis = lengthAt(largest.length - lengthAt(keeping(n).length) - 4), over = new Uint8Array(largest.length + 1), lengths = new DataView(over.buffer)
    over.set(largest.subarray(0, value + 4))
    over.set(largest.subarray(value + 4), value + 5)
    lengths.setUint32(value, n + 1)
    lengths.setUint32(genesis, keeping(n).length + 1)
    expect(() => decodeLedgerCbor(over)).toThrow('byte cap')
    expect(rust('genesis', over)).toBe(null)
    const says = (ask: () => unknown) => { try { return ask() } catch (e) { return JSON.parse((e as { stdout: string }).stdout) as unknown } }
    expect(says(() => execFileSync(ORACLE_BIN, ['genesis'], { input: toHex(over), stdio: 'pipe', encoding: 'utf8' }))).toEqual({ error: 'codec:byte_limit' })
  }, 120_000)

  it('have a vector for every refusal there is', () => {
    const codes = new Set(['book', 'rules'].flatMap(layer => {
      const at = new URL(`../crates/${layer}/src/`, import.meta.url)
      return readdirSync(at).flatMap(f => [...readFileSync(new URL(f, at), 'utf8').matchAll(/"([a-z]+:[a-z0-9_]+)"/g)].map(m => m[1]!))
    }))
    const covered = new Set(VECTORS.flatMap(s => s.steps.map(x => x.expected!.split('@')[0]!)))
    // Those of a genesis (`genesis.test.ts`), of a ledger that others check, and of rules that change programs (both `changes.test.ts`)
    for (const elsewhere of ['genesis:malformed', 'thing:malformed', 'account:malformed', 'import:not_checkable', 'program:invalid_change']) covered.add(elsewhere)
    expect([...codes].filter(c => !covered.has(c)).sort()).toEqual([])
  })

  describe('over generated deals', () => {
    const codes: string[] = []
    it.each(Array.from({ length: BATCHES }, (_, i) => i))('decide alike: batch %i', batch => {
      codes.push(...decide(Array.from({ length: SEEDS }, (_, i) => generatedDeals(batch * SEEDS + i, 40))).map(r => r.code))
    }, 60_000)
    it('accept a good part, and refuse for every reason', () => {
      const seen = (code: string) => codes.filter(c => c.split('@')[0] === code).length
      expect(seen('accepted')).toBeGreaterThan(codes.length / 4)
      for (const code of ['row:not_signed', 'row:not_allowed', 'row:too_little', 'row:underpaid']) expect(seen(code), code).toBeGreaterThan(20)
    })
  })

  describe('over generated entries', () => {
    const codes: string[] = []
    it.each(Array.from({ length: BATCHES }, (_, i) => i))('decide alike: batch %i', batch => {
      codes.push(...decide(Array.from({ length: SEEDS }, (_, i) => generated(batch * SEEDS + i, STEPS))).map(r => r.code))
    }, 60_000)
    it('accept a good part, and refuse in many ways', () => {
      expect(codes).toHaveLength(BATCHES * SEEDS * STEPS)
      expect(codes.filter(c => c === 'accepted').length).toBeGreaterThan(codes.length / 3)
      expect(new Set(codes).size).toBeGreaterThan(20)
    })
  })
})
