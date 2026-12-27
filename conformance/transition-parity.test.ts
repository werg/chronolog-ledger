import { execFileSync } from 'node:child_process'
import { readdirSync, readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { array, bytes, decodeLedgerCbor, encodeGenesis, encodeLedgerCbor, MAX_CBOR_BYTES, text, toHex } from '@chronolog-ledger/core'
import { badTransactions } from './bad-transactions.js'
import { alice, encode, leanRows, LEDGER, named, oracle, ORACLE_BIN, type Scenario } from './ledger-fixtures.js'
import { fees, generatedFees } from './fee-scenarios.js'
import { generated, vectors } from './ledger-scenarios.js'
import { generatedDeals, rowVectors } from './row-scenarios.js'
import { native } from './rust-oracle.js'
import { turn } from './turn.js'

/**
 * The rules twice: the model in Lean (formal/lean/Oracle/Main.lean) and the program's in Rust. `leanRows` gives both the same bytes, and they have to
 * agree on outcome, code, stage, what it counted and the root of the topics after every step. The module that replicas run is compared with the
 * same Rust built for this machine in `rust-parity.test.ts`.
 */
const VECTORS = [...vectors(), ...rowVectors(), ...fees()]
/** Generated scenarios, a few to a test: a worker that computes for a minute without a pause fails its run. */
const BATCHES = 10, SEEDS = 4, STEPS = 25

/** Whether both decide as is written beside each step, where something is. */
const decide = (scenarios: readonly Scenario[]) => {
  const rows = leanRows(scenarios)
  expect(rows).toHaveLength(scenarios.length)
  scenarios.forEach((s, i) => {
    expect(named(s, rows[i]!.map(({ code }, j) => ({ code: s.steps[j]!.expected === null ? null : code })))).toEqual(named(s, s.steps.map(x => ({ code: x.expected }))))
    // What is refused leaves nothing behind, but for what it paid
    rows[i]!.forEach((row, j) => { if (row.code !== 'accepted' && (!s.binding.fees || /@[01]$/u.test(row.code))) expect(row.root, `${s.name}: ${j}`).toBe(rows[i]![j - 1]?.root ?? row.root) })
  })
  return rows.flat()
}

describe('the rules in Lean and in Rust', () => {
  it.each(VECTORS.map(s => [s.name, s] as const))('decide as written: %s', (_, s) => { decide([s]) }, 60_000)
  it('decide alike what no wallet would send', async () => {
    const all = badTransactions()
    for (let i = 0; i < all.length; i += 16) { decide(all.slice(i, i + 16)); await turn() }
  }, 240_000)

  it('take a request of 16 MiB and no more', () => {
    // Made here from this description: a genesis with one program of nothing but zeros, and as long as fits
    const zeros = (n: number) => encodeLedgerCbor(array([bytes(LEDGER.logId), text(LEDGER.domainId), bytes(alice.principalId), bytes(encodeGenesis({ programs: [new Uint8Array(n)] }))]))
    const n = MAX_CBOR_BYTES - (zeros(1 << 20).length - (1 << 20)), largest = zeros(n)
    expect(largest.length).toBe(MAX_CBOR_BYTES)
    expect(oracle(['genesis'], [largest])).toEqual([{ code: 'program:invalid' }])
    // One byte more, which the encoder here does not make: a zero more in the program, and the length before it and before the genesis one higher
    expect(() => zeros(n + 1)).toThrow('byte cap')
    const program = largest.length - encode('resources').length - 1 - n, over = new Uint8Array(largest.length + 1), lengths = new DataView(over.buffer)
    over.set(largest.subarray(0, program))
    over.set(largest.subarray(program), program + 1)
    lengths.setUint32(program - 4, n + 1)
    const genesis = largest.length - encodeGenesis({ programs: [new Uint8Array(n)] }).length
    lengths.setUint32(genesis - 4, largest.length - genesis + 1)
    expect(() => decodeLedgerCbor(over)).toThrow('byte cap')
    const says = (ask: () => unknown) => { try { return ask() } catch (e) { return JSON.parse((e as { stdout: string }).stdout) as unknown } }
    expect(says(() => native('genesis', [over]))).toEqual({ error: 'oracle:request' })
    expect(says(() => execFileSync(ORACLE_BIN, ['genesis'], { input: toHex(over), stdio: 'pipe', encoding: 'utf8' }))).toEqual({ error: 'codec:byte_limit' })
  }, 120_000)

  it('have a vector for every refusal there is', () => {
    const at = new URL('../crates/ledger/src/', import.meta.url), codes = new Set(readdirSync(at).flatMap(f =>
      [...readFileSync(new URL(f, at), 'utf8').matchAll(/"([a-z]+:[a-z0-9_]+)"/g)].map(m => m[1]!)))
    const covered = new Set(VECTORS.flatMap(s => s.steps.map(x => x.expected!.split('@')[0]!)))
    // Those of a genesis (`genesis.test.ts`), of a ledger that shows its steps or is shown another's (`packages/kit/src/watch.test.ts`)
    for (const elsewhere of ['genesis:malformed', 'thing:malformed', 'account:malformed', 'import:not_so', 'import:not_checkable', 'finding:too_large', 'finding:other_rules', 'bounds:not_checkable']) covered.add(elsewhere)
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

  describe('over generated entries that pay', () => {
    const codes: string[] = []
    it.each(Array.from({ length: BATCHES }, (_, i) => i))('decide alike: batch %i', batch => {
      codes.push(...decide(Array.from({ length: SEEDS }, (_, i) => generatedFees(batch * SEEDS + i, STEPS))).map(r => r.code))
    }, 60_000)
    it('take what is due, and refuse for every reason', () => {
      const seen = (code: string) => codes.filter(c => c === code).length
      expect(seen('accepted')).toBeGreaterThan(codes.length / 5)
      for (const code of ['fee:above_most@1', 'fee:not_covered@1', 'fee:not_a_member@1', 'fee:other_number@1', 'fee:right_not_shown@1', 'fee:not_by_author@1', 'row:too_little@5']) expect(seen(code), code).toBeGreaterThan(5)
    })
  })

  describe('over generated transitions', () => {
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
