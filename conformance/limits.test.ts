import { expect, it } from 'vitest'
import { BATCH_LIMITS } from '@chronolog/peer-session'
import { BookInput, codec, Payload, statementType, toCbor, type SignedStatement } from '@chronolog-ledger/core'
import { signStatement } from '@chronolog-ledger/kit'
import { answer, by, coin, fixed, give, has, leanRows, LEDGER, named, obedient, repeated, Scenario, SIGNERS, tell, times, type Keeps, type Plan } from './ledger-fixtures.js'
import { inRunner } from './runner.js'

/**
 * The largest entry there can be (Spec 03 §2.2). Chronolog's runner hands down 1 MiB from the book to all contracts and takes 64 KiB from each. The book says no to a deal that would need
 * more, by a bound that follows from the entry's bytes (`can_be_told`). So here everything is as large as its form allows, and what the contracts are brought fills the rest to the byte.
 */
const MOST = 960 * 1024, READ = 18_700, MAX_VALUE = 18 * 1024, SHELF = fixed(42), DEEP = BigInt(Math.floor(BATCH_LIMITS.maxGuard / 10_000))
const key = (n: number) => Uint8Array.from({ length: 64 }, (_, i) => i ? 7 : n), value = repeated(MAX_VALUE, 9), kept = repeated(4096, 9)
const note = (n: number): SignedStatement => signStatement(LEDGER, statementType('chronolog-ledger/conformance/large/v1'), codec.value, toCbor(repeated(4_000, n)), SIGNERS)

const COINS = times(8, i => coin(SIGNERS[0]!, 'coin ' + i))
/** Seven contracts begin, which is as many as can be told so much with the fuel that one entry may have in Chronolog. Each reads three rows of the largest kind and keeps three 4 KiB rows, beside as many gives as there may be. `more`: how much one of them is brought. */
function largest(more: number): Plan {
  const keeps: Keeps = times(3, i => [key(i), kept] as const), long = repeated(3_400, 1)
  return {
    ...by(...SIGNERS),
    definitions: times(8, i => coin(SIGNERS[i % 4]!, 'x'.repeat(40) + i).definition),
    gives: times(32, i => give(SIGNERS[i % 4]!, COINS[i >> 2]!, 1n, SIGNERS[i % 4]!)),
    statements: times(16, note),
    asks: times(7, i => tell(null, {}, {
      reads: times(3, j => ({ at: SHELF, key: key(3 * i + j) })), brings: i ? null : repeated(more, 3),
      input: () => answer({}, [...keeps, [key(9), long]]),
    })),
  }
}
const genesis = {
  assets: COINS, standing: [{ at: SHELF, program: obedient.id, state: times(64, i => [key(i), value] as const) }],
  accounts: SIGNERS.flatMap(who => COINS.map(of => has(who, of, 100n))),
}
/** How much of that the book counts beside what is brought. */
const counts = (s: Scenario) => BookInput.decode(Payload.decode(s.steps[0]!.payload).book.input).deal.asks.reduce((n, x) => n + READ * x.reads.length, Payload.decode(s.steps[0]!.payload).book.input.length)

it('gives every contract all that the largest entry has for it, and says no to a byte more', () => {
  const make = (more: number, code: string) => { const s = new Scenario('the largest entry', genesis, { maxFuel: DEEP, bookMaxFuel: DEEP }); s.run(`with ${more} bytes for one of them`, largest(more), code); return s }
  const first = 70_000, room = first + MOST - counts(make(first, 'accepted')), full = make(room, 'accepted'), over = make(room + 1, 'bounds:exceeded@1')
  expect(counts(full)).toBe(MOST)
  for (const s of [full, over]) {
    expect(named(s, leanRows([s])[0]!.map(({ code }) => ({ code })))).toEqual(named(s, s.steps.map(x => ({ code: x.expected }))))
    expect(inRunner(s)[0]!.came.code).toBe(s.steps[0]!.expected!.split('@')[0])
  }
}, 240_000)

it('writes a state row of 18 KiB and refuses a byte more', () => {
  const chest = fixed(43), s = new Scenario('the largest state row', { ...genesis, standing: [{ at: chest, program: obedient.id }] }, { maxFuel: DEEP, bookMaxFuel: DEEP })
  s.run('18,433 bytes', { asks: [tell(chest, {}, { keeps: [[key(0), MAX_VALUE + 1]] })] }, 'no:2@4')
  s.run('18,432 bytes', { asks: [tell(chest, {}, { keeps: [[key(0), MAX_VALUE]] })] }, 'accepted')
  expect(s.said(chest, key(0))?.length).toBe(MAX_VALUE)
  expect(named(s, leanRows([s])[0]!.map(({ code }) => ({ code })))).toEqual(named(s, s.steps.map(x => ({ code: x.expected }))))
  expect(inRunner(s).map(r => r.came.code)).toEqual(['no:2', 'accepted'])
}, 60_000)

it('hears the longest answer that a contract can give', () => {
  const chest = fixed(41), s = new Scenario('the longest answer', { ...genesis, standing: [{ at: chest, program: obedient.id }], accounts: COINS.map(of => has(chest, of, 100n)) }, { maxFuel: DEEP, bookMaxFuel: DEEP })
  s.run('32 gives', { gives: times(32, i => give(tell(chest), COINS[i % 8]!, 1n, fixed(i % 16))) }, 'accepted')
  expect(inRunner(s)[0]!.came.code).toBe('accepted')
}, 60_000)
