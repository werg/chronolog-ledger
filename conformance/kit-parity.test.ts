import { globSync, readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { afterAll, afterEach, expect } from 'vitest'
import { BookInput, contentRef, encodeLedgerCbor, Payload, RulesConfig, sha256, statementType, toCbor, toHex } from '@chronolog-ledger/core'
import { told, toldRow, wordsIn, type ContractWords, type Shape } from '@chronolog-ledger/kit'
import { startRows, suite, TestLedger } from '@chronolog-ledger/kit/testing'
import { contract, contracts } from '@chronolog-ledger/ledger-program/rust'
import { bookRow, boundOf, ProgramRow, type LedgerState, type Row as StateRow } from '@chronolog-ledger/ledger-program/world'
import { oracle, rowsOf } from './ledger-fixtures.js'
import { turn } from './turn.js'

/**
 * The kit's own tests once more, and those of the examples that run on a ledger in memory, and all that their ledgers run told again: to the crates on plain rows
 * and to the model in Lean, which have to come to what the modules did in Chronolog's runner. So whatever the kit can do, and is tested for, is compared, and there is no second list of it.
 * Not the fund's: what stands below a contract is the runner's affair alone.
 *
 * And whatever a contract took there, and keeps in its state, reads by what its module says of it (Spec 04 §5.1).
 */
interface Told { readonly name: string; readonly rows: readonly StateRow[]; readonly ledger: TestLedger; steps: readonly unknown[]; came: readonly object[]; followed: boolean }
/** What led to each state, for as long as the test that made it runs. A refused step leaves its state, and belongs to it. */
let past = new WeakMap<LedgerState, Told>(), all: Told[] = []
suite.ran = (ledger, { payload, id, atMs, author, shown, content }, r) => {
  const { rules, state } = ledger, { maxFuel, bookFrom } = RulesConfig.decode(rules.config), before = past.get(state) ?? (state === ledger.start.state ? { name: expect.getState().currentTestName ?? '', rows: startRows(ledger.start.from), ledger, steps: [], came: [], followed: false } : null)
  // One that a test put together, which nothing leads to; and what only a member who follows both ledgers can tell
  if (!before || r.code === 'import:not_so') return
  if (!past.has(state)) { past.set(state, before); all.push(before) }
  const steps = [...before.steps, [payload, author ?? null, atMs, id, maxFuel, bookFrom, shown ?? [], content]], came = [...before.came, { code: r.code, fuel: boundOf(rules, payload).fuel, root: toHex(r.state.root) }]
  if (!r.ok) { Object.assign(before, { steps, came, followed: false }); return }
  readsByItsWords(payload, r.state)
  const after: Told = { ...before, steps, came, followed: false }
  before.followed = true
  past.set(r.state, after)
  all.push(after)
}
/** The words of every contract that there is, by the hash that it goes by. */
const words = new Map(contracts().map(name => [toHex(contentRef(contract(name))), { name, words: wordsIn(contract(name))! }]))
const read = { told: 0, rows: new Set<string>() }
function readsByItsWords(payload: Uint8Array, state: LedgerState): void {
  const { deal, brings, statements } = BookInput.decode(Payload.decode(payload).book.input), fits = (w: ContractWords, name: string, shape: Shape, bytes: Uint8Array) => {
    expect(told(w, shape, bytes), `${name}: ${toHex(bytes)}`).not.toBeNull()
    read.told++
  }
  for (const ask of deal.asks) {
    const { name, words: w } = words.get(toHex(ask.program))!
    if (ask.first) fits(w, name, w.first, ask.first.input)
    if (ask.input) fits(w, name, w.input, ask.input)
  }
  const programs = new Map(state.rows.filter(([at, table]) => table === 'program' && at.startsWith('state/')).map(([at, , , row]) => [at, toHex(ProgramRow.decode(row).program)]))
  for (const [at, table, key, row] of state.rows) {
    const one = table === 'state' ? words.get(programs.get(at)!) : undefined
    if (!one || one.name === 'obedient') continue
    const text = Buffer.from(key).toString('latin1'), known = one.words.rows.filter(r => r.by === '' ? text === r.prefix : text.startsWith(r.prefix))
    expect(known.length, `${one.name} says nothing of ${text}`).toBeGreaterThan(0)
    if (known[0]!.shape.kind !== 'raw') expect(toldRow(one.words, known[0]!.prefix, row), `${one.name} ${text}: ${toHex(row)}`).not.toBeNull()
    read.rows.add(one.name + ' ' + known[0]!.prefix)
  }
  // Each statement by the words of a contract that goes by its kind, and what one is brought by its own
  for (const { core } of statements) for (const { name, words: w } of words.values()) for (const [kind, shape] of w.statements) if (toHex(statementType(kind)) === toHex(core.typeId)) fits(w, name, shape, core.payload)
  for (const ask of deal.asks) if (ask.brings) {
    const { name, words: w } = words.get(toHex(ask.program))!, its = brings.find(b => toHex(sha256(b)) === toHex(ask.brings!))!
    expect(w.brings.some(shape => told(w, shape, its) || its.length > 4096), name).toBe(true)
  }
}
const root = fileURLToPath(new URL('..', import.meta.url)), tests = globSync(['packages/kit/src/*.test.ts', 'examples/*/*.test.ts'], { cwd: root }).sort().filter(path => !path.startsWith('examples/fund/') && /new (TestLedger|World)\(/.test(readFileSync(root + path, 'utf8')))
expect(tests.length).toBeGreaterThan(6)
for (const path of tests) await import(root + path)

const request = ({ ledger, rows, steps }: Told) => encodeLedgerCbor(toCbor([ledger.ref.logId, ledger.ref.domainId, ledger.module, RulesConfig.decode(ledger.rules.config).home, [bookRow(RulesConfig.decode(ledger.rules.config)), ...rows], steps]))
let count = 0
afterEach(async () => {
  const told = all.filter(t => !t.followed)
  all = []
  past = new WeakMap()
  const inLean = told.length ? rowsOf(oracle('run', told.map(request))) : []
  for (const [i, t] of told.entries()) {
    expect(inLean[i]!.map(r => ({ ...r, code: r.code.split('@')[0] })), t.name).toEqual(t.came)
    count += t.steps.length
    await turn()
  }
}, 120_000)
afterAll(() => {
  expect(count).toBeGreaterThan(300)
  expect(read.told).toBeGreaterThan(300)
  expect([...read.rows].length).toBeGreaterThan(40)
})
