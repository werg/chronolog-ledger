import { globSync, readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { afterAll, afterEach, expect } from 'vitest'
import { encodeLedgerCbor, RulesConfig, toCbor, toHex } from '@chronolog-ledger/core'
import { startRows, suite, TestLedger } from '@chronolog-ledger/kit/testing'
import { bookRow, boundOf, type LedgerState, type Row as StateRow } from '@chronolog-ledger/ledger-program/world'
import { oracle, rowsOf } from './ledger-fixtures.js'
import { turn } from './turn.js'

/**
 * The kit's own tests once more, and those of the examples that run on a ledger in memory, and all that their ledgers run told again: to the crates on plain rows
 * and to the model in Lean, which have to come to what the modules did in Chronolog's runner. So whatever the kit can do, and is tested for, is compared, and there is no second list of it.
 * Not the fund's: what stands below a contract is the runner's affair alone.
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
  const after: Told = { ...before, steps, came, followed: false }
  before.followed = true
  past.set(r.state, after)
  all.push(after)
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
afterAll(() => { expect(count).toBeGreaterThan(300) })
