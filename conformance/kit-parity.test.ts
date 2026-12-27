import { globSync, readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { afterAll, afterEach, expect } from 'vitest'
import { encodeLedgerCbor, Payload, toCbor, toHex } from '@chronolog-ledger/core'
import { startRows, suite, TestLedger } from '@chronolog-ledger/kit/testing'
import { verifyBy, type LedgerState, type Row as StateRow } from '@chronolog-ledger/ledger-program/world'
import { fixtureSigner, fixtureVerify, oracle, rowsOf } from './ledger-fixtures.js'
import { alike } from './rust-oracle.js'
import { turn } from './turn.js'

/**
 * The kit's own tests once more, and those of the examples that run on a ledger in memory, with signatures that every engine here can check, and all that their ledgers run told again: to the rules built for this machine,
 * which have to come to what the module did, to the model in Lean, and message by message. So whatever the kit can do, and is tested for, is compared, and there is no second list of it.
 */
interface Told { readonly name: string; readonly rows: readonly StateRow[]; readonly ledger: TestLedger; steps: readonly unknown[]; came: readonly object[]; followed: boolean }
/** What led to each state, for as long as the test that made it runs. A refused step leaves its state, and belongs to it. */
let past = new WeakMap<LedgerState, Told>(), all: Told[] = []
const names = new Map<string, number>()
suite.signer = name => fixtureSigner(names.get(name) ?? (names.set(name, 20 + names.size), 19 + names.size))
verifyBy(fixtureVerify)
suite.ran = (ledger, { transaction, id, atMs, author, shown }, evidence, r) => {
  const { ref: { maxFuel }, programs, admission, state } = ledger, before = past.get(state) ?? (state === ledger.start.state ? { name: expect.getState().currentTestName ?? '', rows: startRows(ledger.start.from), ledger, steps: [], came: [], followed: false } : null)
  // One that a test put together, which nothing leads to; and what only a member who follows both ledgers can tell
  if (!before || r.code === 'import:not_so') return
  if (!past.has(state)) { past.set(state, before); all.push(before) }
  const steps = [...before.steps, [Payload.encode({ pays: null, transaction, evidence }), atMs, id, author ?? null, programs === 'open', maxFuel, shown ?? [], ...(admission ? [admission] : [])]], came = [...before.came, { code: r.code, fuel: r.fuel, root: toHex(r.state.root) }]
  if (!r.ok) { Object.assign(before, { steps, came, followed: false }); return }
  const after: Told = { ...before, steps, came, followed: false }
  before.followed = true
  past.set(r.state, after)
  all.push(after)
}
const root = fileURLToPath(new URL('..', import.meta.url)), tests = globSync(['packages/kit/src/*.test.ts', 'examples/*/*.test.ts'], { cwd: root }).sort().filter(path => /new (TestLedger|World)\(/.test(readFileSync(root + path, 'utf8')))
expect(tests.length).toBeGreaterThan(6)
for (const path of tests) await import(root + path)

const request = ({ ledger, rows, steps }: Told) => encodeLedgerCbor(toCbor([ledger.ref.logId, ledger.ref.domainId, ledger.history !== null, rows, steps]))
let count = 0
afterEach(async () => {
  const told = all.filter(t => !t.followed)
  all = []
  past = new WeakMap()
  const inLean = told.length ? rowsOf(oracle(['run'], told.map(request))) : []
  for (const [i, t] of told.entries()) {
    expect(inLean[i]!.map(r => ({ ...r, code: r.code.split('@')[0] })), t.name).toEqual(t.came)
    alike(request(t))
    count += t.steps.length
    await turn()
  }
}, 120_000)
afterAll(() => { expect(count).toBeGreaterThan(300) })
