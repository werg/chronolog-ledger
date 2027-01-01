import { describe, expect, it } from 'vitest'
import { balanceKey, DEFAULT_NOTICE_MS, encodeBalance, onceId, RulesToBook, sha256, stateKey, toHex, topic, toPathSteps, treeRowPath, utf8, type ProgramChange, type RowKey, type ShownPart } from '@chronolog-ledger/core'
import { bookInput, contentOf, drawUp, signDrawn, type LedgerTerms } from '@chronolog-ledger/kit'
import { program } from '@chronolog-ledger/kit/testing'
import { bookOfRules, LedgerState, needsOf, ProgramRow, rulesOf, type Outcome } from '@chronolog-ledger/ledger-program/world'
import { alice, answer, bob, by, coin, configOf, encode, fixed, give, has, HOME, LEDGER, obedient, oracle, rowsOf, Scenario, shownRows, SIGNERS, tell, type Plan } from './ledger-fixtures.js'
import { runs } from './runner.js'

/**
 * Which program a contract has, no contract says and neither do the stock rules (Spec 04 §6). The money book knows the word all the same, for a ledger whose members bind rules that change
 * programs. So here it stands below rules that hand down whatever a test likes (`crates/rules/writer`), and the book and Chronolog's runner have to hold them to what they may.
 */
const CHEST = fixed(41), SHELF = fixed(42), NONE = new Uint8Array(), MINUTE = 60_000n, OTHER = program('claims')
const usd = coin(alice, 'usd'), start = new Scenario('changes', { assets: [usd], standing: [{ at: CHEST, program: obedient.id }, { at: SHELF, program: obedient.id }], accounts: [has(alice, usd, 100n), has(CHEST, usd, 9n)] })
const book = bookOfRules(rulesOf(LEDGER, configOf(start.binding))), terms: LedgerTerms = { ...LEDGER, maxFuel: start.binding.maxFuel, book }

/** A money book below rules that say anything. */
class Below {
  state = LedgerState.from(rulesOf(LEDGER, configOf(start.binding)), start.rows())
  now = 1_000n
  private count = 0
  /** `named`: the accounts whose program the entry says that it changes. `changes`: what the rules hand down for them. `declares`: programs that the entry brings. */
  run(plan: Plan, { changes = [], named = [], declares = [], given }: { changes?: readonly ProgramChange[]; named?: readonly Uint8Array[]; declares?: readonly Uint8Array[]; given?: Uint8Array } = {}): Outcome {
    const id = onceId(null, sha256(utf8('change ' + ++this.count)).slice(4)), drawn = drawUp(terms, { ...plan, once: { id } }, below => needsOf(LEDGER, below), alice.principalId), { signatures } = signDrawn(terms, drawn, SIGNERS)
    const says = given ?? RulesToBook.encode({ changes: [...changes], signatures: [...signatures], checkFreezes: [] })
    const came = this.state.runBook(book, { input: bookInput(drawn, named), given: says, id: sha256(id), atMs: this.now, content: [...contentOf(terms, drawn), ...declares] })
    if (!came.ok) expect(toHex(came.state.root), 'what is refused leaves nothing behind').toBe(toHex(this.state.root))
    this.state = came.state
    return came
  }
  code(...of: Parameters<Below['run']>): string { return this.run(...of).code }
  row(account: Uint8Array): ProgramRow { return ProgramRow.decode(this.state.rows.find(([at, table]) => at === topic('state', account) && table === 'program')![3]) }
}
type ProgramRow = ReturnType<typeof ProgramRow.decode>
const at = (account: Uint8Array) => topic('state', account), nothing: Plan = by(alice)
const next = (account: Uint8Array, fromMs: bigint, more: Partial<Extract<ProgramChange, { kind: 'next' }>> = {}): ProgramChange => ({ kind: 'next', topic: at(account), fromMs, program: null, config: null, notice: null, stops: null, ...more })
const pays = (from = CHEST): Plan => ({ gives: [give(tell(from), usd, 1n, bob)] })

describe('a money book below rules that hand down changes', () => {
  it('passes on none for a topic that the entry does not name, or that is no contract', () => {
    const b = new Below(), late = b.now + 2n * DEFAULT_NOTICE_MS, invalid = 'program:invalid_change'
    expect(b.code(nothing, { changes: [next(CHEST, late)] })).toBe(invalid)
    expect(b.code(nothing, { changes: [next(CHEST, late)], named: [SHELF] })).toBe(invalid)
    expect(b.code(nothing, { changes: [{ kind: 'stays', topic: topic('account', alice.principalId) }], named: [CHEST] })).toBe(invalid)
    expect(b.code(nothing, { changes: [{ kind: 'stays', topic: '' }], named: [CHEST] })).toBe(invalid)
    // Naming one is no change
    expect([b.code(nothing, { named: [CHEST] }), b.row(CHEST).program]).toEqual(['accepted', obedient.id])
  })

  it('has none come sooner than its contract was promised', () => {
    const b = new Below(), stops = { stops: true }, go = (fromMs: bigint) => b.code(nothing, { changes: [next(CHEST, fromMs, stops)], named: [CHEST] })
    expect(go(b.now + DEFAULT_NOTICE_MS - 1n)).toBe('program:early')
    // The promise itself can be made longer and never shorter
    const promise = (notice: bigint) => b.code(nothing, { changes: [{ kind: 'notice', topic: at(CHEST), notice }], named: [CHEST] })
    expect([promise(DEFAULT_NOTICE_MS - 1n), promise(2n * DEFAULT_NOTICE_MS)]).toEqual(['program:early', 'accepted'])
    expect(b.row(CHEST).notice).toBe(2n * DEFAULT_NOTICE_MS)
  })

  it('has a contract asked until the change takes hold, and no longer', () => {
    const b = new Below(), from = b.now + DEFAULT_NOTICE_MS
    expect(b.code(nothing, { changes: [next(CHEST, from, { stops: true })], named: [CHEST] })).toBe('accepted')
    expect(b.code(pays())).toBe('accepted')
    b.now = from - 1n
    expect(b.code(pays())).toBe('accepted')
    b.now = from
    expect([b.code(pays()), b.code({ asks: [tell(SHELF)] })]).toEqual(['program:other', 'accepted'])
  })

  it('lets rules take a change back before that', () => {
    const b = new Below(), from = b.now + DEFAULT_NOTICE_MS
    expect(b.code(nothing, { changes: [next(CHEST, from, { stops: true })], named: [CHEST] })).toBe('accepted')
    expect(b.code(nothing, { changes: [{ kind: 'stays', topic: at(CHEST) }], named: [CHEST] })).toBe('accepted')
    b.now = from + MINUTE
    expect(b.code(pays())).toBe('accepted')
  })

  it('gives a contract no program that is not there, or that does not say that it follows', () => {
    const b = new Below(), from = b.now + DEFAULT_NOTICE_MS, go = (declares: readonly Uint8Array[]) => b.code(nothing, { changes: [next(CHEST, from, { program: OTHER.id })], named: [CHEST], declares: [obedient.id, ...declares] })
    expect([go([]), go([OTHER.id])]).toEqual(['program:none', 'program:follows'])
  })

  it('does nothing on the word of rules that make no sense', () => {
    const b = new Below(), before = toHex(b.state.root)
    for (const given of [NONE, encode([]), encode({ changes: [] })]) expect(b.code(pays(), { given })).toBe('intent:malformed_inputs')
    // Nor may they pass off a signature that is not there: the book looks at each itself
    expect(b.code({ gives: [give(alice, usd, 1n, bob)] }, { given: RulesToBook.encode({ changes: [], signatures: [null], checkFreezes: [] }) })).toBe('auth:not_signed')
    expect(toHex(b.state.root)).toBe(before)
  })
})

it('leaves every contract the program it began with, whatever it answers and whatever a stock ledger is told', () => {
  const s = new Scenario('programs', start.genesis)
  s.run('it says yes', { asks: [tell(CHEST, {}, { keeps: [[utf8('program'), encode(1)]] })] })
  s.run('it drops all that it has and says no from then on', { asks: [tell(CHEST, {}, { keeps: [[utf8('program'), null]] })] })
  s.run('no more', { asks: [tell(CHEST, {}, { input: answer({ no: 3 }) })] }, 'no:3@4')
  for (const { came } of runs(s)) for (const account of [CHEST, SHELF]) {
    const row = came.state.rows.find(([name, table]) => name === topic('state', account) && table === 'program')!
    expect(ProgramRow.decode(row[3])).toEqual({ program: obedient.id, config: NONE, notice: DEFAULT_NOTICE_MS })
  }
})

it('takes from home what a contract there has in its state, and nothing else, where others check a ledger', () => {
  // Whoever is shown a step at home asks its own state whether that is so, and finds a contract's rows alone (`watch`)
  const s = new Scenario('shown by home', start.genesis), { source: _, ...home } = HOME, part = (key: RowKey, value: Uint8Array | null): ShownPart =>
    ({ of: { kind: 'log', ...home }, root: fixed(7), throughMs: 1_000n, rows: [{ path: toPathSteps(treeRowPath(home.domainId, key)), value, taken: null }] })
  const refused = 'import:not_checkable@1', name = utf8('name')
  s.run('a balance', { ...nothing, shown: [part(balanceKey(alice.principalId, usd.resourceId), encodeBalance(5n))] })
  s.run('that a contract has nothing there', { ...nothing, shown: [part(stateKey(CHEST, name), null)] })
  s.run('what it has', { ...nothing, shown: [part(stateKey(CHEST, name), encode(1))] })
  s.run('any row of another log', { ...nothing, shown: [shownRows(1, 8)] })
  const there = part(stateKey(CHEST, name), encode(1)), [row] = there.rows
  s.run('another log beside it', { ...nothing, shown: [there, shownRows(1, 8)] })
  s.run('another log, and no row', { ...nothing, shown: [shownRows(0, 0)] })
  s.run('home, and no row', { ...nothing, shown: [{ ...there, rows: [] }] })
  s.run('on nobody\'s word', { ...nothing, shown: [{ ...there, of: { kind: 'none' }, throughMs: null }] })
  s.run('a domain of its own log that is called as home\'s', { ...nothing, shown: [{ ...there, of: { kind: 'self', domainId: home.domainId } }] })
  s.run('who took it', { ...nothing, shown: [{ ...there, rows: [{ ...row!, taken: toPathSteps(['taker']) }] }] })
  const codes = (checkable: boolean) => { const [rows] = rowsOf(oracle('run', [s.request(s.steps, checkable)])); return rows!.map(r => r.code) }
  const checked = s.steps.map(({ name }) => name === 'what it has' ? 'accepted' : refused)
  expect([codes(false), codes(true)]).toEqual([s.steps.map(() => 'accepted'), checked])
  expect(runs(s, true).map(r => r.came.code)).toEqual(checked.map(code => code.split('@')[0]))
})
