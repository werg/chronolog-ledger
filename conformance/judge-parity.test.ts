import { afterEach, expect, it } from 'vitest'
import {
  array, bytes, committeeConfigHash, decodeLedgerCbor, encodeLedgerCbor, Evidence, Finding, FINDING, Transaction, transactionHash, type CborVal, type SignedStatement,
} from '@chronolog-ledger/core'
import type { Shown } from '@chronolog-ledger/kit'
import { suite, TEST_LEDGER, type TestLedger } from '@chronolog-ledger/kit/testing'
import { verifyBy } from '@chronolog-ledger/ledger-program/world'
import { fixtureSigner, fixtureVerify } from './ledger-fixtures.js'

// Signatures are not what is tried here, and there are thousands
let people = 20
suite.signer = () => fixtureSigner(people++)
verifyBy(fixtureVerify)
const { A, B, homeCommittee, homes, name, old, World } = await import('../packages/kit/src/watch-world.js')
const { leaveClaims } = await import('@chronolog-ledger/kit')

/**
 * What a ledger finds itself about another (Spec 07 §3), by the program a replica runs: every kind of finding holds as an honest member shows it, and not
 * once any single value in it, or in what shows it, is another. Whoever's bond hangs on a finding has nothing else to go by. The model in Lean doesn't
 * run what is shown, so nothing here is compared with it.
 */
/** `value` with each of its values changed in turn, in ways that keep it CBOR. */
function* changed(value: CborVal, at = ''): Generator<readonly [at: string, CborVal]> {
  const as = (x: CborVal) => [at, x] as const
  switch (value.tag) {
    case 'uint': yield as({ tag: 'uint', value: value.value + 1n }); if (value.value > 0n) yield as({ tag: 'uint', value: value.value - 1n }); break
    case 'bytes': {
      if (value.value.length) yield as(bytes(value.value.map((b, i) => i === value.value.length >> 1 ? b ^ 1 : b)))
      yield as(bytes(Uint8Array.from([...value.value, 0])))
      break
    }
    case 'text': yield as({ tag: 'text', value: value.value + 'x' }); break
    case 'bool': yield as({ tag: 'bool', value: !value.value }); break
    case 'null': yield as({ tag: 'uint', value: 0n }); break
    case 'array': {
      const { items } = value
      if (items.length) yield as(array(items.slice(1)))
      for (const [i, item] of items.entries()) for (const [deeper, x] of changed(item, `${at}[${i}]`)) yield [deeper, array(items.map((y, j) => j === i ? x : y))]
      break
    }
    case 'map': for (const [i, [k, v]] of value.entries.entries()) {
      const name = `${at}.${k.tag === 'text' ? k.value : i}`, put = (x: CborVal): CborVal => ({ tag: 'map', entries: value.entries.map((e, j) => j === i ? [k, x] : e) })
      yield [name + ' gone', { tag: 'map', entries: value.entries.filter((_, j) => j !== i) }]
      if (v.tag !== 'null') yield [name + ' null', put({ tag: 'null' })]
      for (const [deeper, x] of changed(v, name)) yield [deeper, put(x)]
    }
  }
}
/** One member of a map in CBOR, if it has it, and the entries with another in its place or, for null, without it. */
function field(map: CborVal | Uint8Array, name: string) {
  const { entries } = (map instanceof Uint8Array ? decodeLedgerCbor(map) : map) as Extract<CborVal, { tag: 'map' }>, is = ([k]: readonly [CborVal, CborVal]) => k.tag === 'text' && k.value === name
  return { value: entries.find(is)?.[1], put: (x: CborVal | null) => entries.flatMap((e): [CborVal, CborVal][] => is(e) ? x ? [[e[0], x]] : [] : [e]) }
}

afterEach(() => new Promise<void>(done => { setImmediate(done) }))
/** Whether home, as it is, finds that. */
function holds(home: TestLedger, finding: Uint8Array, evidence: Uint8Array): boolean {
  const says: SignedStatement = { core: { ...TEST_LEDGER, typeId: FINDING, signers: [], payload: finding }, signatures: [] }
  const { transaction } = home.sign({ signers: [A], statements: [says] }), r = home.run(transaction, [evidence])
  if (r.ok) r.state.drop(); else expect(r.code).toMatch(/^(finding:not_found|codec:invalid_cbor)$/)
  return r.ok
}

it('finds what an honest member shows, and nothing else that is one value away from it', async () => {
  const w = new World(), claim = w.claimed(), own = w.history, wish = (amount: bigint, n = 2) => w.away.request(leaveClaims(w.claims, w.b, { name: name(n), from: B, to: B, amount }))
  const could = wish(5n), t = wish(500n), signed = w.signed(claim.to, claim.throughMs), { claim: lied, steps: shown } = w.lie()
  const carried = (transaction: Transaction): Shown => { const x = Transaction.encode(transaction); return { finding: { kind: 'carried', input: transactionHash(x) }, evidence: { kind: 'carried', transaction: x } } }
  const bounded = { ...t, intent: { ...t.intent, body: { ...t.intent.body, validUntilMs: 9n ** 17n } } }
  // Home's own rows are shown there only as they stand in a thing, and never an account of it
  const held = w.home.export({ kind: 'account', principalId: A, resourceId: w.usd.resourceId, balance: w.has(A) }, homeCommittee, homes)
  const cases: [string, Shown, boolean][] = [
    ['the first step', own.showStep(claim, 0), true], ['the second step', own.showStep(claim, 1), true], ['all steps', own.showData(claim), true],
    ['a refusal', own.showRefused(claim, t), true], ['a refusal of what the ledger takes', own.showRefused(claim, could), false],
    ['a refusal of what brings a row of home that is no state', own.showRefused(claim, { ...could, imports: [held] }), true],
    ['a transaction', carried(t), true], ['a transaction with a window', carried(bounded), false],
    ['a signed state', { finding: { kind: 'signed', logId: w.away.ref.logId, domainId: w.away.ref.domainId, committee: committeeConfigHash(old), root: claim.to, throughMs: claim.throughMs },
      evidence: { kind: 'signed', certified: signed } }, true],
    ['the steps of a lie', { finding: { kind: 'data', claim: lied }, evidence: { kind: 'data', steps: shown } }, true],
    ['a true step for a false one', { finding: { kind: 'step', claim: lied, index: 0n }, evidence: { ...own.showStep(claim, 1).evidence, input: shown[0]!.input, after: lied.to, path: [], before: null } as Shown['evidence'] }, false],
  ]
  const also: string[] = []
  let tried = 0
  for (const [name, { finding, evidence }, expected] of cases) {
    const f = Finding.encode(finding), e = Evidence.encode(evidence), others = [...[...changed(decodeLedgerCbor(f))].map(([at, x]) => ['finding' + at, encodeLedgerCbor(x), e] as const), ...[...changed(decodeLedgerCbor(e))].map(([at, x]) => ['evidence' + at, f, encodeLedgerCbor(x)] as const)]
    expect(holds(w.home, f, e), name).toBe(expected)
    // A topic that isn't there, under another name that isn't there either: as true, and shown where the hashes lie so that one path leads to both
    const missing = evidence.kind === 'refused' ? evidence.above.topics.flatMap((t, i) => t.root ? [] : [`evidence.above.topics[${i}].name`]) : []
    for (const [at, f, e] of others) if (holds(w.home, f, e) && !(name === 'a refusal of what brings a row of home that is no state' && missing.includes(at))) also.push(name + ': ' + at)
    tried += others.length
    await new Promise<void>(done => { setImmediate(done) })
  }
  expect(tried).toBeGreaterThan(300)
  // What a finding does not speak of. One of a step says nothing of the others, nor how many there are unless it is the last, one of the data nothing of what they come to, a
  // refusal a moment earlier or later is as true, and what home knows not to be so needs no run
  const not = 'a refusal of what brings a row of home that is no state', unsaid: Record<string, string[]> = {
    'the first step': ['to', 'toMs', 'fromMs', 'throughMs', 'count'].map(x => 'finding.claim.' + x), 'the second step': ['to', 'toMs', 'from', 'fromMs', 'throughMs', 'count'].map(x => 'finding.claim.' + x),
    'a refusal': ['finding.clockMs'], [not]: ['finding.clockMs', 'evidence.above.topics', 'evidence.witness'],
    ...Object.fromEntries(['all steps', 'the steps of a lie'].map(name => [name, ['to', 'from', 'toMs', 'rules', 'fromMs', 'throughMs'].map(x => 'finding.claim.' + x)])),
  }
  expect([...new Set(also)].sort()).toEqual(Object.entries(unsaid).flatMap(([name, all]) => all.map(x => name + ': ' + x)).sort())
}, 240_000)

it('takes no valid transaction for a refused one, whatever is left out of the evidence or comes from elsewhere', async () => {
  const w = new World(), leaving = (v: typeof w, amount: bigint) => leaveClaims(v.claims, v.b, { name: name(2), from: B, to: B, amount }), claim = w.claimed(), t = w.away.request(leaving(w, 5n))
  type Refusal = Extract<Shown['evidence'], { kind: 'refused' }>
  const of = (c: typeof claim) => { const { finding, evidence } = w.history.showRefused(c, t); return { finding, evidence: evidence as Refusal } }
  const { finding, evidence } = of(claim), start = of({ ...claim, to: claim.from, count: 0n }), other = new World()
  other.away.apply(leaving(other, 7n))
  const elsewhere = other.history.showRefused(other.claimed(), t).evidence as Refusal
  const refuses = (f: Finding, e: Refusal) => holds(w.home, Finding.encode(f), Evidence.encode(e))
  // The ledger takes it now, and did not before the deposit came. So what shows it of another state is a refusal, of that state
  expect(refuses(finding, evidence)).toBe(false)
  expect(refuses(start.finding, start.evidence)).toBe(true)
  const { above, witness } = evidence, { value: parts } = field(witness, 'topics'), rows = parts?.tag === 'array' ? parts.items : [], without = <T>(xs: readonly T[], i: number): T[] => xs.filter((_, j) => j !== i)
  expect(rows.length).toBe(above.topics.length)
  const given = (items: CborVal[]) => encodeLedgerCbor({ tag: 'map', entries: field(witness, 'topics').put(array(items)) }), put = (item: CborVal, name: string, x: CborVal | null): CborVal => ({ tag: 'map', entries: field(item, name).put(x) })
  const kinds: Record<string, Refusal[]> = {
    // As if the transaction did not name it, or as if it were empty
    'a topic is left out': above.topics.flatMap((topic, i) => [
      { ...evidence, above: { ...above, topics: without(above.topics, i) }, witness: given(without(rows, i)) }, { ...evidence, above: { ...above, topics: without(above.topics, i) } }, { ...evidence, witness: given(without(rows, i)) },
      { ...evidence, above: { ...above, topics: above.topics.map((x, j) => i === j ? { ...topic, root: null } : x) }, witness: given(rows.map((x, j) => i === j ? put(x, 'witness', null) : x)) }]),
    'rows are left out': [...rows.flatMap((x, i) => {
      const w = field(x, 'witness').value
      return w?.tag !== 'bytes' ? [] : [null, bytes(new Uint8Array()), ...Array.from({ length: Math.min(w.value.length, 60) }, (_, n) => bytes(w.value.subarray(0, Math.floor(n * w.value.length / 60))))].map(less => ({ ...evidence, witness: given(rows.map((y, j) => i === j ? put(y, 'witness', less) : y)) }))
    }), ...Array.from({ length: 40 }, (_, n) => ({ ...evidence, above: { ...above, witness: above.witness.subarray(0, Math.floor(n * above.witness.length / 40)) } }))],
    'it is of an earlier state': [start.evidence, { ...evidence, above: start.evidence.above }, { ...evidence, witness: start.evidence.witness }, { ...evidence, above: { ...above, topics: start.evidence.above.topics }, witness: start.evidence.witness }],
    'it is of another ledger': [elsewhere, { ...evidence, above: elsewhere.above }, { ...evidence, witness: elsewhere.witness }, { ...evidence, rules: elsewhere.rules.map((b, i) => i === elsewhere.rules.length - 1 ? b ^ 1 : b) }],
  }
  for (const [name, all] of Object.entries(kinds)) {
    expect(all.length, name).toBeGreaterThan(3)
    expect(all.filter(e => refuses(finding, e)).length, name).toBe(0)
    await new Promise<void>(done => { setImmediate(done) })
  }
}, 240_000)
