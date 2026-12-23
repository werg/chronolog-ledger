import { afterEach, expect, it } from 'vitest'
import {
  array, bytes, committeeConfigHash, decodeLedgerCbor, encodeEvidence, encodeFinding, encodeLedgerCbor, encodeTransaction, FINDING, transactionHash, type CborVal, type SignedStatement,
} from '@chronolog-ledger/core'
import type { ShownFinding } from '@chronolog-ledger/ledger-program/world'
import { TEST_LEDGER } from '@chronolog-ledger/kit/testing'
import { alice, committee, lie, mallory, members, trading, usd } from '../packages/kit/src/checked-world.js'

/**
 * What a ledger finds itself about another (Spec 07 §3), by the program a replica runs: every kind of finding holds as an honest member shows it, and not
 * once any single value in it, or in what shows it, is another. Whoever's bond hangs on a finding has nothing else to go by. The model in Lean doesn't
 * run what is shown yet, so nothing here is compared with it.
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
it('finds what an honest member shows, and nothing else that is one value away from it', async () => {
  const { w } = await trading(), claim = w.claim()
  const t = w.away.transaction(w.bridge.exit({ from: mallory.principalId, to: mallory.principalId, amount: 5n })), could = w.away.transaction(w.bridge.exit({ from: alice.principalId, to: alice.principalId, amount: 5n }))
  const signed = await w.signed(claim.to, claim.throughMs), own = w.history
  const { claim: lied, shown } = await lie(w)
  const carried = (transaction: Uint8Array): ShownFinding => ({ finding: { kind: 'carried', input: transactionHash(transaction) }, evidence: { kind: 'carried', transaction } })
  const bounded = { ...t, intent: { ...t.intent, body: { ...t.intent.body, declaredBounds: { ...t.intent.body.declaredBounds, validUntilMs: 9n ** 17n } } } }
  const account = await w.home.export({ kind: 'account', principalId: alice.principalId, resourceId: usd.resourceId, balance: w.has(alice) }, committee, members)
  const cases: [string, ShownFinding, boolean][] = [
    ['the first step', own.showStep(claim, 0), true], ['the second step', own.showStep(claim, 1), true], ['all steps', own.showData(claim), true],
    ['a refusal', own.showRefused(claim, t), true], ['a refusal of what the ledger takes', own.showRefused(claim, could), false],
    ['a refusal of what brings a row of home that is no object', own.showRefused(claim, { ...could, imports: [account] }), true],
    ['a transaction', carried(encodeTransaction(t)), true], ['a transaction with a window', carried(encodeTransaction(bounded)), false],
    ['a signed state', { finding: { kind: 'signed', log: w.terms.away.logId, domain: w.terms.away.domainIdHash, committee: committeeConfigHash(committee), root: claim.to, throughMs: claim.throughMs },
      evidence: { kind: 'signed', certified: signed } }, true],
    ['the steps of a lie', { finding: { kind: 'data', claim: lied }, evidence: { kind: 'data', steps: shown } }, true],
    ['a true step for a false one', { finding: { kind: 'step', claim: lied, index: 0n }, evidence: { ...own.showStep(claim, 1).evidence, input: shown[0]!.input, after: lied.to, path: [], before: null } as ShownFinding['evidence'] }, false],
  ]
  const holds = (finding: Uint8Array, evidence: Uint8Array): boolean => {
    const says: SignedStatement = { core: { ...TEST_LEDGER, typeId: FINDING, signers: [], payload: finding }, signatures: [] }
    const r = w.home.run(w.home.transaction({ signers: [alice.principalId], statements: [says] }), [evidence])
    if (r.ok) r.state.drop(); else expect(r.code).toMatch(/^(finding:not_found|codec:invalid_cbor)$/)
    return r.ok
  }
  const also: string[] = []
  let tried = 0
  for (const [name, { finding, evidence }, expected] of cases) {
    const f = encodeFinding(finding), e = encodeEvidence(evidence), others = [...[...changed(decodeLedgerCbor(f))].map(([at, x]) => ['finding' + at, encodeLedgerCbor(x), e] as const), ...[...changed(decodeLedgerCbor(e))].map(([at, x]) => ['evidence' + at, f, encodeLedgerCbor(x)] as const)]
    expect(holds(f, e), name).toBe(expected)
    // A topic that isn't there, under another name that isn't there either: as true, and shown where the hashes lie so that one path leads to both
    const missing = evidence.kind === 'refused' ? evidence.above.topics.flatMap((t, i) => t.root ? [] : [`evidence.above.topics[${i}].name`]) : []
    for (const [at, f, e] of others) if (holds(f, e) && !(name === 'a refusal of what brings a row of home that is no object' && missing.includes(at))) also.push(name + ': ' + at)
    tried += others.length
    await new Promise<void>(done => { setImmediate(done) })
  }
  expect(tried).toBeGreaterThan(300)
  // What a finding does not speak of. One of a step says nothing of the others, one of the data nothing of what they come to, a refusal a moment earlier or
  // later is as true, a state that was signed is so whatever row is shown of it, and what home knows not to be so needs no run
  const [first, second, data, moment, not] = [['to', 'toMs', 'fromMs', 'throughMs'], ['from', 'fromMs', 'throughMs'], ['to', 'from', 'toMs', 'rules', 'fromMs', 'throughMs'], ['finding[1].atMs'], 'a refusal of what brings a row of home that is no object']
  expect([...new Set(also)].sort()).toEqual([...first.map(x => 'the first step: finding[1].claim.' + x), ...second.map(x => 'the second step: finding[1].claim.' + x), ...['all steps', 'the steps of a lie'].flatMap(n => data.map(x => `${n}: finding[1].${x}`)),
    ...['a refusal', not].flatMap(n => moment.map(x => `${n}: ${x}`)), ...['above.topics', 'witness'].map(x => `${not}: evidence.${x}`), ...['row.actor', 'row.importId', 'proof'].map(x => 'a signed state: evidence.certified.' + x)].sort())
}, 240_000)

it('takes no valid transaction for a refused one, whatever is left out of the evidence or comes from elsewhere', async () => {
  const { w } = await trading(), claim = w.claim(), t = w.away.transaction(w.bridge.exit({ from: alice.principalId, to: alice.principalId, amount: 5n }))
  type Refusal = Extract<ShownFinding['evidence'], { kind: 'refused' }>
  const of = (c: typeof claim) => { const { finding, evidence } = w.history.showRefused(c, t); return { finding, evidence: evidence as Refusal } }
  const { finding, evidence } = of(claim), start = of({ ...claim, to: claim.from, count: 0n }), other = await trading()
  other.w.away.submit(other.w.away.transaction(other.w.bridge.exit({ from: alice.principalId, to: alice.principalId, amount: 7n })))
  const elsewhere = other.w.history.showRefused(other.w.claim(), t).evidence as Refusal
  const holds = (f: ShownFinding['finding'], e: Refusal) => {
    const says: SignedStatement = { core: { ...TEST_LEDGER, typeId: FINDING, signers: [], payload: encodeFinding(f) }, signatures: [] }
    const r = w.home.run(w.home.transaction({ signers: [alice.principalId], statements: [says] }), [encodeEvidence(e)])
    if (r.ok) r.state.drop(); else expect(r.code).toBe('finding:not_found')
    return r.ok
  }
  // The ledger takes it now, and did not before the deposit came. So what shows it of another state is a refusal, of that state
  expect(holds(finding, evidence)).toBe(false)
  expect(holds(start.finding, start.evidence)).toBe(true)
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
    expect(all.filter(e => holds(finding, e)).length, name).toBe(0)
    await new Promise<void>(done => { setImmediate(done) })
  }
}, 240_000)
