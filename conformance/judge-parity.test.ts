import { expect, it } from 'vitest'
import {
  array, bytes, Carried, carriedHash, decodeLedgerCbor, encodeLedgerCbor, Evidence, MAX_CBOR_BYTES, RulesToBook, stateKey, type CborVal,
} from '@chronolog-ledger/core'
import { carried, contentOf, enterClaims, leaveClaims, request, type Asks } from '@chronolog-ledger/kit'
import { History, type LedgerState } from '@chronolog-ledger/ledger-program/world'
import { inKey } from '../packages/kit/src/bridge.js'
import { B, DAY, name, World } from '../packages/kit/src/watch.fixture.js'
import { turn } from './turn.js'

/**
 * What the contract that watches another ledger takes for an answer (Spec 07 §3, `crates/contracts/watch`), as a replica runs it: each kind holds as an honest member shows it, and not
 * once any single value in it is another. Whoever's bond hangs on an answer has nothing else to go by. The model in Lean doesn't run what is shown, so nothing here is compared with it.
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
const items = (v: CborVal): readonly CborVal[] => v.tag === 'array' ? v.items : []
const NOT_FOUND = 'no:12'
/** Whether home takes this for an answer to the question. `like`: an answer that names the same programs and signers. */
function answers(w: World, post: number, question: number, like: Evidence, evidence: Uint8Array): boolean {
  const plan = w.answer(post, question, like), code = w.code({ ...plan, asks: plan.asks!.map(a => ({ ...a, brings: evidence })) })
  if (code !== 'accepted') expect(code).toMatch(/^no:(12|1)$/)
  return code === 'accepted'
}
/** Bob would take that much out over there. Asked for at home, so that whoever says what is so there has to say what became of it. */
function wish(w: World, amount: bigint) {
  const entry = w.away.sign(leaveClaims(w.claims, w.b, { name: name(2), from: B, to: B, amount })), what = carried(entry)
  w.home.apply({ ...request(w.watch, what), signers: [B] })
  return { what, wants: { kind: 'omitted', input: carriedHash(what) } as Asks }
}
/** What the money book there makes of it in that state, as evidence, also where it takes it. */
function shownOf(w: World, at: LedgerState, { what }: ReturnType<typeof wish>, atMs: bigint): Extract<Evidence, { kind: 'refused' }> {
  const { input, signatures, content } = Carried.decode(what), { shows } = at.runBook(w.history.book, { input, given: RulesToBook.encode({ changes: [], signatures, checkFreezes: [] }), id: carriedHash(what), atMs, content }, true)
  return { kind: 'refused', bookOf: w.history.book, above: shows!.above, carried: what, witness: shows!.witness }
}

it('takes what an honest member shows, and nothing that is one value away from it', async () => {
  const w = new World(), much = wish(w, 500n)
  w.wait(DAY)
  w.home.apply(w.post(1))
  const { claim } = w.posted(1), all = [w.step(1, 0n), w.step(1, 1n), w.step(1, claim.count - 1n)], refused = w.history.showRefused(claim, much.what)!
  const cases: [string, Asks, Evidence][] = [
    ['the first step', { kind: 'step', index: 0n }, all[0]!], ['a step that was shown something of home', { kind: 'step', index: 1n }, all[1]!], ['the last step', { kind: 'step', index: claim.count - 1n }, all[2]!],
    ['a refusal', much.wants, refused], ['all steps', { kind: 'data' }, w.history.showData(claim)],
  ]
  for (const [i, [, wants]] of cases.entries()) w.home.apply(w.ask(1, i + 1, wants))
  const also: string[] = []
  let tried = 0
  for (const [i, [name, , evidence]] of cases.entries()) {
    const e = Evidence.encode(evidence)
    expect(answers(w, 1, i + 1, evidence, e), name).toBe(true)
    for (const [at, x] of changed(decodeLedgerCbor(e, MAX_CBOR_BYTES))) {
      if (answers(w, 1, i + 1, evidence, encodeLedgerCbor(x, MAX_CBOR_BYTES))) also.push(name + at)
      if (++tried % 50 === 0) await turn()
    }
    // Nor is it an answer to another question
    for (const [j, [other]] of cases.entries()) if (j !== i) expect(answers(w, 1, j + 1, evidence, e), `${name} for ${other}`).toBe(false)
  }
  expect(also).toEqual([])
  expect(tried).toBeGreaterThan(300)
}, 240_000)

it('finds no step that went by something of home which isn\'t so there', () => {
  const w = new World()
  w.home.apply(w.post(1))
  w.wait(3n * DAY)
  w.home.apply(w.stand(1))
  // Over there they all say that home had let in as much again under another name
  const key = (n: number) => stateKey(w.vault.at, inKey(name(n))), false_ = w.home.state.with([...key(5), w.home.state.said(w.vault.at, inKey(name(1)))!])
  const enters = (state: LedgerState) => {
    const history = new History(w.away.rules, w.away.state, () => state), entry = w.away.sign(enterClaims(w.claims, w.b, name(5), B, w.home.show([key(5)], { as: 'home', state })))
    const did = history.add({ payload: entry.payload, shown: entry.shown, id: name(77), atMs: w.away.now, author: w.away.signers[0]!.principalId, content: contentOf(w.away.ref, entry) })
    expect(did.ok, did.code).toBe(true)
    const claim = history.claim(0, 1, w.w.tip.throughMs, w.away.now)
    return { claim, evidence: history.showStep(claim, 0) }
  }
  const { claim, evidence } = enters(false_)
  w.home.apply(w.post(2, claim))
  w.home.apply(w.ask(2, 1, { kind: 'step', index: 0n }))
  expect(w.code(w.answer(2, 1, evidence))).toBe(NOT_FOUND)
  // It is only that: where home did let it in, the same step is one
  w.home.state = w.home.state.with([...key(5), w.home.state.said(w.vault.at, inKey(name(1)))!])
  expect(w.code(w.answer(2, 1, evidence))).toBe('accepted')
})

it('takes no valid deal for a refused one, whatever is left out of the evidence or comes from elsewhere', async () => {
  const w = new World(), it = wish(w, 5n)
  w.wait(DAY)
  w.home.apply(w.post(1))
  w.home.apply(w.ask(1, 1, it.wants))
  const at = w.posted(1).claim.throughMs, evidence = shownOf(w, w.history.state, it, at), start = shownOf(w, w.history.states[0]!, it, at), other = new World()
  other.leaves(3, 7n)
  const elsewhere = shownOf(other, other.history.state, it, at), refuses = (e: Evidence) => answers(w, 1, 1, evidence, Evidence.encode(e))
  // The ledger takes it now, and did not before the deposit came: that is another state
  expect([w.history.showRefused(w.posted(1).claim, it.what), refuses(evidence), refuses(start)]).toEqual([null, false, false])
  const { above, witness } = evidence, rows = items(decodeLedgerCbor(witness, MAX_CBOR_BYTES)), without = <T>(xs: readonly T[], i: number): T[] => xs.filter((_, j) => j !== i)
  expect(rows.length).toBe(above.topics.length)
  // Of each topic its witness, or null where nothing was, and the long rows that were read
  const given = (all: CborVal[]) => encodeLedgerCbor(array(all), MAX_CBOR_BYTES), put = (row: CborVal, x: CborVal): CborVal => array([x, ...items(row).slice(1)])
  const kinds: Record<string, Evidence[]> = {
    // As if the deal did not name it, or as if it were empty
    'a topic is left out': above.topics.flatMap((topic, i) => [
      { ...evidence, above: { ...above, topics: without(above.topics, i) }, witness: given(without(rows, i)) }, { ...evidence, above: { ...above, topics: without(above.topics, i) } }, { ...evidence, witness: given(without(rows, i)) },
      { ...evidence, above: { ...above, topics: above.topics.map((x, j) => i === j ? { ...topic, root: topic.root && null } : x) }, witness: given(rows.map((x, j) => i === j ? put(x, { tag: 'null' }) : x)) }]),
    'rows are left out': [...rows.flatMap((x, i) => {
      const [w] = items(x)
      return w?.tag !== 'bytes' ? [] : [null, bytes(new Uint8Array()), ...Array.from({ length: Math.min(w.value.length, 60) }, (_, n) => bytes(w.value.subarray(0, Math.floor(n * w.value.length / 60))))].map(less => ({ ...evidence, witness: given(rows.map((y, j) => i === j ? put(y, less ?? { tag: 'null' }) : y)) }))
    }), ...Array.from({ length: 40 }, (_, n) => ({ ...evidence, above: { ...above, witness: above.witness.subarray(0, Math.floor(n * above.witness.length / 40)) } }))],
    'it is of an earlier state': [start, { ...evidence, above: start.above }, { ...evidence, witness: start.witness }, { ...evidence, above: { ...above, topics: start.above.topics }, witness: start.witness }],
    'it is of another ledger': [elsewhere, { ...evidence, above: elsewhere.above }, { ...evidence, witness: elsewhere.witness }, { ...evidence, bookOf: { ...evidence.bookOf, logId: name(9) } }],
    // The book can't ask a contract that the entry didn't declare, and says no
    'a program is left out': [[], [name(9)], [w.history.book.program]].map(content => ({ ...evidence, carried: Carried.encode({ ...Carried.decode(it.what), content }) })),
    'its signatures are others': [{ ...evidence, carried: Carried.encode({ ...Carried.decode(it.what), signatures: [new Uint8Array(3309)] }) }],
  }
  for (const [name, all] of Object.entries(kinds)) {
    expect(all.length, name).toBeGreaterThan(0)
    expect(all.filter(refuses).length, name).toBe(0)
    await turn()
  }
}, 240_000)
