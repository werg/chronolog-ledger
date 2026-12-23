import { expect, it } from 'vitest'
import {
  array, bytes, committeeConfigHash, decodeFinding, decodeLedgerCbor, encodeEvidence, encodeFinding, encodeLedgerCbor, encodeTransaction, fromHex, sha256, toCbor, toHex, transactionHash,
  type CborVal,
} from '@chronolog-ledger/core'
import { findingHolds, LedgerState, type RulesHost, type ShownFinding } from '@chronolog-ledger/ledger-program'
import { alice, committee, lie, mallory, members, trading, usd } from '../packages/kit/src/checked-world.js'
import { reference, TEST_HOST } from '../packages/kit/src/testing.js'
import { native } from './rust-oracle.js'

/**
 * What a ledger finds itself about another (Spec 07 §3), judged by the kernel and by the rules in Rust: every
 * kind of finding as an honest member shows it, and each with every single value in it or in its evidence
 * changed. Rust gets the other ledger's states whole, each under the hash of the witness that stands for it, so
 * the bound on what a step may read is not compared here (`runByRules`).
 */
const CRL = new Uint8Array(32)
const rowsOf = (s: LedgerState) => array([...s.backend.range(s.fork().tablesRoot(), '')].map(({ key, value }) => array([toCbor(key), bytes(fromHex(value))])))

/** `value` with each of its values changed in turn, in ways that keep it CBOR. */
function* changed(value: CborVal): Generator<CborVal> {
  switch (value.tag) {
    case 'uint': yield { tag: 'uint', value: value.value + 1n }; if (value.value > 0n) yield { tag: 'uint', value: value.value - 1n }; break
    case 'bytes': {
      if (value.value.length) yield bytes(value.value.map((b, i) => i === value.value.length >> 1 ? b ^ 1 : b))
      yield bytes(Uint8Array.from([...value.value, 0]))
      break
    }
    case 'text': yield { tag: 'text', value: value.value + 'x' }; break
    case 'bool': yield { tag: 'bool', value: !value.value }; break
    case 'null': yield { tag: 'uint', value: 0n }; break
    case 'array': {
      const { items } = value
      if (items.length) yield array(items.slice(1))
      for (const [i, item] of items.entries()) for (const x of changed(item)) yield array(items.map((y, j) => j === i ? x : y))
      break
    }
    case 'map': {
      for (const [i, [k, v]] of value.entries.entries()) {
        yield { tag: 'map', entries: value.entries.filter((_, j) => j !== i) }
        yield { tag: 'map', entries: value.entries.map((e, j) => j === i ? [k, { tag: 'null' }] : e) }
        for (const x of changed(v)) yield { tag: 'map', entries: value.entries.map((e, j) => j === i ? [k, x] : e) }
      }
    }
  }
}

it('judges findings alike in the kernel and in Rust, as they are shown and with anything in them changed', async () => {
  const { w } = await trading(), claim = w.claim(), home = w.home.state
  const t = w.away.transaction(w.bridge.exit({ from: mallory.principalId, to: mallory.principalId, amount: 5n })), could = w.away.transaction(w.bridge.exit({ from: alice.principalId, to: alice.principalId, amount: 5n }))
  const signed = await w.signed(claim.to, claim.throughMs), own = w.history
  const { claim: lied, shown } = await lie(w)
  const carried = (transaction: Uint8Array): ShownFinding => ({ finding: { kind: 'carried', input: transactionHash(transaction) }, evidence: { kind: 'carried', transaction } })
  const bounded = { ...t, intent: { ...t.intent, body: { ...t.intent.body, declaredBounds: { ...t.intent.body.declaredBounds, validUntilMs: 9n ** 17n } } } }
  const account = await w.home.export({ kind: 'account', principalId: alice.principalId, resourceId: usd.resourceId, balance: w.has(alice) }, committee, members)
  const cases: [string, ShownFinding, boolean][] = [
    ['the first step', own.showStep(claim, 0), true], ['the second step', own.showStep(claim, 1), true], ['all steps', own.showData(claim), true],
    ['a refusal', own.showRefused(claim, t), true], ['a refusal of what the ledger takes', own.showRefused(claim, could), false],
    ['a refusal of what carries a row nobody can check', own.showRefused(claim, { ...could, imports: [account] }), true],
    ['a transaction', carried(encodeTransaction(t)), true], ['a transaction with a window', carried(encodeTransaction(bounded)), false],
    ['a signed state', { finding: { kind: 'signed', log: w.terms.away.logId, domain: w.terms.away.domainIdHash, committee: committeeConfigHash(committee), root: claim.to, throughMs: claim.throughMs },
      evidence: { kind: 'signed', certified: signed } }, true],
    ['the steps of a lie', { finding: { kind: 'data', claim: lied }, evidence: { kind: 'data', steps: shown } }, true],
    ['a true step for a false one', { finding: { kind: 'step', claim: lied, index: 0n }, evidence: { ...own.showStep(claim, 1).evidence, input: shown[0]!.input, after: lied.to, path: [], before: null } as ShownFinding['evidence'] }, false],
  ]
  const here = rowsOf(home), states = own.states.map(rowsOf)
  const seen = { true: 0, false: 0 }
  for (const [name, { finding, evidence }, expected] of cases) {
    const good = new Set<string>(), host: RulesHost = { interpreter: crl => toHex(crl) === toHex(CRL) ? reference : null, verifySignature(key, message, signature) {
      const ok = TEST_HOST.verifySignature(key, message, signature)
      if (ok) good.add(toHex(sha256(Uint8Array.from([...key, ...message, ...signature]))))
      return ok
    } }
    const f = encodeFinding(finding), e = encodeEvidence(evidence), judge = findingHolds(host), witness = 'witness' in evidence ? evidence.witness : new Uint8Array()
    const pairs = [[f, e], ...[...changed(decodeLedgerCbor(f))].map(x => [encodeLedgerCbor(x), e]), ...[...changed(decodeLedgerCbor(e))].map(x => [f, encodeLedgerCbor(x)])] as [Uint8Array, Uint8Array][]
    const kernel = pairs.map(([f, e]) => judge(f, e, home)), signatures = array([...good].map(h => bytes(fromHex(h))))
    const rust = native('finding', pairs.map(([f, e]) => encodeLedgerCbor(array([bytes(home.logId), toCbor(home.domainId), here, bytes(CRL),
      array(states.map(s => array([bytes(sha256(witness)), s]))), signatures, bytes(f), bytes(e)])))).map(x => JSON.parse(x) as boolean)
    expect(kernel[0], name).toBe(expected)
    pairs.forEach(([f], i) => { if (rust[i] !== kernel[i]) throw new Error(`${name}, ${i} of ${pairs.length}: ${kernel[i]} in the kernel, ${rust[i]} in Rust, ${JSON.stringify(decodeFinding(f).kind)}`) })
    for (const k of kernel) seen[`${k}`]++
  }
  console.info('findings judged', JSON.stringify(seen))
  expect(seen.false).toBeGreaterThan(300)
  expect(seen.true).toBeGreaterThan(cases.length)
}, 240_000)
