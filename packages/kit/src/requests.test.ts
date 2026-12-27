import { balanceKey, decodeBalance, fromHex, markKey, onceId, sha256, toHex, topic, treeRowPath, utf8, type Path, type RowKey } from '@chronolog-ledger/core'
import { execFileSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { describe, expect, it } from 'vitest'
import { asset, askedPayment, defineAsset, paidBy, paidPath, pay, paymentRequest, type PaymentRequest } from './index.js'
import { TEST_LEDGER, TestLedger, testSigner } from './testing.js'

const alice = testSigner('alice'), bob = testSigner('bob'), a = alice.principalId, b = bob.principalId
function world() {
  const l = new TestLedger([alice, bob]), ku = asset(TEST_LEDGER, a, { name: 'ku', supply: 'fixed' }), minute = Number(l.now / 60_000n)
  l.apply(defineAsset(ku, a, [{ to: a, amount: 100n }]))
  const request = (n: number, amount = 30n): PaymentRequest => ({ body: paymentRequest({ to: b, resourceId: ku.resourceId, amount }), once: toHex(onceId(minute + 14 * 24 * 60, sha256(utf8('request ' + n)).slice(4))) })
  /** What the ledger shows at the request's place. */
  const said = (r: PaymentRequest, from = a) => {
    const key = markKey(topic('account', from), { kind: 'once', onceId: askedPayment(r, from).once!.id! })
    expect(paidPath(l.ref.domainId, r, from)).toEqual(treeRowPath(l.ref.domainId, key))
    return paidBy(l.ref, r, from, l.state.row(key) ?? null)
  }
  return { l, ku, minute, request, said, balances: () => [l.balance(alice, ku), l.balance(bob, ku)] }
}

describe('a payment that a program asks for', () => {
  it('is carried out once, however often it is answered; two equal requests are two payments', () => {
    const { l, request, said, balances } = world(), one = request(1), two = request(2)
    expect(said(one)).toBe('open')
    l.apply(askedPayment(one, a))
    expect(l.outcome(askedPayment(one, a))).toBe('once:done')
    expect([balances(), said(one), said(two)]).toEqual([[70n, 30n], 'paid', 'open'])
    l.apply(askedPayment(two, a))
    expect([balances(), said(two)]).toEqual([[40n, 60n], 'paid'])
  })
  it('is not paid by something else under its id', () => {
    const { l, ku, request, said } = world(), one = request(1), { once } = askedPayment(one, a)
    // Alice pays herself under the request's id
    l.apply({ ...pay({ from: a, to: a, resourceId: ku.resourceId, amount: 30n }), once: once! })
    expect(said(one)).toBe('other')
    expect(l.outcome(askedPayment(one, a))).toBe('once:done')
    // Nor by another, whose account has a mark of its own
    expect(said(one, b)).toBe('open')
  })
  it('refuses what is not exactly one payment', () => {
    const { request } = world(), { body, once } = request(1)
    for (const wrong of [null, 'x', [], {}, { ...body as object, memo: 'for you' }, { ...body as object, amount: 30 }, { ...body as object, amount: '0' }, { ...body as object, amount: '030' }, { ...body as object, amount: '-1' },
      { ...body as object, amount: String(1n << 128n) }, { ...body as object, to: 'bob' }]) expect(() => askedPayment({ body: wrong, once }, a)).toThrow(/^request: /u)
    expect(() => askedPayment({ body, once: once.slice(2) }, a)).toThrow('request: once')
  })
})

/** Runs `chronolog_ledger.py` as a program of an OS does, with these rows of the ledger and these requests, and says what it finds of each request and what each has. */
function inPython(l: TestLedger, asset: Uint8Array, requests: Readonly<Record<string, PaymentRequest & { readonly [more: string]: unknown }>>, people: readonly Uint8Array[]): unknown {
  const program = `
import json, sys, types
given = json.load(sys.stdin)
def name(step):
    return step.hex() if isinstance(step, bytes) else f'{step[0]}:{name(step[1])}' if isinstance(step, list) else str(step)
def row(domain, *path, default=None):
    assert (domain, path[0]) == ('ledger', 'tree')
    return given['rows'].get('/'.join(map(name, path)), default)
os = types.ModuleType('chronolog')
os.shown, os.query, os.topic_write = row, lambda topic, q: given['requests'].get(q['arguments']['id']), lambda *said: wrote.append(said)
sys.modules['chronolog'], wrote = os, []
import chronolog_ledger
bank = chronolog_ledger.Ledger(given['log'])
bank.ask(given['people'][1], given['asset'], 30)
print(json.dumps({'paid': {id: bank.paid(id) for id in given['requests']}, 'has': [bank.balance(who, given['asset']) for who in given['people']], 'wrote': wrote}))`
  const name = (step: Path[number]): string => step instanceof Uint8Array ? toHex(step) : typeof step === 'object' ? `${step[0]}:${name(step[1])}` : String(step)
  const keys: RowKey[] = [...people.map(who => balanceKey(who, asset)), ...Object.values(requests).map(({ once }) => markKey(topic('account', people[0]!), { kind: 'once', onceId: fromHex(once) }))]
  const rows = Object.fromEntries(keys.flatMap(key => {
    const row = l.state.row(key)
    // Chronolog shows an amount as a number, and anything else that a ledger has as its bytes
    return row ? [[treeRowPath(l.ref.domainId, key).map(name).join('/'), key[1] === 'balances' ? Number(decodeBalance(row)) : toHex(row)]] : []
  }))
  return JSON.parse(execFileSync('python3', ['-c', program], { encoding: 'utf8', env: { ...process.env, PYTHONPATH: fileURLToPath(new URL('../python', import.meta.url)), PYTHONDONTWRITEBYTECODE: '1' },
    input: JSON.stringify({ log: toHex(l.ref.logId), asset: toHex(asset), people: people.map(toHex), rows, requests }) }))
}
it('a Python program asks for a payment and finds the same as the kit', () => {
  const { l, ku, request, said } = world(), [one, two, three, no] = [1, 2, 3, 4].map(n => request(n)) as [PaymentRequest, PaymentRequest, PaymentRequest, PaymentRequest]
  const lasting: PaymentRequest = { ...one, once: toHex(onceId(null, sha256(utf8('lasting')).slice(4))) }
  for (const r of [one, lasting]) l.apply(askedPayment(r, a))
  l.apply({ ...pay({ from: a, to: a, resourceId: ku.resourceId, amount: 30n }), once: askedPayment(two, a).once! })
  const sent = (r: PaymentRequest) => ({ ...r, kind: 'ledger.pay', status: 'sent', answer: { note: { from: toHex(a) } } }), all = { one, two, three, lasting }
  expect(Object.values(all).map(r => said(r))).toEqual(['paid', 'other', 'open', 'paid'])
  expect(inPython(l, ku.resourceId, { ...Object.fromEntries(Object.entries(all).map(([n, r]) => [n, sent(r)])), no: { ...no, kind: 'ledger.pay', status: 'declined', answer: { note: null } } }, [a, b])).toEqual({
    paid: { one: 'paid', two: 'other', three: 'open', lasting: 'paid', no: 'declined' }, has: [40, 60],
    wrote: [['requests', 'request', { kind: 'ledger.pay', body: paymentRequest({ to: b, resourceId: ku.resourceId, amount: 30n }) }]],
  })
})
