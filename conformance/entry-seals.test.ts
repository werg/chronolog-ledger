import { readFileSync } from 'node:fs'
import { expect, it } from 'vitest'
import { decodeLedgerCbor, expectTag, fromHex, Keys, principalId, sha256, toHex, Transaction, utf8, type EntryWay, type ShownEntry } from '@chronolog-ledger/core'
import { pay } from '@chronolog-ledger/kit'
import { TestLedger, testSigner } from '@chronolog-ledger/kit/testing'
import { enter, entered, stepEntered } from '@chronolog-ledger/ledger-program/world'

/**
 * What a step shows of the entry that brought it, against Chronolog's own vectors (`packages/kernel/vectors/entry-seals-v2.json` at 4645559fa, with real
 * signatures): the rules name the entry and what its author signed as Chronolog does, and take none of the wrong ones.
 */
interface Part { part: string; salt: string; place: number; way: string[] }
interface Shown { head: string; parts: Record<string, Part>; sealing: string | null; key: string; seal: { signature: string; count: number; index: number; path: string[] } }
interface Vector { name: string; entry: Shown; outer: Shown | null; answer: 'ok' | 'wrong'; steps?: { id: string; message: string } }
const vectors = JSON.parse(readFileSync(new URL('./vectors/chronolog-entry-seals-v2.json', import.meta.url), 'utf8')) as Vector[]

const way = (p: Part): EntryWay => ({ salt: fromHex(p.salt), place: BigInt(p.place), beside: p.way.map(fromHex) })
/** The vector's entry as a step shows one: only what the rules cannot write down themselves. */
function read({ head, parts, sealing, key, seal }: Shown) {
  const [, log, domain, , at] = expectTag(decodeLedgerCbor(fromHex(head)), 'array').items, command = parts['do/0']!, bytes = fromHex(command.part)
  // Array of four: the name, topic, command and input, each with a head of one byte before the input
  const texts: string[] = []
  let i = 1
  while (texts.length < 3) { const n = bytes[i]! & 31; texts.push(new TextDecoder().decode(bytes.subarray(i + 1, i + 1 + n))); i += 1 + n }
  const entry: ShownEntry = { at: expectTag(at!, 'uint').value, by: principalId(fromHex(key)), command: { topic: texts[1]!, name: texts[2]!, fuel: null, way: way(command) }, approval: way(parts.approved ?? command),
    seal: { signature: fromHex(seal.signature), count: seal.count, index: seal.index, path: seal.path.map(fromHex), sealing: sealing === null ? null : fromHex(sealing) } }
  const agreed = parts.approved ? expectTag(expectTag(decodeLedgerCbor(fromHex(parts.approved.part)), 'array').items[1]!, 'array').items.slice(1).map(x => expectTag(x, 'bytes').value) : []
  return { keys: new Keys([fromHex(key)]), others: agreed, ledger: { logId: expectTag(log!, 'bytes').value, domainId: expectTag(domain!, 'text').value }, entry, input: bytes.slice(i) }
}
/** What a pseudonym's entry holds is looked at by itself, so a wrong one around a right one is no matter to the rules. */
const OUTSIDE = "hidden author: another's key for the pseudonym"

it('knows the entries that Chronolog knows, by the same id and the same message', () => {
  expect(vectors).toHaveLength(14)
  for (const { name, entry: shown, answer, steps } of vectors) {
    const { keys, ledger, entry, input, others } = read(shown), is = entered(ledger, entry, input, others), holds = is !== null && keys.verify(entry.by, is.message, entry.seal.signature)
    expect({ name, holds }).toEqual({ name, holds: answer === 'ok' || name === OUTSIDE })
    // The log would refuse it to a ledger: it has two commands
    expect(entered(ledger, entry, input)).toBe(null)
    if (steps) expect({ name, id: toHex(is!.id), message: toHex(is!.message) }).toEqual({ name, id: steps.id, message: steps.message })
  }
})

it('takes nothing of an entry at its word', () => {
  const [alice, bob] = [testSigner('alice'), testSigner('bob')], l = new TestLedger([alice, bob]), rules = l.rules
  const t = Transaction.encode(l.transaction(pay({ from: alice.principalId, to: bob.principalId, resourceId: sha256(utf8('coin')), amount: 1n })))
  const entry = enter(l.ref, t, bob, 1000n), step = { transaction: t, atMs: 1005n, entry, shown: [] }
  expect(stepEntered(rules, step)).toMatchObject({ author: bob.principalId, atMs: 1005n })
  const other = Transaction.encode(l.transaction(pay({ from: alice.principalId, to: bob.principalId, resourceId: sha256(utf8('coin')), amount: 2n }))), of = (e: Partial<ShownEntry>) => ({ ...step, entry: { ...entry, ...e } })
  const wrong = {
    'another transaction': { ...step, transaction: other },
    'another date': of({ at: 1001n }),
    'another author': of({ by: alice.principalId }),
    'another topic': of({ command: { ...entry.command, topic: 'account/' + toHex(bob.principalId) } }),
    'another command': of({ command: { ...entry.command, name: 'other' } }),
    'a fuel limit it did not have': of({ command: { ...entry.command, fuel: 5n } }),
    'the approval of another command': of({ approval: enter(l.ref, other, bob, 1000n).approval }),
    'a way that is too short': of({ approval: { ...entry.approval, beside: entry.approval.beside.slice(0, 1) } }),
    'a place outside the tree': of({ approval: { ...entry.approval, place: entry.approval.place + 4n } }),
    'one of several': of({ seal: { ...entry.seal, count: 2 } }),
    'after the last of them': of({ seal: { ...entry.seal, index: 1 } }),
    'sealed, though it was not': of({ seal: { ...entry.seal, sealing: sha256(utf8('x')) } }),
    'another signature': of({ seal: { ...entry.seal, signature: alice.sign(utf8('x')) } }),
  }
  for (const [name, s] of Object.entries(wrong)) expect({ name, is: stepEntered(rules, s) }).toEqual({ name, is: null })
  expect(stepEntered({ ...rules, domainId: 'other' }, step)).toBe(null)
  expect(stepEntered({ ...rules, logId: sha256(utf8('other')) }, step)).toBe(null)
})
