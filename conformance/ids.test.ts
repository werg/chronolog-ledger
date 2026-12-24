import { createHash } from 'node:crypto'
import { expect, it } from 'vitest'
import { decodeLedgerCbor, IntentBody, planId, principalId, sha256, SignedStatement, sigPayload, statementDigest, toHex, TransitionIntent, txId, utf8 } from '@chronolog-ledger/core'
import { alice, encode, oracle } from './ledger-fixtures.js'
import { generated } from './ledger-scenarios.js'

/** What a wallet reckons for itself, in TypeScript, is what the rules and the model in Lean make of the same bytes. Outcomes are compared in `transition-parity.test.ts`. */
it('hashes as others do, and reads no number written in two ways', () => {
  for (const text of ['', 'abc', 'chronolog/principal/v2', 'a'.repeat(1000)]) expect(toHex(sha256(utf8(text)))).toBe(createHash('sha256').update(text).digest('hex'))
  // A float, a list of no given length, and 5 in two bytes
  for (const bytes of [[0xfb, 0x3f, 0xf0, 0, 0, 0, 0, 0, 0], [0x9f, 0xff], [0x18, 0x05]]) expect(() => decodeLedgerCbor(Uint8Array.from(bytes))).toThrow()
})
it('names somebody by the hash of their public key', () => {
  expect(principalId(alice.publicKey)).toEqual(sha256(Uint8Array.from([...utf8('chronolog/principal/v2'), 0x82, 0x69, ...utf8('ml-dsa-65'), 0x59, 0x07, 0xa0, ...alice.publicKey])))
})
it('reckons the bytes and ids of a transition, and those of what is signed beside it', () => {
  const s = generated(3, 40), bodies = s.steps.map(x => TransitionIntent.decode(x.intent).body)
  const said = oracle(['tx'], bodies.map(b => IntentBody.encode(b)))
  expect(said).toEqual(bodies.map(b => { const id = txId(b); return { cbor: toHex(IntentBody.encode(b)), txId: toHex(id), planId: toHex(planId(b)), sigPayload: toHex(sigPayload(b.logId, b.domainId, id)) } }))
  const statement: SignedStatement = { core: { logId: sha256(utf8('log')), domainId: 'market', typeId: sha256(utf8('type')), signers: [alice.principalId], payload: encode(['yes', 7n]) }, signatures: [alice.sign(utf8('x'))] }
  expect(oracle(['statement'], [SignedStatement.encode(statement)])).toEqual([{ digest: toHex(statementDigest(statement.core)) }])
})
