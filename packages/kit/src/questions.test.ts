import { expect, it } from 'vitest'
import { decodeAnswers, encodeLedgerCbor, encodeQuestions, encodeVersionedObject, heldRef, onceId, rowId, sha256, toCbor, toHex, txId, unitAsset, utf8, type Question, type RowTerms, type VersionedObject } from '@chronolog-ledger/core'
import { encodeProgram } from '@chronolog-ledger/crl-ref'
import { topic } from '@chronolog-ledger/ledger-program/world'
import { alice as payer, trading } from './checked-world.js'
import { escrow, ESCROW_REF, lockEscrow, settleEscrow, signEscrowAgreement, type EscrowAgreement } from './escrow.js'
import { capability, owned, TestLedger, testSigner } from './testing.js'

const alice = testSigner('alice'), bob = testSigner('bob'), carol = testSigner('carol'), dave = testSigner('dave'), nobody = sha256(utf8('nobody'))

it('tells what a ledger holds, by the program every replica runs', () => {
  const l = new TestLedger([alice, bob, carol, dave], { programs: [escrow] }), usd = l.descriptor(alice, 'usd'), art = l.descriptor(alice, 'art', { kind: 'non-fungible' }), unit = sha256(utf8('unit'))
  const cash = (amount: bigint) => ({ resourceId: usd.resourceId, amount }), made = (amount: bigint, to: Uint8Array) => ({ from: { supply: usd.resourceId }, amount, to })
  const ask = <const Q extends readonly Question[]>(...questions: Q) => l.state.ask(l.rules, questions)
  const minute = Number(l.now / 60_000n), first = onceId(minute + 5, sha256(utf8('first')).slice(4))
  const once = { kind: 'mark', topic: topic('account', alice.principalId), mark: { kind: 'once', onceId: first } } as const, unitMade = (unit: Uint8Array) => ({ kind: 'mark', topic: topic('supply', art.resourceId), mark: { kind: 'unit', unit } }) as const
  const t = l.transaction({ signers: [alice.principalId], once: { id: first }, definitions: [usd, art], takes: [made(100n, alice.principalId), made(50n, bob.principalId), { from: { supply: art.resourceId, unit }, amount: 1n, to: bob.principalId }],
    outputs: [{ ownership: owned(alice) }, { ownership: owned(dave), capability: capability(alice, { kind: 'MintCap', resourceIds: [usd.resourceId] }, { limits: { total: 90n, perTx: 60n, period: null } }) }] })
  expect(ask(once, { kind: 'resource', resourceId: usd.resourceId })).toEqual([{ mark: null, known: true }, null])
  const [deed, mint] = l.submit(t) as [VersionedObject, VersionedObject]

  expect(ask({ kind: 'balance', owner: bob.principalId, resourceId: usd.resourceId }, { kind: 'balance', owner: dave.principalId, resourceId: usd.resourceId }, { kind: 'balance', owner: bob.principalId, resourceId: unitAsset(art.resourceId, unit) },
    { kind: 'object', holder: alice.principalId, objectId: deed.objectId }, { kind: 'object', holder: bob.principalId, objectId: deed.objectId }, once,
    unitMade(unit), unitMade(nobody))).toEqual([50n, 0n, 1n, deed, null, ...[1, 2].map(() => ({ mark: { txId: txId(t.intent.body), said: null }, known: true })), { mark: null, known: true }])
  expect(ask({ kind: 'resource', resourceId: usd.resourceId })[0]).toEqual({ definition: usd, supply: { totalMinted: 150n, totalBurned: 0n, circulating: 150n } })
  expect(ask({ kind: 'program', bytes: true, program: ESCROW_REF }, { kind: 'program', bytes: false, program: ESCROW_REF }, { kind: 'program', bytes: true, program: nobody }, { kind: 'program', bytes: false, program: nobody }))
    .toEqual([encodeProgram(escrow), true, null, false])
  expect(ask({ kind: 'limits' })[0]).toMatchObject({ maxFuel: l.ref.maxFuel, open: false, checkable: false, bounds: { inputs: 32n, partBytes: 1_048_576n } })

  // Half of Bob's money, for somebody else within two days, and what is left of it
  const terms: RowTerms = { by: null, of: art.resourceId, least: 0n, per: 1n, only: { kind: 'layer' }, from: 0n, until: { kind: 'days', number: 2n }, bound: false }, mine = { owner: bob.principalId, resourceId: usd.resourceId }
  const laying = l.transaction({ signers: [bob.principalId], takes: [{ from: mine, amount: 25n, to: bob.principalId, laid: { terms, form: null } }] }), row = rowId(txId(laying.intent.body), 0)
  l.submit(laying)
  l.apply({ signers: [bob.principalId], takes: [{ from: { rowId: row }, by: bob.principalId, amount: 5n, to: carol.principalId }] })
  expect(ask({ kind: 'row', rowId: row }, { kind: 'row', rowId: nobody }, { kind: 'balance', ...mine }, { kind: 'balance', ...mine, owner: carol.principalId })).toEqual([{ ...mine, amount: 20n,
    laid: { form: null, terms: { ...terms, only: { kind: 'one', principalId: bob.principalId }, until: { kind: 'day', number: l.now / 86_400_000n + 2n } } } }, null, 25n, 5n])

  // What is left of a grant counts what was used, and the limit of each transaction
  const left = () => ask({ kind: 'grant', giver: alice.principalId, timeMs: l.now, objectId: mint.objectId })[0]!.left, more = (n: bigint) => l.apply({ signers: [dave.principalId], refs: [mint], takes: [{ ...made(n, dave.principalId), mint }] })
  expect([left(), more(50n) && left()]).toEqual([60n, 40n])
  expect(ask({ kind: 'grant', giver: bob.principalId, timeMs: l.now, objectId: mint.objectId })).toEqual([null])

  // An object that was used up, and what a contract wrote when it was settled
  const deal: EscrowAgreement = { buyer: alice.principalId, seller: bob.principalId, arbiter: carol.principalId, asset: cash(100n), deadlineMs: 2000n, documentDigest: sha256(utf8('contract')) }, agreement = signEscrowAgreement(l.ref, deal, alice, bob)
  const [box] = l.apply({ ...lockEscrow(deal, agreement), inputs: [{ object: deed }] }) as [VersionedObject]
  expect(ask({ kind: 'object', holder: heldRef(box).holder, objectId: box.objectId }, { kind: 'object', holder: alice.principalId, objectId: deed.objectId })).toEqual([box, null])
  expect(ask({ kind: 'mark', topic: topic('account', alice.principalId), mark: { kind: 'used', objectId: deed.objectId, version: deed.version } })[0]!.mark!.said).toEqual(sha256(encodeLedgerCbor(encodeVersionedObject(deed))))
  l.apply(settleEscrow(box, deal, 'Release', [alice.principalId]))
  const [effect] = l.state.intentions.keys()
  expect(ask({ kind: 'intention', holder: heldRef(box).holder!, effectId: Uint8Array.from(Buffer.from(effect!, 'hex')) })[0]).toMatchObject({ topic: 'ledger.consumed' })

  // Once the marks of its time are gone, nobody can tell from the state whether it was carried out
  l.now += 70n * 24n * 60n * 60_000n
  l.apply({ signers: [alice.principalId], once: { id: onceId(Number(l.now / 60_000n) + 5, new Uint8Array(28)) }, outputs: [{ ownership: owned(alice) }] })
  expect(ask(once)).toEqual([{ mark: null, known: false }])
})
it('tells when something of another ledger was used up', async () => {
  const { w } = await trading(), [at] = w.away.state.rows.filter(([, table, key]) => table === 'marks' && key[0] === 2)
  const mark = { kind: 'import', actor: at![2].slice(1, 33), importId: at![2].slice(33) } as const
  expect(w.away.state.ask(w.rules, [at![0], topic('supply', nobody)].map(topic => ({ kind: 'mark', topic, mark }) as const)).map(x => x.mark !== null)).toEqual([true, false])
  expect(w.away.balance(payer, w.bridge.claim)).toBe(200n)
})
it('reads no other answers than those', () => {
  const asks = [{ kind: 'balance', owner: nobody, resourceId: nobody }, { kind: 'program', bytes: false, program: nobody }] as const, said = (...x: unknown[]) => encodeLedgerCbor(toCbor(x))
  expect(toHex(encodeQuestions([{ kind: 'limits' }]))).toBe('81a1646b696e64666c696d697473')
  for (const bad of [said(), said(1), said(new Uint8Array(32)), said(new Uint8Array(32), null, null), said(null, null), said(new Uint8Array(31), null)]) expect(() => decodeAnswers(asks, bad)).toThrow()
  expect(decodeAnswers(asks, said(new Uint8Array(32), null))).toEqual([0n, false])
})
