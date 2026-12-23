import { expect, it } from 'vitest'
import { decodeAnswers, encodeLedgerCbor, encodeQuestions, encodeVersionedObject, heldRef, isUnits, onceId, rowId, sha256, toCbor, toHex, txId, utf8, type Question, type ResourceEntry, type RowTerms, type VersionedObject } from '@chronolog-ledger/core'
import { encodeProgram } from '@chronolog-ledger/crl-ref'
import { topic } from '@chronolog-ledger/ledger-program/world'
import { alice as payer, trading } from './checked-world.js'
import { escrow, ESCROW_REF, lockEscrow, settleEscrow, signEscrowAgreement, type EscrowAgreement } from './escrow.js'
import { capability, owned, TestLedger, testSigner } from './testing.js'

const alice = testSigner('alice'), bob = testSigner('bob'), carol = testSigner('carol'), dave = testSigner('dave'), nobody = sha256(utf8('nobody'))

it('tells what a ledger holds, by the program every replica runs', () => {
  const l = new TestLedger([alice, bob, carol, dave], { programs: [escrow] }), usd = l.descriptor(alice, 'usd'), art = l.descriptor(alice, 'art', { kind: 'non-fungible' }), unit = sha256(utf8('unit'))
  const cash = (amount: bigint): ResourceEntry => ({ resourceId: usd.resourceId, amount }), piece: ResourceEntry = { resourceId: art.resourceId, units: [unit] }
  const ask = <const Q extends readonly Question[]>(...questions: Q) => l.state.ask(l.rules, questions)
  const minute = Number(l.now / 60_000n), once = { at: alice.principalId, id: onceId(minute + 5, sha256(utf8('first')).slice(4)) }
  const t = l.transaction({ signers: [alice.principalId], once: { id: once.id }, definitions: [usd, art], deltas: [{ entry: cash(150n), direction: 'mint', capability: null }, { entry: piece, direction: 'mint', capability: null }],
    outputs: [{ ownership: owned(alice), resources: [cash(100n)] }, { ownership: owned(bob), resources: [piece] }, { toAccount: true, ownership: owned(bob), resources: [cash(50n)] },
      { ownership: owned(dave), capability: capability(alice, { kind: 'MintCap', resourceIds: [usd.resourceId] }, { limits: { total: 90n, perTx: 60n, period: null } }) }] })
  expect(ask({ kind: 'once', once }, { kind: 'resource', resourceId: usd.resourceId })).toEqual([{ txId: null, known: true }, null])
  const [money, work, mint] = l.submit(t) as [VersionedObject, VersionedObject, VersionedObject]
  expect(work.resources.every(isUnits)).toBe(true)

  expect(ask({ kind: 'balance', owner: bob.principalId, resourceId: usd.resourceId }, { kind: 'balance', owner: alice.principalId, resourceId: usd.resourceId },
    { kind: 'object', holder: alice.principalId, objectId: money.objectId }, { kind: 'object', holder: bob.principalId, objectId: money.objectId }, { kind: 'once', once },
    { kind: 'unit', unit, resourceId: art.resourceId }, { kind: 'unit', unit: nobody, resourceId: art.resourceId })).toEqual([50n, 0n, money, null, { txId: txId(t.intent.body), known: true }, { mintTxId: txId(t.intent.body) }, null])
  expect(ask({ kind: 'resource', resourceId: usd.resourceId })[0]).toEqual({ definition: usd, supply: { totalMinted: 150n, totalBurned: 0n, circulating: 150n } })
  expect(ask({ kind: 'program', bytes: true, program: ESCROW_REF[1] }, { kind: 'program', bytes: false, program: ESCROW_REF[1] }, { kind: 'program', bytes: true, program: nobody }, { kind: 'program', bytes: false, program: nobody }))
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
  const left = () => ask({ kind: 'grant', giver: alice.principalId, timeMs: l.now, objectId: mint.objectId })[0]!.left, more = (n: bigint) => l.apply({ signers: [dave.principalId], refs: [mint], deltas: [{ entry: cash(n), direction: 'mint', capability: mint }], outputs: [{ ownership: owned(dave), resources: [cash(n)] }] })
  expect([left(), more(50n) && left()]).toEqual([60n, 40n])
  expect(ask({ kind: 'grant', giver: bob.principalId, timeMs: l.now, objectId: mint.objectId })).toEqual([null])

  // An object that was used up, and what a contract wrote when it was settled
  const deal: EscrowAgreement = { buyer: alice.principalId, seller: bob.principalId, arbiter: carol.principalId, asset: cash(100n), deadlineMs: 2000n, documentDigest: sha256(utf8('contract')) }, agreement = signEscrowAgreement(l.ref, deal, alice, bob)
  const [box] = l.apply({ signers: [alice.principalId], inputs: [{ object: money }], statements: [agreement], outputs: [lockEscrow(l.ref, deal, agreement)] }) as [VersionedObject]
  expect(ask({ kind: 'object', holder: heldRef(box).holder, objectId: box.objectId }, { kind: 'object', holder: alice.principalId, objectId: money.objectId })).toEqual([box, null])
  expect(ask({ kind: 'consumed', objectRef: heldRef(money) })[0]!.object).toEqual(sha256(encodeLedgerCbor(encodeVersionedObject(money))))
  const { input, output } = settleEscrow(box, deal, 'Release')
  l.apply({ signers: [alice.principalId], inputs: [input], outputs: [output] })
  const [effect] = l.state.intentions.keys()
  expect(ask({ kind: 'intention', holder: heldRef(box).holder!, effectId: Uint8Array.from(Buffer.from(effect!, 'hex')) })[0]).toMatchObject({ topic: 'ledger.consumed' })

  // Once the marks of its time are gone, nobody can tell from the state whether it was carried out
  l.now += 70n * 24n * 60n * 60_000n
  l.apply({ signers: [alice.principalId], once: { id: onceId(Number(l.now / 60_000n) + 5, new Uint8Array(28)) }, outputs: [{ ownership: owned(alice), resources: [] }] })
  expect(ask({ kind: 'once', once })).toEqual([{ txId: null, known: false }])
})
it('tells when something of another ledger was used up', async () => {
  const { w } = await trading(), [at] = w.away.state.rows.filter(([, table]) => table === 'imports')
  const actor = at![2].slice(0, 32), importId = at![2].slice(32)
  expect(w.away.state.ask(w.rules, [{ kind: 'import', actor, topic: at![0], importId }, { kind: 'import', actor, topic: topic('supply', nobody), importId }])).toMatchObject([{ sourceDomainId: 'ledger' }, null])
  expect(w.away.balance(payer, w.bridge.claim)).toBe(200n)
})
it('reads no other answers than those', () => {
  const asks = [{ kind: 'balance', owner: nobody, resourceId: nobody }, { kind: 'program', bytes: false, program: nobody }] as const, said = (...x: unknown[]) => encodeLedgerCbor(toCbor(x))
  expect(toHex(encodeQuestions([{ kind: 'limits' }]))).toBe('81a1646b696e64666c696d697473')
  for (const bad of [said(), said(1), said(new Uint8Array(32)), said(new Uint8Array(32), null, null), said(null, null), said(new Uint8Array(31), null)]) expect(() => decodeAnswers(asks, bad)).toThrow()
  expect(decodeAnswers(asks, said(new Uint8Array(32), null))).toEqual([0n, false])
})
