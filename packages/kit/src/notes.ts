import { encodeTransaction, FINDING, fixedBytes, transactionHash, type ObjectRef, type Transaction, type VersionedObject } from '@chronolog-ledger/core'
import { Bytes32Ty, recordTy, U64Ty, UnitTy, variantTy } from '@chronolog-ledger/crl-ref'
import { and, id, no, not, or, predicate, reject, rules, signedBy, tx, u256, u64, when, yes, type Term } from './dsl.js'
import { id32, int, judgedBy, readJudged, UNIT, wire, type Guarding } from './codec.js'
import { credit } from './accounts.js'
import type { IntentPlan, NewOutput } from './intent.js'

/**
 * Two small things people leave at home about an away ledger (Spec 07), for `posts.ts` and `checked.ts` to read.
 * - A *request* puts a transaction for the away ledger where nobody can say they never saw it.
 * - A *ticket* is what an exit may name instead of a person: the vault pays whoever holds it by then.
 *   So an exit can be sold before it is paid: the ticket for a payment, in one transition at home.
 */

export const ClaimTy = recordTy({ count: U64Ty, from: Bytes32Ty, fromMs: U64Ty, rules: Bytes32Ty, steps: Bytes32Ty, throughMs: U64Ty, to: Bytes32Ty, toMs: U64Ty })
/** `Finding`, as `encodeFinding` writes it. */
export const FindingTy = variantTy({ Carried: Bytes32Ty, Data: ClaimTy,
  Refused: recordTy({ atMs: U64Ty, input: Bytes32Ty, root: Bytes32Ty, rules: Bytes32Ty }),
  Signed: recordTy({ committee: Bytes32Ty, domain: Bytes32Ty, log: Bytes32Ty, root: Bytes32Ty, throughMs: U64Ty }), Step: recordTy({ claim: ClaimTy, index: U64Ty }) })
/** The ledger found this itself: a statement nobody signed. */
export const found = (kind: string, test: (x: Term) => Term) => tx.statements.any(s => and(s.get('typeId').eq(id(FINDING)), s.get('signers').length().eq(u64(0n)), s.get('payload').decode(FindingTy).has(f => f.cases({ [kind]: test }, no))))

/** How far a time that someone writes down may be from that of their transaction. */
export const NEAR_MS = 600_000n
const SLACK = u64(NEAR_MS)
export const near = (at: Term) => and(at.add(SLACK).has(t => tx.now.le(t)), tx.now.add(SLACK).has(t => at.le(t)))
/** Whether `ms` have gone by since `at`. */
export const passed = (at: Term, ms: Term) => at.add(ms).has(t => t.le(tx.now))
export const guardedIn = (o: Term, guard: Term) => o.get('ownership').cases({ OwnedByPredicate: g => and(g.get('predicateRef').eq(guard), g.get('checkOnInit')) }, no)
export const isFresh = (o: Term) => o.get('identity').cases({ Fresh: () => yes }, no)
export const bare = (o: Term) => and(o.get('resources').length().eq(u64(0n)), not(o.get('hasCapability')))

const RequestTy = recordTy({ atMs: U64Ty, input: Bytes32Ty, vault: Bytes32Ty })
const TicketTy = recordTy({ holder: Bytes32Ty, vault: Bytes32Ty })
export const NotesDatumTy = variantTy({ Request: RequestTy, Ticket: TicketTy })
const isTicket = (o: Term, test: (k: Term) => Term) => and(guardedIn(o, tx.self), o.get('datumBytes').decode(NotesDatumTy).has(d => d.cases({ Ticket: test }, no)))

/** A ticket goes on for good: to someone else when its holder says so, and otherwise only when the vault pays. */
const passedOn = (i: Term, k: Term) => rules([and(
  or(signedBy(k.get('holder')), tx.accounts.any(a => and(a.get('object').is(k.get('vault')), u256(0n).lt(a.get('takenOut'))))),
  tx.outputs.any(o => and(o.get('identity').cases({ Successor: j => j.eq(i) }, no), isTicket(o, n => and(n.get('vault').eq(k.get('vault')), or(n.get('holder').eq(k.get('holder')), signedBy(k.get('holder')))))))), 1607])

/** Guards requests and tickets. A request stays. */
export const { program: notes, ref: NOTES_REF } = predicate(NotesDatumTy, UnitTy, d => tx.target.cases({
  Input: i => d.cases({ Ticket: k => passedOn(i, k) }, reject(1600)),
  OutputInit: i => tx.outputs.at(i).match(reject(1600), o => rules([and(bare(o), d.cases({ Request: m => and(isFresh(o), near(m.get('atMs')), found('Carried', x => x.eq(m.get('input')))),
    Ticket: () => or(isFresh(o), o.get('identity').cases({ Successor: j => tx.inputs.at(j).has(b => isTicket(b, () => yes)) }, no)) })), 1604])),
}, reject(1600)))
export const isRequest = (o: Term, test: (m: Term) => Term) => and(guardedIn(o, id(NOTES_REF[1])), o.get('datumBytes').decode(NotesDatumTy).has(d => d.cases({ Request: test }, no)))

const guarded = judgedBy(NOTES_REF)
export type Note =
  | { readonly kind: 'request'; readonly vault: Uint8Array; readonly input: Uint8Array; readonly atMs: bigint }
  | { readonly kind: 'ticket'; readonly vault: Uint8Array; readonly holder: Uint8Array }
/** What a request or ticket says; null for any other object. */
export function readNote(o: Guarding): Note | null {
  const d = readJudged(o, NOTES_REF), f = d?.fields
  return !f ? null : d.name === 'Request' ? { kind: 'request', vault: id32(f, 'vault'), input: id32(f, 'input'), atMs: int(f, 'atMs') } : { kind: 'ticket', vault: id32(f, 'vault'), holder: id32(f, 'holder') }
}
const ticketDatum = (vault: Uint8Array, holder: Uint8Array) => wire(['Ticket', { holder: fixedBytes(holder), vault }])
/**
 * At home: ask for a transaction to be carried out on the ledger of the vault `vaultId`. A post made
 * `includeMs` later can be asked what became of it (`askAbout`), and falls if its state would still take
 * it. That is a promise only for what nobody but its signers can make refusable: paying from their own
 * accounts or objects, such as an exit. It must have no time limits of its own. Output 0 is the request.
 */
export function request(vaultId: Uint8Array, t: Transaction, by: Uint8Array, nowMs: bigint): IntentPlan {
  const transaction = encodeTransaction(t), input = transactionHash(transaction)
  return { signers: [by], findings: [{ finding: { kind: 'carried', input }, evidence: { kind: 'carried', transaction } }],
    outputs: [{ ownership: guarded, datum: wire(['Request', { atMs: nowMs, input, vault: vaultId }]), redeemer: UNIT }] }
}
/** At home: a ticket for exits of the vault `vaultId`. Whoever holds it is paid every exit made out to it. Output 0 is the ticket. */
export const openTicket = (vaultId: Uint8Array, holder: Uint8Array, by: Uint8Array): IntentPlan =>
  ({ signers: [by], outputs: [{ ownership: guarded, datum: ticketDatum(vaultId, holder), redeemer: UNIT }] })
/** What a transition needs to hand a ticket on, or, to the same holder, to be paid by it. A sale adds the payment and the buyer's signature. */
export function ticketTo(ticket: VersionedObject, holder?: Uint8Array): { input: { object: ObjectRef; redeemer: Uint8Array }; output: NewOutput; holder: Uint8Array } {
  const now = readNote(ticket)
  if (now?.kind !== 'ticket') throw new TypeError('notes: not a ticket')
  return { input: { object: ticket, redeemer: UNIT }, holder: now.holder, output: { ownership: guarded, datum: ticketDatum(now.vault, holder ?? now.holder), successorOf: ticket, redeemer: UNIT } }
}
/**
 * Sell a ticket, and with it the exits made out to it that are not paid yet: `to` pays `price` to whoever
 * holds it, all at once or not at all. The buyer first checks for themselves that the exit is in a state
 * a post here claims, that this post is the first in line, and its steps; nothing is left to trust then.
 */
export function sellTicket(ticket: VersionedObject, to: Uint8Array, price: { resourceId: Uint8Array; amount: bigint }): IntentPlan {
  const { input, output, holder } = ticketTo(ticket, to)
  return { signers: [holder, to], inputs: [input], withdrawals: [{ principalId: to, ...price }], outputs: [output, credit(holder, price)] }
}
