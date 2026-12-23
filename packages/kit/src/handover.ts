import {
  asRecord, COMMITTEE, committeeConfigHash, decodeLedgerCbor, equalBytes, expectTag, MAX_COMMITTEE, statementType, type CommitteeConfig, type SignedStatement,
} from '@chronolog-ledger/core'
import { Bytes32Ty, recordTy, U64Ty, vec } from '@chronolog-ledger/crl-ref'
import { id32, int, wire } from './codec.js'
import { and, digestOf, id, noneOf, recordOf, reject, total, tx, u256, u64, when, type Term } from './dsl.js'
import { signStatement, type LedgerRef, type Signer } from './intent.js'

/**
 * How a contract that believes the committee of another ledger comes to believe the next one: that
 * committee says so itself. A handover is a statement signed by more than two thirds of its weight. It
 * names the contract, how many handovers that has seen, the committee that signs, member by member, and
 * the one that follows, so it can be used once and nowhere else. No role and no single key can stand in
 * for those signatures, and the contract asks for nothing the other ledger's own log says about it.
 *
 * A committee that lost too many of its keys cannot hand over, and nobody can for it. What is left then
 * is the way out each vault has.
 *
 * A member should sign one handover for each `era` of a contract: of two that were both signed, whoever
 * carries one first decides.
 */
export interface Handover {
  /** The object id of the vault or peer that is to believe the next committee, on the ledger the statement is for. */
  readonly contract: Uint8Array
  /** How many handovers led to the committee that signs. */
  readonly era: bigint
  readonly from: CommitteeConfig
  /** The last state of its ledger that `from` stands by, not from the future. Of all it signed, a signed vault goes on believing only this one. */
  readonly last: { readonly root: Uint8Array; readonly throughMs: bigint }
  readonly to: CommitteeConfig
}
export const HANDOVER = statementType('chronolog-ledger/kit/bridge/handover/v1')

export const StateTy = recordTy({ root: Bytes32Ty, throughMs: U64Ty })
const CommitteeTy = vec(recordTy({ id: Bytes32Ty, weight: U64Ty }), MAX_COMMITTEE)
export const HandoverTy = recordTy({ contract: Bytes32Ty, era: U64Ty, from: CommitteeTy, last: StateTy, to: Bytes32Ty })
const NamedCommitteeTy = recordTy({ [COMMITTEE]: CommitteeTy })

/** Every statement here is the one handover that the first says, whoever signed which. */
const said = tx.statements.at(u64(0n)).match(noneOf(HandoverTy), s => when(
  tx.statements.every(x => and(x.get('typeId').eq(id(HANDOVER)), x.get('payload').eq(s.get('payload')))), s.get('payload').decode(HandoverTy), noneOf(HandoverTy)))
const weight = (m: Term) => m.get('weight').wide()
const signedIt = (m: Term) => tx.statements.any(s => s.get('signers').contains(m.get('id')))
const quorum = (from: Term) => total(from, weight).has(all => all.mul(u256(2n)).has(two =>
  total(from, m => when(signedIt(m), weight(m), u256(0n))).has(signed => signed.mul(u256(3n)).has(three => two.lt(three)))))
/**
 * What a contract does with the statements of a transition: `then` for its next handover, `otherwise` when they are not one. One that
 * is not for it, or not signed by those it believes, is refused, and so is one whose last state is not over yet: after a wrong clock or
 * unit in that one number, nothing the next committee signs would count until then.
 */
export const handover = (who: { readonly contract: Term; readonly trust: Term; readonly era: Term }, otherwise: Term, then: (h: Term) => Term) => said.match(otherwise, h => when(
  and(h.get('contract').eq(who.contract), h.get('era').eq(who.era), h.get('last').get('throughMs').le(tx.now), digestOf(recordOf(NamedCommitteeTy, { [COMMITTEE]: h.get('from') })).eq(who.trust), quorum(h.get('from'))),
  then(h), reject(1512)))

/**
 * Sign a handover for a contract on `ledger`. Those who sign together, up to 16, make one statement; a
 * plan takes up to 16 statements, so members may as well sign one each and put them together.
 */
export function signHandover(ledger: LedgerRef, h: Handover, signers: readonly Signer[]): SignedStatement[] {
  const payload = wire({ contract: h.contract, era: h.era, from: h.from.members.map(m => ({ id: m.principalId, weight: m.weight })), last: h.last, to: committeeConfigHash(h.to) })
  return Array.from({ length: Math.ceil(signers.length / 16) }, (_, i) => signStatement(ledger, HANDOVER, payload, signers.slice(16 * i, 16 * i + 16)))
}
/** What judging a handover may cost: a full committee, signed for by as many as fit in one transition. */
export const HANDOVER_FUEL = 1_500_000n
/** What the statements of a handover say: they all say the same. `to` is the hash of the next committee. */
export function readHandover(statements: readonly SignedStatement[]): Pick<Handover, 'contract' | 'era' | 'last'> & { readonly to: Uint8Array } {
  const [first] = statements
  if (!first || !statements.every(s => equalBytes(s.core.typeId, HANDOVER) && equalBytes(s.core.payload, first.core.payload))) throw new TypeError('handover: not one handover')
  const f = asRecord(decodeLedgerCbor(first.core.payload)), last = asRecord(expectTag(f.last, 'map'))
  return { contract: id32(f, 'contract'), era: int(f, 'era'), last: { root: id32(last, 'root'), throughMs: int(last, 'throughMs') }, to: id32(f, 'to') }
}
