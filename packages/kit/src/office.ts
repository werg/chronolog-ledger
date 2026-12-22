import { expectTag, utf8 } from '@chronolog-ledger/core'
import { bytesTy, recordTy, U64Ty, UnitTy } from '@chronolog-ledger/crl-ref'
import { guardedBy, readTerms, wire, type Guarding } from './codec.js'
import { and, id, not, or, predicate, reject, rules, signedBy, tx, u64, when, type Term } from './dsl.js'
import type { NewOutput } from './intent.js'
import { ApprovalTy, TREASURY_APPROVAL } from './treasury.js'

/**
 * What a role holds. An office is a treasury whose members are whoever has a role on the log: money,
 * or a power such as minting, that the log's administrators can use, two of them together if
 * `threshold` says so. Who they are is the log's authority's to say, so someone who is given the role
 * can act from then on, and someone who loses it, or whose device is revoked, cannot. Whoever can
 * grant the role therefore decides about what the office holds.
 *
 * It is used like a treasury: `spendTreasury`, `payFromTreasury`, `accountOf`, and `approve` for
 * those who agree apart. The role is judged when the transition is made, not when an approval was
 * signed. The binding must name the role (`LedgerProgramConfig.roles`), or nobody has it.
 */
export interface OfficeTerms { role: string; threshold: bigint }
export const OFFICE_ERRORS: Readonly<Record<number, string>> = { 1321: 'office:wrong_action', 1322: 'office:approved_twice', 1323: 'office:not_enough_holders' }
export const OfficeDatumTy = recordTy({ role: bytesTy(64), threshold: U64Ty })

/** `s` is one person's approval of this very plan. */
const approval = (s: Term) => and(s.get('typeId').eq(id(TREASURY_APPROVAL)), s.get('signers').length().eq(u64(1n)),
  s.get('payload').decode(ApprovalTy).has(a => a.get('plan').eq(tx.plan)))
const signerOf = (s: Term) => s.get('signers').at(u64(0n))
const count = (among: Term, from: Term, test: (x: Term) => Term) => among.fold(from, (x, n) => when(test(x), n.add(u64(1n)).match(n, m => m), n))
export const { program: office, ref: OFFICE_REF } = predicate(OfficeDatumTy, UnitTy, d => {
  const holds = (who: Term) => tx.hasRole(who, d.get('role'))
  const approved = (s: Term) => and(approval(s), signerOf(s).has(who => and(holds(who), not(signedBy(who)))))
  const agreed = rules(
    // Everyone counts once, so nobody may be named by two approvals
    [tx.statements.every(s => or(not(approval(s)), count(tx.statements, u64(0n), t => and(approval(t), signerOf(t).eq(signerOf(s)))).eq(u64(1n)))), 1322],
    [d.get('threshold').le(count(tx.statements, count(tx.signers, u64(0n), holds), approved)), 1323])
  return tx.target.cases({ Input: () => agreed, Withdrawal: () => agreed }, reject(1321))
})

const officeDatum = (t: OfficeTerms) => wire({ role: utf8(t.role), threshold: t.threshold })
function checkOffice(t: OfficeTerms): OfficeTerms {
  if (!t.role || utf8(t.role).length > 64 || t.threshold < 1n || t.threshold > 16n) throw new TypeError('office: terms')
  return t
}
/** An output that holders of `role` can spend. It may hold a capability: then the office is its holder. */
export const officeOf = (t: OfficeTerms, holds: Pick<NewOutput, 'resources' | 'capability'>): NewOutput =>
  ({ ...holds, ownership: guardedBy(OFFICE_REF), datum: officeDatum(checkOffice(t)) })
export const readOffice = (object: Guarding): OfficeTerms | null => readTerms(object, OFFICE_REF, d => checkOffice({ role: new TextDecoder('utf-8', { fatal: true }).decode(expectTag(d.role, 'bytes').value), threshold: expectTag(d.threshold, 'uint').value }), officeDatum)
