import { deviceSubjectOf, groupSubject, type AuthorityAssertion, type AuthorityRegisters } from '@chronolog/peer-session'

/** The group of devices that govern a ledger together (`LedgerLogOptions.voters`). */
export const VOTERS = groupSubject('ledger-voters')

export const voterGroup = (keys: readonly string[]): AuthorityAssertion[] => {
  if (new Set(keys).size !== keys.length) throw new Error('VOTERS_INVALID: a voter is listed twice')
  return keys.map(key => ({ relation: 'group_member', group: VOTERS, member: deviceSubjectOf(key) }))
}

/** How many of `n` voters must agree: more than two thirds. */
export const votersNeeded = (n: number): number => Math.floor(2 * n / 3) + 1

/**
 * What only the voters may do together (Spec 10 §2 goes through all that an owner holds):
 * - `govern`: the rules, the committee, the voters; `bind`: the programs; `seal`: freezing any of these for good;
 * - `admit`: letting keys in and out of the log and its groups;
 * - `write`: giving or taking the right to pay. Grants are judged by what the role holds, not by `admit`;
 * - `moderate`: banning a member, and withdrawing a payment that is not final.
 * Whoever held one of the last three alone could stop a member's payments.
 */
export const GATED = ['admit', 'bind', 'govern', 'moderate', 'seal', 'write'] as const

/**
 * The act that hands a log to its voters; nothing where it has none, or they govern it already. A person
 * counts once: several devices of one account are one voter. Every voter must belong to the log.
 */
export function handToVoters(regs: AuthorityRegisters): AuthorityAssertion[] {
  const members = votersOf(regs)
  return members.length && regs.quorum === null ? [votersRule(members.map(m => {
    const key = regs.devices.get(m)
    if (key === undefined) throw new Error('VOTERS_INVALID: a voter does not belong to the log')
    return key
  }), regs)] : []
}

/**
 * What makes `keys` the voters from now on, and more than two thirds of them the number needed: for
 * `LedgerSession.propose`, with the committee that goes with them (`domain_finality`) in the same
 * proposal. A key that is new to the log is admitted by the same proposal (`admitAs`, before this).
 */
export function changeVoters(regs: AuthorityRegisters, keys: readonly string[]): AuthorityAssertion[] {
  const next = voterGroup(keys), before = new Set(votersOf(regs)), after = new Set(keys.map(deviceSubjectOf))
  return [...next.filter(a => a.relation === 'group_member' && !before.has(a.member)),
    ...[...before].filter(member => !after.has(member)).map(member => ({ relation: 'group_member' as const, group: VOTERS, member, remove: true })),
    votersRule(keys, regs)]
}

const votersOf = (regs: AuthorityRegisters): string[] => [...regs.groupMembers.values()].filter(m => m.group === VOTERS).map(m => m.member)
const votersRule = (keys: readonly string[], regs: AuthorityRegisters): AuthorityAssertion =>
  ({ relation: 'quorum', quorum: { gated: GATED, threshold: votersNeeded(new Set(keys.map(key => regs.accounts.get(key) ?? key)).size), approvers: VOTERS } })
