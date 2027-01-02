import type { AuthorityAssertion, AuthorityRegisters, GenesisSigners, SequencePolicy, SignerChange } from '@chronolog/peer-session'
import { agree, encodeKernelCbor, finalityBinding } from '@chronolog/peer-session'
import { toHex } from '@chronolog-ledger/core'
import { NOTICE_MS, RULE_WORDS, rulesStand } from './notice.js'
import { enough } from './quorum.js'

/** A log that these devices (ids) have together, and nobody alone (Chronolog's AUTHORITY_MODEL §2.11). What its state is they sign with as many. */
export const governedBy = (devices: readonly string[]): Pick<GenesisSigners, 'devices' | 'need' | 'roots'> => {
  if (devices.length === 0) throw new Error('VOTERS_INVALID: at least one governor is required')
  if (new Set(devices).size !== devices.length) throw new Error('VOTERS_INVALID: a governor is listed twice')
  return { devices, need: enough(devices.length), roots: { keys: devices, quorum: enough(devices.length) } }
}

/**
 * What only the voters may do together (Spec 10 §2 goes through all that an owner holds). What changes the rules waits (`RULE_WORDS`), and what concerns people holds at once:
 * - `admit`: letting keys in and out of the log and its groups, and giving or taking any right, also the one to pay;
 * - `moderate`: banning a member, and withdrawing a payment that is not final.
 * Whoever held one of these alone could stop a member's payments. Giving somebody a word takes the rule about that word too, so nobody gets round the wait by being given one.
 * Who votes and who orders only a step changes (`changeVoters`).
 */
export const PEOPLE_WORDS = ['admit', 'moderate'] as const

/**
 * The acts that hand a log to its voters; none where one owner has it, or they govern it already. Enough of them must belong to the log by then.
 * What they decide about the rules holds `noticeMs` later (0: at once), a shorter notice included.
 */
export const handToVoters = (regs: AuthorityRegisters, noticeMs = NOTICE_MS): AuthorityAssertion[] => {
  if (regs.signers.need === null || rulesStand(regs).decides === 'voters') return []
  const asks = (may: readonly string[], waitMs: number): AuthorityAssertion => ({ relation: 'rule', at: '/', may, ways: [agree({ of: ['@signers'], need: 'signers', ...(waitMs > 0 && { waitMs }) })] })
  return [asks(RULE_WORDS, noticeMs), asks(PEOPLE_WORDS, 0)]
}

/**
 * What makes `next` (ids of devices that belong to the log) the voters from now on, and `orders` those who order each domain, for `LedgerSession.proposeStep`:
 * all in one step, so there is never a committee without its voters. The new ones also sign, with one vote each, whatever the voters
 * of before signed: the state's roots, and the closing of the log's authority.
 */
export function changeVoters({ signers, signerLists }: AuthorityRegisters, next: readonly string[], orders: Readonly<Record<string, SequencePolicy>> = {}): SignerChange[] {
  if (next.length === 0) throw new Error('VOTERS_INVALID: at least one voter is required')
  if (new Set(next).size !== next.length) throw new Error('VOTERS_INVALID: a voter is listed twice')
  const before = Object.keys(signers.devices), gone = before.filter(id => !next.includes(id)), come = next.filter(id => !before.includes(id))
  const theirs = [...signerLists].filter(([, l]) => before.some(id => id in l.signers))
  const weight = (l: (typeof theirs)[number][1]) => Object.entries(l.signers).reduce((n, [id, s]) => n + (gone.includes(id) ? 0 : s.weight), come.length)
  return [...come.map(admit => ({ admit, lists: Object.fromEntries(theirs.map(([name]) => [name, 1])) })), ...gone.length ? [{ remove: gone }] : [],
    ...theirs.map(([list, l]) => ({ list, settings: { ...l.settings, quorum: enough(weight(l)) } })), { need: enough(next.length) },
    ...Object.keys(orders).length ? [{ orders: Object.fromEntries(Object.entries(orders).map(([domain, policy]) => [domain, toHex(encodeKernelCbor(finalityBinding(policy)))])) }] : []]
}
