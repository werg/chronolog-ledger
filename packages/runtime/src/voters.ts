import type { AuthorityAssertion, AuthorityRegisters, GenesisSigners, SequencePolicy, SignerChange } from '@chronolog/peer-session'
import { encodeKernelCbor, finalityBinding } from '@chronolog/peer-session'
import { toHex } from '@chronolog-ledger/core'
import { NOTICE_MS } from './notice.js'
import { enough } from './quorum.js'

/** A log that these devices (ids) have together, and nobody alone (Chronolog's AUTHORITY_MODEL §2.11). What its state is they sign with as many. */
export const governedBy = (devices: readonly string[]): Pick<GenesisSigners, 'devices' | 'need' | 'roots'> => {
  if (devices.length === 0) throw new Error('VOTERS_INVALID: at least one governor is required')
  if (new Set(devices).size !== devices.length) throw new Error('VOTERS_INVALID: a governor is listed twice')
  return { devices, need: enough(devices.length), roots: { keys: devices, quorum: enough(devices.length) } }
}

/**
 * What only the voters may do together (Spec 10 §2 goes through all that an owner holds):
 * - `govern`: the rules; `bind`: the programs; `seal`: freezing any of these for good;
 * - `admit`: letting keys in and out of the log and its groups;
 * - `write`: giving or taking the right to pay. Grants are judged by what the role holds, not by `admit`;
 * - `moderate`: banning a member, and withdrawing a payment that is not final.
 * Whoever held one of the last three alone could stop a member's payments. Who votes and who orders only a step changes (`changeVoters`).
 */
export const GATED = ['admit', 'bind', 'govern', 'moderate', 'seal', 'write'] as const

/**
 * The act that hands a log to its voters; nothing where one owner has it, or they govern it already. Enough of them must belong to the log by then.
 * What they decide about the rules holds `noticeMs` later (0: at once), a shorter notice included.
 */
export const handToVoters = (regs: AuthorityRegisters, noticeMs = NOTICE_MS): AuthorityAssertion[] =>
  regs.signers.need !== null && regs.quorum === null ? [{ relation: 'quorum', quorum: { gated: GATED, approvers: 'signers', ...(noticeMs > 0 && { noticeMs }) } }] : []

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
