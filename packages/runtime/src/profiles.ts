import { committeePolicy, notaryPolicy } from '@chronolog/peer-session'
import type { LedgerLogOptions } from './ledger-session.js'

/**
 * Presets for who makes a ledger final. Each is plain `createLedgerLog` settings to spread, and any
 * one of them can be replaced: `createLedgerLog({ creator, createdAtMs, ...market(members) })`.
 * Writes show at once under every preset; these decide only what turns them final.
 */
export type LedgerProfile = Pick<LedgerLogOptions, 'finality' | 'ledgerFinality'>

/** One service or device everyone trusts (its public key, hex) makes everything final. */
export const personal = (notary: string): LedgerProfile => ({ finality: notaryPolicy(notary) })

/** Most of the log's owners and admins make everything final: people who know each other. */
export const team = (): LedgerProfile => ({ finality: OWNERS })
const OWNERS = { signers: { roles: ['owner', 'admin'] }, quorum: 'majority' } as const

export interface CommitteeMember { readonly key: string; readonly weight?: number }
/**
 * The ledger is made final by members holding more than two thirds of the committee's weight;
 * members weighing less than a third in all may show different replicas different things without two
 * replicas deciding differently. The page's other domains stay with its owners. This is the preset
 * for value shared by people who do not trust one another. It refuses a committee that a single
 * member could break: fewer than four members, or one weighing a third or more.
 */
export function market(members: readonly CommitteeMember[]): LedgerProfile {
  const signers = members.map(m => ({ key: m.key, weight: m.weight ?? 1 })), total = signers.reduce((n, m) => n + m.weight, 0)
  const tolerated = Math.floor((total - 1) / 3)
  if (new Set(signers.map(m => m.key)).size !== signers.length) throw new Error('COMMITTEE_INVALID: a member is listed twice')
  if (signers.length < 4 || signers.some(m => m.weight > tolerated)) throw new Error('COMMITTEE_INVALID: one member could break it')
  return { finality: OWNERS, ledgerFinality: committeePolicy(signers, Math.floor(2 * total / 3) + 1) }
}
