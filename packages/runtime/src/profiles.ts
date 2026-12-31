import { bftPolicy, committeePolicy, crashQuorumPolicy, notaryPolicy, sequencerPolicy, type SettlementPolicy } from '@chronolog/peer-session'
import { principalOf } from '@chronolog/peer-session/canonical'
import { bears, enough } from './quorum.js'
import type { Confirms, LedgerLogOptions } from './replica.js'
import { governedBy } from './voters.js'

/**
 * Two presets for who makes a ledger final. Each is plain `createLedgerLog` settings to spread, and any
 * one of them can be replaced: `createLedgerLog({ creator, createdAtMs, ...members({ committee }) })`.
 * Writes show at once under both; these decide only what turns them final.
 *
 * `members` validate a ledger that stays in the order of its entries' own times. A payment is final after one exchange between them, or once they have
 * closed the time it lies in. `agreed` puts it on Chronolog's `settled-sequence` lane: its members agree on batches, so a payment is final
 * about a second after they have it, and nothing that comes later goes before it. The same members then make the log's
 * authority final, so the ledger waits for no one else; the page's other domains stay with its owners.
 */
export type LedgerProfile = Pick<LedgerLogOptions, 'finality' | 'ledgerFinality' | 'authorityFinality' | 'signers' | 'confirms'>

const OWNERS = { signers: { roles: ['owner', 'admin'] }, quorum: 'majority' } as const

export interface CommitteeMember { readonly key: string; readonly weight?: number }
/** Whoever orders a ledger has two keys: their device's, by which the log knows them, and one that orders and does nothing else (`LedgerSessionOptions.orderingKey`). Both in hex. */
export interface Orderer { readonly key: string; readonly orders: string }
/** Who validates a ledger (`members`). */
export type Validators =
  /** Whoever of them is there, on their own devices (Spec 10 §4). `first` begin, `governors` change the rules, and whoever `confirms` accounts lets people in. */
  | { readonly first: readonly string[]; readonly governors: readonly string[]; readonly confirms?: readonly Confirms[] } & MemberTimes
  /** These machines, by weight, of people who need not trust one another. */
  | { readonly committee: readonly CommitteeMember[] }
  /** One service or device everyone trusts (its public key, hex). */
  | { readonly one: string }
  /** Most of the log's owners and admins: people who know each other. */
  | { readonly owners: true }
/** How the members of a ledger who are there settle it (`members`). */
export interface MemberTimes {
  /** One in so many of all who are enrolled may lie, asleep or not (default: one in twenty). At least one, so there are never fewer than four voters. */
  readonly oneLiarIn?: number
  /** At most how many groups share the topics out once enough members are there (default: 1). */
  readonly groups?: number
  /** Everything that came by then is settled for good at the multiples of this, in ms (default: a minute). No payment waits for it: a new device starts there, and what is signed for others covers it. */
  readonly closingEveryMs?: number
}
/**
 * The members validate the ledger themselves, whoever of them is there: nobody orders it, and there is no list of those who do. Everybody who holds the role
 * `VOTER`, belongs to an account and is there votes for an hour at a time, one vote a person, on their own devices (Spec 10 §4). Once they are many, each
 * payment is decided by a drawn part of them. `first` (devices, in hex; at least four) vote until those who are there settle that for the first time, and
 * are to be of four people who hold `VOTER`, too.
 *
 * `governors` (devices, in hex) are another list, which nothing makes of the voters: more than two thirds of them together change the rules and the program
 * (`governedBy`). To vote gives nobody a say in that, and to govern gives nobody a vote. Whoever `confirms` accounts lets people in, each account with
 * one vote and nobody asked; without them the governors let everybody in.
 *
 * Or fixed machines do. A `committee` settles both the ledger and the log's authority with more than two thirds of its weight (leaving unrelated domains with the
 * owners); members weighing less than a third in all may show different replicas different things without two replicas deciding differently. It refuses one that a
 * single member could break: fewer than four members, or one weighing a third or more. Nobody governs such a ledger alone, its owner included (`governedBy`).
 * `one` machine or the `owners` are for people who trust them, and they make all of the log's domains final.
 */
export function members(who: Validators): LedgerProfile {
  if ('one' in who) return { finality: notaryPolicy(who.one) }
  if ('owners' in who) return { finality: OWNERS }
  if (!('committee' in who)) return present(who)
  const { signers, quorum } = byzantine(who.committee)
  const committee = committeePolicy(signers, quorum)
  return { finality: OWNERS, authorityFinality: committee, ledgerFinality: committee, signers: governedBy(who.committee.map(m => principalOf(m.key))) }
}
function present({ first, governors, confirms, oneLiarIn = 20, groups, closingEveryMs }: Extract<Validators, { readonly first: unknown }>): LedgerProfile {
  if (distinct(first.map(key => ({ key }))).length < 4 || distinct(governors.map(key => ({ key }))).length === 0) throw new Error('COMMITTEE_INVALID: it takes four voters to begin, and governors')
  const ids = first.map(principalOf), signers = { keys: ids, present: { oneLiarIn, ...(groups !== undefined && { groups }) } }, ledger: SettlementPolicy = { signers, settles: 'topics', ...(closingEveryMs !== undefined && { closingEveryMs }) }
  return { finality: OWNERS, authorityFinality: { signers }, ledgerFinality: ledger, signers: governedBy(governors.map(principalOf)), ...(confirms && { confirms }) }
}
/** The role of whoever may vote on a ledger that its `members` settle, besides reading and paying: a log with such a ledger has it from its start. */
export const VOTER = 'voter'

/** The same members by the keys they order with. */
const ordering = <T extends Orderer>(members: readonly T[]) => members.map(({ orders, ...m }) => ({ ...m, key: orders }))
function byzantine(members: readonly CommitteeMember[]) {
  const signers = distinct(members)
  if (signers.length < 4) throw new Error('COMMITTEE_INVALID: a Byzantine committee takes at least four members')
  const total = signers.reduce((n, m) => n + m.weight, 0)
  if (!Number.isSafeInteger(total) || total > Math.floor(Number.MAX_SAFE_INTEGER / 2)) throw new Error('COMMITTEE_INVALID: weights are too large')
  const tolerated = bears(total)
  if (signers.some(m => m.weight > tolerated)) throw new Error('COMMITTEE_INVALID: one member could break it')
  return { signers, quorum: enough(total) }
}
function distinct(members: readonly CommitteeMember[]) {
  if (new Set(members.map(m => m.key)).size !== members.length) throw new Error('COMMITTEE_INVALID: a member is listed twice')
  return members.map(m => {
    const weight = m.weight ?? 1
    if (!Number.isSafeInteger(weight) || weight < 1) throw new Error('COMMITTEE_INVALID: member weight must be a positive integer')
    return { key: m.key, weight }
  })
}

/** How long the members of an ordered ledger wait, in ms. */
export interface OrderingTimes {
  /**
   * How long the members wait, after the last entry they heard of, for changes of the log's authority (a role, a grant) that are still on
   * their way. A later one is written again and counts from then on. No payment waits for it, unless such a change is there that it would come out otherwise by.
   */
  readonly quietMs?: number
  /** The least time between two batches. */
  readonly intervalMs?: number
  /**
   * How long a payment has to reach the members, from the time its payer dated it. A later one doesn't count, and the payer's device writes it
   * again. Whoever withdraws one waits this long to be certain that it doesn't count.
   */
  readonly windowMs?: number
}
function times({ quietMs = 500, intervalMs = 250, windowMs = 600_000 }: OrderingTimes) {
  // A batch goes by an authority from no longer ago than `windowMs`, and that is closed `quietMs` after an entry: with a shorter window none would come after a pause
  if (windowMs <= quietMs) throw new Error('ORDERING_TIMES_INVALID: windowMs must be longer than quietMs')
  return { authority: { quietMs, intervalMs }, batches: { windowMs, intervalMs, maxFutureSkewMs: 2_000 } }
}
// `maxFutureSkewMs`: a member that dates its batch ahead holds the next one up until then, and Chronolog's own bound is a minute

/**
 * Members agree on the order of the ledger. By default they need not trust one another: it takes more than two thirds of the weight to settle anything, members
 * weighing less than a third in all can neither stop it nor have two replicas settle different things, and the members also govern it, as a `committee` does.
 *
 * - *One machine* everyone trusts orders it alone. While it is away nothing turns final. With
 *   two `keepers` (a second machine, and a key the owner keeps offline) any two of the three close the log's
 *   authority, so that another orderer can be named when this one is lost. Without them its loss is the end.
 * - *Several of which none lies* (`mayLie: false`), such as machines of people who trust one another: it goes on while most of them
 *   run, and one that lies can break it. They count alike, since this order knows no weights.
 */
export function agreed(orderers: readonly (Orderer & CommitteeMember)[], { mayLie = true, keepers, ...options }: OrderingTimes & { readonly mayLie?: boolean; readonly keepers?: readonly [string, string] } = {}): LedgerProfile {
  const [first] = orderers
  if (first && orderers.length === 1) {
    const { authority, batches } = times({ quietMs: 250, ...options })
    return { finality: OWNERS, authorityFinality: keepers ? committeePolicy(distinct([first.key, ...keepers].map(key => ({ key }))), 2, authority) : notaryPolicy(first.key, authority),
      ledgerFinality: sequencerPolicy(first.orders, batches) }
  }
  if (keepers) throw new Error('COMMITTEE_INVALID: only one orderer alone has keepers')
  const { authority, batches } = times(options)
  if (mayLie) {
    const { signers, quorum } = byzantine(orderers)
    return { finality: OWNERS, authorityFinality: committeePolicy(signers, quorum, authority), ledgerFinality: bftPolicy(distinct(ordering(orderers)), batches), signers: governedBy(orderers.map(m => principalOf(m.key))) }
  }
  const signers = distinct(orderers.map(({ key }) => ({ key })))
  if (signers.length < 3) throw new Error('COMMITTEE_INVALID: one member away would stop it')
  return { finality: OWNERS, authorityFinality: committeePolicy(signers, 'majority', authority), ledgerFinality: crashQuorumPolicy(distinct(ordering(orderers)).map(m => m.key), batches) }
}
