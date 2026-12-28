import type { TopicOptions } from '@chronolog/peer-session'
import { topicIn } from '@chronolog-ledger/core'

/** Where a ledger stands in the tree of its log when nothing else is said: at the topic of this name. */
export const LEDGER_DOMAIN = 'ledger'

/**
 * What the rules of the ledger at `domain` are bound to (Spec 05 §1): `frozen/<id>`, which is theirs, and the money book at `book` with all below it: `book/<kind>/<id>`, and
 * `book/state/<id>/<place>/<name>` for the parts of a contract. The first stands for the rules, wherever one topic has to: it isn't in the book.
 */
export const ledgerTopics = (domain = LEDGER_DOMAIN): string[] =>
  domain === '/' ? ['frozen/*', 'book', 'book/*/*', 'book/*/*/*/*'] : [1, 2, 3, 5].map(parts => domain + '/*'.repeat(parts))
/** The money book of the ledger at `domain`, by its name in the log. Each entry stands there. */
export const bookOf = (domain: string): string => topicIn(domain, 'book')

/**
 * The work one entry may count that a log allows where a ledger stands (`TopicSettings.limits`): the most that Chronolog's runner gives one, at 10,000 instructions
 * each (`BATCH_LIMITS.maxGuard`). How much a transaction may count is the ledger's own rule (`RulesConfig.maxFuel`).
 */
export const LEDGER_FACT_FUEL = 858_993

/**
 * What a log sets so that a ledger can stand in it: `createLog({ finality: order, settings: ledgerSettings(order) })`. The ledger's topic gets a history of its
 * own, in `order`. What an entry may count only gets less on the way down the tree, so the root allows as much as the ledger needs; `root` is what else it sets.
 * A log can have several ledgers, each at a `domain` of its own. Whoever governs the log then binds each (`LedgerSession.bind`).
 */
export function ledgerSettings(order: NonNullable<TopicOptions['order']>, { domain = LEDGER_DOMAIN, root = {}, ...more }: Omit<TopicOptions, 'order' | 'limits'> & { readonly domain?: string; readonly root?: TopicOptions } = {}): Record<string, TopicOptions> {
  const own = { ...more, order, limits: { fuel: LEDGER_FACT_FUEL } }, over = { ...root, limits: { ...root.limits, fuel: LEDGER_FACT_FUEL } }
  return domain === '/' ? { '/': { ...over, ...own } } : { '/': over, [domain]: own }
}
