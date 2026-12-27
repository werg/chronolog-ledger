import type { TopicOptions } from '@chronolog/peer-session'

/** Where a ledger stands in the tree of its log when nothing else is said: at the topic of this name. */
export const LEDGER_DOMAIN = 'ledger'

/** The kinds of topics that the ledger's program has, each `<kind>/<id>`: one for each account, admitted module, asset, member of the log, program, row that was laid, and supply. */
const KINDS = ['account', 'admitted', 'asset', 'member', 'program', 'row', 'supply'] as const

/** What the program of the ledger at `domain` is bound to: everything below it. At the root of a log that has other topics too, that is each kind by itself. */
export const ledgerTopics = (domain = LEDGER_DOMAIN): string[] => domain === '/' ? KINDS.map(kind => `${kind}/*`) : [`${domain}/*/*`]

/**
 * The work one entry may count that a log allows where a ledger stands (`TopicSettings.limits`): the most that Chronolog's runner gives one, at 10,000 instructions
 * each (`BATCH_LIMITS.maxGuard`). How much a transaction may count is the ledger's own rule (`LedgerConfig.maxFuel`).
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
