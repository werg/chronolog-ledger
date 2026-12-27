/** The ledger's domain when none is named. */
export const LEDGER_DOMAIN = 'ledger'

/** Every topic of a ledger, by the names its program is bound to: one for each account, admitted module, asset, member of the log, program, row that was laid, and supply. */
export const LEDGER_TOPICS = ['account/*', 'admitted/*', 'asset/*', 'member/*', 'program/*', 'row/*', 'supply/*'] as const

/**
 * The work one entry may count that a log allows in a ledger's domain (`DomainOptions.factFuel`): the most Chronolog lets one say. How much a
 * transaction may count is the ledger's own rule (`LedgerConfig.maxFuel`), which can change, and the domain cannot.
 */
export const LEDGER_FACT_FUEL = 100_000_000

/**
 * The ledger's topics as a page declares them in its `domain.mjs`: a domain of their own, bound by an owner
 * once the log exists (`LedgerSession.bind`). The domain needs `factFuel: LEDGER_FACT_FUEL`: without it the ledger takes only small transactions.
 */
export const ledgerPageTopics = (domain = LEDGER_DOMAIN): Readonly<Record<string, { readonly module: null; readonly domain: string }>> =>
  Object.fromEntries(LEDGER_TOPICS.map(topic => [topic, { module: null, domain }]))
