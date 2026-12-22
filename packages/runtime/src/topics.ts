/** The ledger's domain when none is named. */
export const LEDGER_DOMAIN = 'ledger'

/**
 * The ledger's topics as a page declares them in its `domain.mjs`: a domain of their own, bound by the
 * ledger itself once the log exists (its genesis names the log, so the page cannot bind them).
 */
export const ledgerPageTopics = (domain = LEDGER_DOMAIN) => ({ ledger: { module: null, domain }, effects: { module: null, domain } })
