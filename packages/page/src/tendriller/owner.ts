/** For whoever publishes a verified page (Tendriller): what its log is told, and what a log with money has from its beginning. */
import { LEDGER_FACT_FUEL, ledgerPageTopics } from '@chronolog-ledger/runtime/topics'
export { tell } from '@chronolog-ledger/ui/tendriller-owner'

/** The ledger's topics, for a page with a `currency`: a log gives them a domain and its fuel as it begins, and never after. */
export const ledgerTopics = Object.fromEntries(Object.entries(ledgerPageTopics()).map(([topic, is]) => [topic, { ...is, factFuel: LEDGER_FACT_FUEL }]))
