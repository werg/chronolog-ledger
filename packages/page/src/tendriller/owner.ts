/** For whoever publishes a verified page (Tendriller): what its log is told, and what a log with money has from its beginning. */
import { ledgerSettings } from '@chronolog-ledger/runtime/topics'
import { tell as tellApp, type Files, type Told } from '@chronolog/ui/tendriller/owner'
import type { UiTheme } from '@chronolog/ui/web/theme'
import type { Verified } from './worker.js'

export type { Told, UiTheme }
/** `ledger`: rules.wasm and book.wasm, and account.wasm for paying up to so much a day without a passkey. */
export interface MoneyFiles extends Omit<Files, 'more'> { readonly ledger?: { readonly rules: Uint8Array; readonly book: Uint8Array; readonly accounts: Uint8Array } }

/** `currency`: for an app with money. The owner begins the ledger in the page, on a sheet of the Guard's. Until then its programs only lie there. */
export async function tell({ currency, ...verified }: Verified & { readonly theme?: UiTheme }, { ledger, ...files }: MoneyFiles): Promise<Told> {
  if (currency === undefined) return await tellApp(verified, files)
  if (!ledger) throw new Error('A page with money needs the ledger\'s programs')
  return await tellApp(verified, { ...files, more: { 'verified/ledger': ledger.rules, 'verified/book': ledger.book, 'verified/accounts': ledger.accounts } })
}

/** What the log of a page with a `currency` sets (`settings`): a place for its ledger. `order`: as the page's log orders the rest. */
export const moneySettings = (order: Parameters<typeof ledgerSettings>[0]) => ledgerSettings(order)
