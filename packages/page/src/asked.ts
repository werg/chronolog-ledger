/** What a page asks the approval window with (`approval.ts` is the window's side). */
import type { ShownWithKeys } from '@chronolog/peer-session/log-service'
import { fromHex, rowKey, statePath, type Cost, type Definition } from '@chronolog-ledger/core'

/** The kind under which a page asks for it (`ApprovalWindow.request`). */
export const TRANSACTION = 'transaction'
/** An asset that a transaction is about: its definition, and which unit of it where it is a collection. */
export interface AssetNamed { readonly definition: Definition; readonly unit?: Uint8Array | null; /** What its issuer called it when they made it (`asset`), or else what the page calls it. */ readonly name?: string }
/** What a page asks with. */
export interface TransactionAsked {
  /** Who began the ledger's log: the person's key there hangs on it. */
  readonly creator: string
  /** Whose signature it is to be: the key that the window gave the page (`ApprovalWindow.key`). */
  readonly who: Uint8Array
  /** The transaction (`IntentBody`). */
  readonly body: Uint8Array
  readonly assets: readonly AssetNamed[]
  /** The rows that it takes from, where some were laid (`LogApplicationSession.show`). */
  readonly rows: ShownWithKeys | null
  /**
   * What it costs at most to enter it, which the window shows as the page's words. The signature given there is not for that: it is paid from the account of the page's own key,
   * which the page can spend from without the window.
   */
  readonly cost?: Cost | null
  /** What the page calls somebody, by their id (hex). The window shows it as the page's words. */
  readonly names?: Readonly<Record<string, string>>
}

/** Where a row that was laid stands in the ledger's whole state, as `LogApplicationSession.show` names it. */
export const rowPath = (id: string): [string, string, Uint8Array] => ['tree', ...statePath(rowKey(fromHex(id)))]
