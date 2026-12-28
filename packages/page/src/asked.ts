/** What a page asks the approval window with (`approval.ts` is the window's side). */
import type { Path } from '@chronolog/peer-session/canonical'
import type { ShownWithKeys } from '@chronolog/peer-session/log-service'
import { fromHex, rowKey, treeRowPath, type Definition } from '@chronolog-ledger/core'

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
  /** What is to be signed, in the bytes that are: the `Deal`, and the `Own` that the ledger's rules are told beside it. */
  readonly deal: Uint8Array
  readonly own: Uint8Array
  readonly assets: readonly AssetNamed[]
  /** The rows that it takes from, where some were laid (`LogApplicationSession.show`). */
  readonly rows: ShownWithKeys | null
  /** What the page calls somebody, by their id (hex). The window shows it as the page's words. */
  readonly names?: Readonly<Record<string, string>>
}

/** Where a row that was laid stands in the state of the log whose ledger is at `domain`, as `LogApplicationSession.show` names it. */
export const rowPath = (domain: string, id: string): Path => treeRowPath(domain, rowKey(fromHex(id)))
