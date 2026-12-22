import { getProllyEntry, rangeProllyEntries } from '@chronolog/peer-session'
import type { ContentAddressedStore } from '@chronolog/peer-session/kernel'
import { EMPTY_TABLES_ROOT, type LedgerStateJson } from '@chronolog-ledger/ledger-program'

const utf8 = (s: string) => new TextEncoder().encode(s), text = (b: Uint8Array) => new TextDecoder().decode(b)
/** A `cas:sha256-` reference's hash. */
export const bareHash = (ref: string) => ref.slice('cas:sha256-'.length)

/**
 * Entries of a ledger state by their keys (`tableKey`): each of `wanted` is one key, or a whole table
 * when it ends in `/`. Reads through the content store to what is only on disk, as after an app was
 * opened again. (`prollyTablesBackend`, which the kernel needs, sees only what is in memory.)
 */
export async function readEntries(cas: ContentAddressedStore, state: LedgerStateJson, wanted: readonly string[]): Promise<Record<string, string>> {
  const pending = state.pending ?? {}, root = bareHash(state.tables), found: Record<string, string> = {}
  // A replica's store need not hold the empty tree
  const empty = state.tables === EMPTY_TABLES_ROOT
  await Promise.all(wanted.map(async key => {
    if (key.endsWith('/')) {
      if (!empty) for (const e of await rangeProllyEntries(cas, root, { start: utf8(key), end: utf8(key.slice(0, -1) + '0') })) found[text(e.key)] = text(e.value)
      return
    }
    const value = empty ? null : await getProllyEntry(cas, root, utf8(key))
    if (value) found[key] = text(value)
  }))
  for (const [key, value] of Object.entries(pending)) if (wanted.some(w => w === key || w.endsWith('/') && key.startsWith(w))) found[key] = value
  return found
}
