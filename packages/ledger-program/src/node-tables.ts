import {
  createEmptyProllyTreeSync, getProllyEntrySync, mutateProllyTreeSync, rangeProllyEntriesSync,
} from '@chronolog/peer-session'
import { ContentAddressedStore, MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { TABLES_DOMAIN, type LedgerTablesBackend } from './state.js'

const utf8 = (s: string) => new TextEncoder().encode(s)
const text = (b: Uint8Array) => new TextDecoder('utf-8', { fatal: true }).decode(b)
const bare = (root: string) => root.startsWith('cas:sha256-') ? root.slice('cas:sha256-'.length) : root
const ref = (hash: string) => 'cas:sha256-' + hash
const TREE = { keyMode: 'order-keyed', domain: TABLES_DOMAIN } as const

/** A node the backing store does not hold (a witness that omits one). */
export class MissingTableNode extends Error {
  constructor(readonly hash: string) {
    super('ledger tables: missing CAS node ' + hash)
    this.name = 'MissingTableNode'
  }
}

/**
 * The ledger tables over Chronolog's prolly (`@chronolog/peer-session`, the code the
 * `chronolog:prolly` builtin runs) and a CAS: Node's backing for the kernel, witnesses and tests.
 * A node the store lacks throws `MissingTableNode`, never a host fault of the kernel's.
 */
export function prollyTablesBackend(cas: ContentAddressedStore = new ContentAddressedStore({ store: new MemoryBytesStore() })): LedgerTablesBackend & { readonly cas: ContentAddressedStore } {
  const onMissingCas = (hash: string): never => { throw new MissingTableNode(hash) }
  return {
    cas,
    empty: () => ref(createEmptyProllyTreeSync(cas, TREE)),
    get(root, key) {
      const value = getProllyEntrySync(cas, bare(root), utf8(key), { onMissingCas })
      return value === null ? null : text(value)
    },
    mutate(root, ops) {
      return ref(mutateProllyTreeSync(cas, bare(root), ops.map(op => op.type === 'set'
        ? { type: 'set' as const, key: utf8(op.key), value: utf8(op.value) }
        : { type: 'delete' as const, key: utf8(op.key) }), { onMissingCas }))
    },
    range(root, prefix) {
      // Keys are ASCII table names and hex: the prefix's successor bounds the scan
      const bounds = prefix === '' ? {} : { start: utf8(prefix),
        end: utf8(prefix.slice(0, -1) + String.fromCharCode(prefix.charCodeAt(prefix.length - 1) + 1)) }
      return rangeProllyEntriesSync(cas, bare(root), { ...bounds, onMissingCas }).map(e => ({ key: text(e.key), value: text(e.value) }))
    },
  }
}
