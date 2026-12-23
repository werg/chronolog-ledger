import {
  createEmptyProllyTreeSync, getProllyEntrySync, mutateProllyTreeSync, rangeProllyEntriesSync,
} from '@chronolog/peer-session'
import { ContentAddressedStore, MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { fromHex } from '@chronolog-ledger/core'
import { LEDGER_STATE_FORMAT, LedgerState, MissingTableNode, TABLES_DOMAIN, type LedgerTablesBackend } from './state.js'
import type { WitnessNode } from './witness-tables.js'

const utf8 = (s: string) => new TextEncoder().encode(s)
const text = (b: Uint8Array) => new TextDecoder('utf-8', { fatal: true }).decode(b)
const bare = (root: string) => root.startsWith('cas:sha256-') ? root.slice('cas:sha256-'.length) : root
const ref = (hash: string) => 'cas:sha256-' + hash
const TREE = { keyMode: 'order-keyed', domain: TABLES_DOMAIN } as const

/**
 * The ledger tables over Chronolog's prolly (`@chronolog/peer-session`, the code the
 * `chronolog:prolly` builtin runs) and a CAS: Node's backing for the kernel, witnesses and tests.
 * A node the store lacks throws `MissingTableNode`, never a host fault of the kernel's.
 */
export function prollyTablesBackend(cas: ContentAddressedStore = new ContentAddressedStore({ store: new MemoryBytesStore() })): LedgerTablesBackend & { readonly cas: ContentAddressedStore } {
  const onMissingCas = (hash: string): never => { throw new MissingTableNode(hash) }
  return {
    cas,
    node: hash => cas.getSync(hash) ?? null,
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

/** A CAS view that records every node a synchronous prolly walk reads. */
function recording(cas: ContentAddressedStore) {
  const read = new Map<string, WitnessNode>()
  const store = new Proxy(cas, {
    get(target, name) {
      if (name === 'getSync') {
        return (hash: string, partition?: Parameters<ContentAddressedStore['getSync']>[1]) => {
          const node = target.getSync(hash, partition)
          if (node !== null) read.set(hash, { bytes: new Uint8Array(node.bytes), links: node.links.map(fromHex) })
          return node
        }
      }
      const value = Reflect.get(target, name, target) as unknown
      return typeof value === 'function' ? (value as (...args: unknown[]) => unknown).bind(target) : value
    },
  })
  return { store, read }
}
/** The nodes `read` reads from `state`'s tables, by hash: with them alone it can be repeated (`witnessTables`). */
export function recordReads(state: LedgerState, read: (tables: LedgerState) => void): WitnessNode[] {
  const backend = state.backend as Partial<ReturnType<typeof prollyTablesBackend>>
  if (!(backend.cas instanceof ContentAddressedStore)) throw new TypeError('witness: the state is not over a prolly CAS')
  const { store, read: nodes } = recording(backend.cas)
  read(new LedgerState(state.logId, state.domainId, { format: LEDGER_STATE_FORMAT, tables: state.fork().tablesRoot() }, prollyTablesBackend(store)))
  return [...nodes.entries()].sort(([a], [b]) => a < b ? -1 : a > b ? 1 : 0).map(([, node]) => node)
}
