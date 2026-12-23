import { array, bytes, decodeLedgerCbor, encodeLedgerCbor, expectTag, fixedBytes, toHex } from '@chronolog-ledger/core'
import { computeCasHashPure, createEmptyProllyTreeSync, getProllyEntrySync, mutateProllyTreeSync } from '@chronolog/prolly'
import { requireRule } from './rules.js'
import { MissingTableNode, TABLES_DOMAIN, type LedgerTablesBackend, type TableNode } from './state.js'

const utf8 = (s: string) => new TextEncoder().encode(s)
const text = (b: Uint8Array) => new TextDecoder('utf-8', { fatal: true }).decode(b)
const PREFIX = 'cas:sha256-', TREE = { keyMode: 'order-keyed', domain: TABLES_DOMAIN } as const

/** A node of the tables tree as Chronolog stores it: its bytes and the 32-byte hashes it links. */
export interface WitnessNode { bytes: Uint8Array; links: Uint8Array[] }
/** The nodes as `Evidence.witness` carries them. */
export const encodeNodes = (nodes: readonly WitnessNode[]): Uint8Array =>
  encodeLedgerCbor(array(nodes.map(n => array([bytes(n.bytes), ...n.links.map(l => bytes(fixedBytes(l)))]))))
export const decodeNodes = (raw: Uint8Array): WitnessNode[] => expectTag(decodeLedgerCbor(raw), 'array').items.map(n => {
  const [data, ...links] = expectTag(n, 'array').items.map(x => expectTag(x, 'bytes').value)
  if (!data) throw new TypeError('witness: node')
  return { bytes: data, links: links.map(l => fixedBytes(l)) }
})

/**
 * Tables computed here, over nodes that `source` hands out by hash and what is written over them, in
 * memory. Pure, so it runs in the reducer as in Node, and reads the same nodes wherever it runs. It
 * reads at most `limit` bytes of them, each once, and refuses the transition that asks for more.
 */
export function tablesOver(source: LedgerTablesBackend['node'], limit = Infinity): LedgerTablesBackend {
  const held = new Map<string, TableNode>()
  let left = limit
  const store = {
    getSync(hash: string) {
      const known = held.get(hash)
      if (known) return known
      const node = source(hash)
      if (!node) throw new MissingTableNode(hash)
      left -= node.bytes.length + 32 * node.links.length
      requireRule(left >= 0, 'bounds:not_checkable')
      held.set(hash, node)
      return node
    },
    putSync(bytes: Uint8Array, links: string[] = []) {
      const hash = computeCasHashPure(bytes, links)
      held.set(hash, { bytes, links })
      return hash
    },
  }, cas = store as unknown as Parameters<typeof getProllyEntrySync>[0]
  return {
    empty: () => PREFIX + createEmptyProllyTreeSync(cas, TREE),
    get(root, key) {
      const value = getProllyEntrySync(cas, root.slice(PREFIX.length), utf8(key))
      return value === null ? null : text(value)
    },
    mutate: (root, ops) => PREFIX + mutateProllyTreeSync(cas, root.slice(PREFIX.length), ops.map(op => op.type === 'set'
      ? { type: 'set' as const, key: utf8(op.key), value: utf8(op.value) } : { type: 'delete' as const, key: utf8(op.key) })),
    // The kernel never lists a table
    range: () => { throw new TypeError('tables over nodes: range') },
    node: hash => held.get(hash) ?? source(hash),
  }
}
/**
 * Tables that hold only the nodes of a witness, with no store of the replica's own behind them: that one
 * replica happens to hold a node the witness lacks makes no difference (`MissingTableNode`). A node is
 * known by the hash of its bytes and links, so a forged one is one nothing names.
 */
export function witnessTables(nodes: readonly WitnessNode[]): LedgerTablesBackend {
  const held = new Map(nodes.map(n => { const links = n.links.map(l => toHex(fixedBytes(l))); return [computeCasHashPure(n.bytes, links), { bytes: n.bytes, links }] }))
  return tablesOver(hash => held.get(hash) ?? null)
}
