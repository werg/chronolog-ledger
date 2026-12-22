import { diffProllyTrees } from '@chronolog/peer-session'
import type { ContentAddressedStore } from '@chronolog/peer-session/kernel'
import { decodeVersionedObject, fromHex, toHex, type CasRef, type VersionedObject } from '@chronolog-ledger/core'
import { EMPTY_TABLES_ROOT, tableKey, type LedgerStateJson } from '@chronolog-ledger/ledger-program'
import { bareHash, readEntries } from './table-reads.js'

/** Which live objects to find. An object must match all that is given; nothing given is all of them. */
export interface ObjectFilter {
  /** Owned by this principal's key. What a contract holds for them is under `guard`. */
  readonly owner?: Uint8Array
  /** Held by this contract, such as `HOLD_REF`; its terms (`readHold`) say for whom. */
  readonly guard?: CasRef
  /** Capabilities over what this principal, or this object's account, owns: allowances and powers to act. */
  readonly grantor?: Uint8Array
}

const labels = (f: ObjectFilter) => [f.owner && 'owner/' + toHex(f.owner), f.guard && 'guard/' + toHex(f.guard[1]), f.grantor && 'grantor/' + toHex(f.grantor)].filter(x => x !== undefined)
function filed({ ownership, capability }: VersionedObject): string[] {
  const spec = capability?.spec
  return labels({ ...(ownership.kind === 'ownedByPrincipal' ? { owner: ownership.principalId } : 'predicateRef' in ownership ? { guard: ownership.predicateRef } : {}),
    ...(spec && 'grantor' in spec ? { grantor: spec.grantor } : {}) })
}
const PREFIX = tableKey('objects', '')

/**
 * This device's index of the ledger's live objects. It is not part of the ledger's state: it is made
 * from the tables and can be made again at any time. To follow a new state, whether the next one or
 * one that a late fact changed, it reads only what differs between the two trees.
 */
export class ObjectIndex {
  private at: LedgerStateJson | null = null
  private objects = new Map<string, VersionedObject>()
  private by = new Map<string, Set<string>>()
  private turn: Promise<unknown> = Promise.resolve()
  constructor(private readonly cas: ContentAddressedStore) {}

  /** The objects of `state` that match, by id. */
  find(state: LedgerStateJson, filter: ObjectFilter = {}): Promise<VersionedObject[]> {
    const found = this.turn.then(async () => { await this.follow(state); return this.match(filter) })
    this.turn = found.catch(() => {})
    return found
  }

  private match(filter: ObjectFilter): VersionedObject[] {
    const [first, ...rest] = labels(filter).map(l => this.by.get(l) ?? new Set<string>()).sort((a, b) => a.size - b.size)
    return [...first ?? this.objects.keys()].filter(id => rest.every(s => s.has(id))).sort().map(id => structuredClone(this.objects.get(id)!))
  }

  private async follow(state: LedgerStateJson) {
    const from = this.at
    if (from && from.tables === state.tables && !from.pending && !state.pending) return
    // Entries not in the tree yet are the genesis: that is read whole, as is the first state seen
    if (from && !from.pending && !state.pending && from.tables !== EMPTY_TABLES_ROOT && state.tables !== EMPTY_TABLES_ROOT) {
      const changes = await this.changes(from.tables, state.tables)
      if (changes) {
        this.at = null
        for (const [key, value] of changes) this.put(key, value)
        this.at = state
        return
      }
    }
    const all = await readEntries(this.cas, state, [PREFIX])
    this.at = null
    this.objects = new Map()
    this.by = new Map()
    for (const [key, value] of Object.entries(all)) this.put(key, value)
    this.at = state
  }

  /** What differs between two trees, or null when this device no longer holds the older one. */
  private async changes(from: string, to: string): Promise<[string, string | null][] | null> {
    const text = (b: Uint8Array) => new TextDecoder().decode(b)
    try {
      const { added, removed, changed } = await diffProllyTrees(this.cas, bareHash(from), bareHash(to))
      return [...removed.map(e => [text(e.key), null] as [string, null]), ...added.map(e => [text(e.key), text(e.value)] as [string, string]),
        ...changed.map(e => [text(e.key), text(e.newValue)] as [string, string])]
    } catch { return null }
  }

  private put(key: string, value: string | null) {
    if (!key.startsWith(PREFIX)) return
    const id = key.slice(PREFIX.length), old = this.objects.get(id)
    if (old) for (const l of filed(old)) { const s = this.by.get(l)!; s.delete(id); if (!s.size) this.by.delete(l) }
    this.objects.delete(id)
    if (value === null) return
    const object = decodeVersionedObject(fromHex(value))
    this.objects.set(id, object)
    for (const l of filed(object)) { const s = this.by.get(l); if (s) s.add(id); else this.by.set(l, new Set([id])) }
  }
}
