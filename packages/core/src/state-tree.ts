import { array, bytes, encodeLedgerCbor } from './cbor.js'
import { compareBytes, equalBytes, fixedBytes, fromHex, hashDomain, sha256, toHex } from './sha256.js'
import { FoldInterruptedError, type ProllyRoot } from './types.js'

export type TableEntry = readonly [key: Uint8Array, value: Uint8Array]
type Leaf = readonly [key: Uint8Array, digest: Uint8Array]
export interface ProllyProof {
  readonly domain: string
  readonly keyMode: 'hash-keyed'
  readonly key: Uint8Array
  readonly kind: 'inclusion' | 'absence'
  readonly valueBytes: Uint8Array | null
  /** The flat Phase 0 commitment requires the full ordered digest list. */
  readonly leaves: readonly Leaf[]
}
export interface ProofOptions {
  expectedKey: Uint8Array
  expectedDomain?: string
  expectedKeyMode?: 'hash-keyed'
}

function rootOf(leaves: readonly Leaf[]): ProllyRoot {
  if (leaves.length === 0) return null
  let previous: Uint8Array | undefined
  const items = leaves.map(([key, digest]) => {
    if (previous && compareBytes(previous, key) >= 0) throw new TypeError('non-increasing table keys')
    previous = key
    return array([bytes(key), bytes(fixedBytes(digest))])
  })
  return hashDomain('stateTable', encodeLedgerCbor(array(items)))
}

function commitments(entries: Iterable<TableEntry>): Leaf[] {
  return Array.from(entries, ([k, v]): Leaf => [new Uint8Array(k), sha256(v)])
    .sort(([a], [b]) => compareBytes(a, b))
}
export function tableRoot(entries: Iterable<TableEntry>): ProllyRoot {
  return rootOf(commitments(entries))
}
export function verifyProllyProof(root: ProllyRoot | string, proof: ProllyProof, options: ProofOptions): boolean {
  try {
    if (!equalBytes(options.expectedKey, proof.key) || proof.keyMode !== (options.expectedKeyMode ?? 'hash-keyed')
      || (options.expectedDomain !== undefined && proof.domain !== options.expectedDomain)) return false
    const actual = rootOf(proof.leaves)
    const expected = typeof root === 'string' ? fromHex(root) : root
    if (actual === null || expected === null) {
      if (actual !== expected) return false
    } else if (!equalBytes(actual, expected)) return false
    const found = proof.leaves.find(([k]) => equalBytes(k, options.expectedKey))
    if (proof.kind === 'absence') return !found && proof.valueBytes === null
    return proof.kind === 'inclusion' && found !== undefined && proof.valueBytes instanceof Uint8Array
      && equalBytes(found[1], sha256(proof.valueBytes))
  } catch {
    return false
  }
}

export class StateTable {
  protected readonly data = new Map<string, Uint8Array>()
  constructor(readonly domain = 'state', entries: Iterable<TableEntry> = []) {
    for (const [k, v] of entries) this.set(k, v)
  }
  get size(): number { return this.data.size }
  get root(): ProllyRoot { return tableRoot(this.entries()) }
  *entries(): IterableIterator<TableEntry> {
    for (const [k, v] of this.data) yield [fromHex(k), new Uint8Array(v)]
  }
  get(key: Uint8Array): Uint8Array | undefined {
    const v = this.data.get(toHex(key))
    return v && new Uint8Array(v)
  }
  has(key: Uint8Array): boolean { return this.get(key) !== undefined }
  set(key: Uint8Array, value: Uint8Array): this {
    this.data.set(toHex(key), new Uint8Array(value))
    return this
  }
  delete(key: Uint8Array): boolean { return this.data.delete(toHex(key)) }
  prove(key: Uint8Array): ProllyProof {
    const valueBytes = this.get(key) ?? null
    return { key: new Uint8Array(key), domain: this.domain, keyMode: 'hash-keyed',
      kind: valueBytes === null ? 'absence' : 'inclusion', valueBytes, leaves: commitments(this.entries()) }
  }
  clone(): StateTable { return new StateTable(this.domain, this.entries()) }
}

/** Storage availability is local. Clones share availability but have independent staged content. */
export class CasBackedTable extends StateTable {
  constructor(domain = 'state', entries: Iterable<TableEntry> = [], private readonly missing = new Set<string>()) {
    super(domain, entries)
  }
  injectMissing(hash: string | Uint8Array): void {
    this.missing.add(typeof hash === 'string' ? hash : toHex(hash))
  }
  injectMissingValue(key: Uint8Array): string {
    const value = super.get(key)
    if (!value) throw new RangeError('unknown key')
    const hash = toHex(sha256(value))
    this.injectMissing(hash)
    return hash
  }
  hydrate(hash: string | Uint8Array): void {
    this.missing.delete(typeof hash === 'string' ? hash : toHex(hash))
  }
  require(hash: Uint8Array): void {
    const id = toHex(hash)
    if (this.missing.has(id)) throw new FoldInterruptedError({ reason: 'missing-content', missing: [id] })
  }
  override get(key: Uint8Array): Uint8Array | undefined {
    const value = super.get(key)
    if (this.missing.size) {
      const root = this.root
      if (root) this.require(root)
      if (value) this.require(sha256(value))
    }
    return value
  }
  override clone(): CasBackedTable { return new CasBackedTable(this.domain, this.entries(), this.missing) }
}

/** Recommit a verified flat proof after point updates. Require an authenticated
 * opening for each changed key, and retain every unopened value digest. */
export function updateTableRoot(root: ProllyRoot, domain: string,
    changes: readonly { key: Uint8Array; proof: ProllyProof; value: Uint8Array | null }[]): ProllyRoot {
  if (!changes.length) return root
  const leaves = new Map<string, Leaf>()
  const seen = new Set<string>()
  for (const [i, { key, proof, value }] of changes.entries()) {
    const id = toHex(key)
    if (seen.has(id) || !verifyProllyProof(root, proof, { expectedKey: key, expectedDomain: domain }))
      throw new TypeError('invalid table update')
    if (!i) for (const leaf of proof.leaves) leaves.set(toHex(leaf[0]), leaf)
    seen.add(id)
    if (value === null) leaves.delete(id)
    else leaves.set(id, [key, sha256(value)])
  }
  return rootOf([...leaves.values()].sort(([a], [b]) => compareBytes(a, b)))
}
