import { encodeLedgerCbor, MAX_CBOR_BYTES, MAX_CBOR_DEPTH, text, toCbor } from './cbor.js'
import { compareBytes } from './ids.js'
import type { Definition } from './transition.js'
import type { Bytes32 } from './types.js'
import { u256ToBytes, type U256 } from './u256.js'

/**
 * What stands in a genesis for something that only the log decides (Spec 05 §4). So the same bytes are right in
 * every log, and an app can ship them.
 */
export class GenesisName {
  private constructor(readonly parts: readonly (string | number)[]) {}
  static readonly log = new GenesisName(['log'])
  /** The principal whose key made the log. */
  static readonly creator = new GenesisName(['creator'])
  static readonly domain = new GenesisName(['domain'])
  /** Thing `i` of the genesis, which is also whose account it is. */
  static thing(i: number) { return new GenesisName(['thing', i]) }
  static resource(j: number) { return new GenesisName(['resource', j]) }
}
type Id = Bytes32 | GenesisName
export interface GenesisForm {
  /** Programs in their canonical bytes. */
  readonly programs?: readonly Uint8Array[]
  readonly resources?: readonly (Pick<Definition, 'kind' | 'displayDecimals' | 'maxSupply' | 'mintedBy'> & { readonly issuer: Id; readonly salt: Id; readonly metadataDigest: Id; readonly freezer?: Id | null })[]
  /** So much of an asset, or one `unit` of a collection. */
  readonly accounts?: readonly { readonly owner: Id; readonly resourceId: Id; readonly amount: U256; readonly unit?: Id | null }[]
  /** Things, each with what stands in its state from the start: a value and not its bytes, so that names can stand in it. Amounts in it are 32 bytes. */
  readonly things?: readonly { readonly program: Bytes32; readonly state?: readonly { readonly key: Uint8Array; readonly value: unknown }[] }[]
}

/** The head of an array or map, and the tag around a name: `LEDG`. */
function head(major: number, n: number): Uint8Array {
  if (n < 24) return Uint8Array.of(major << 5 | n)
  const width = n < 0x100 ? 1 : n < 0x10000 ? 2 : 4, out = new Uint8Array(1 + width)
  out[0] = major << 5 | 23 + (width === 4 ? 3 : width)
  for (let i = 0; i < width; i++) out[width - i] = n / 2 ** (8 * i) & 255
  return out
}
const NAME = head(6, 0x4c454447)

function write(x: unknown, out: Uint8Array[], depth: number): void {
  if (depth > MAX_CBOR_DEPTH) throw new RangeError('CBOR depth')
  if (x instanceof GenesisName) out.push(NAME, encodeLedgerCbor(toCbor(x.parts)))
  else if (Array.isArray(x)) {
    out.push(head(4, x.length))
    for (const item of x) write(item, out, depth + 1)
  } else if (x !== null && typeof x === 'object' && !(x instanceof Uint8Array)) {
    // Shorter keys first, then by their bytes: the order of the encoded texts
    const fields = Object.entries(x).map(([k, v]) => [encodeLedgerCbor(text(k)), v as unknown] as const).sort(([a], [b]) => compareBytes(a, b))
    out.push(head(5, fields.length))
    for (const [k, v] of fields) {
      out.push(k)
      write(v, out, depth + 1)
    }
  } else out.push(encodeLedgerCbor(toCbor(x)))
}
const amount = (n: U256 | null) => n === null ? null : u256ToBytes(n)

/** The bytes of a genesis. Whether a ledger starts from them is for the rules to say. */
export function encodeGenesis(form: GenesisForm): Uint8Array {
  const out: Uint8Array[] = []
  write({
    things: (form.things ?? []).map(t => ({ program: t.program, state: [...t.state ?? []].sort((a, b) => compareBytes(a.key, b.key)) })),
    programs: form.programs ?? [], resources: (form.resources ?? []).map(r => ({ ...r, freezer: r.freezer ?? null, maxSupply: amount(r.maxSupply) })),
    accounts: (form.accounts ?? []).map(a => ({ ...a, unit: a.unit ?? null, amount: amount(a.amount) })),
  }, out, 0)
  const size = out.reduce((n, part) => n + part.length, 0), bytes = new Uint8Array(size)
  if (size > MAX_CBOR_BYTES) throw new RangeError('CBOR byte cap')
  // One by one: a call takes only so many arguments, and a genesis may hold many accounts
  let at = 0
  for (const part of out) { bytes.set(part, at); at += part.length }
  return bytes
}
