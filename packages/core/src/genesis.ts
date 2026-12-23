import { encodeLedgerCbor, MAX_CBOR_BYTES, MAX_CBOR_DEPTH, text, toCbor } from './cbor.js'
import { compareBytes, concatBytes } from './ids.js'
import type { Capability, ResourceDescriptor } from './transition.js'
import type { Bytes32, CasRef } from './types.js'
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
  /** SHA-256 of the domain's id, as contracts keep it. */
  static readonly domainHash = new GenesisName(['domainHash'])
  static object(i: number) { return new GenesisName(['object', i]) }
  /** The principal of the accounts of genesis object `i`. */
  static account(i: number) { return new GenesisName(['account', i]) }
  static resource(j: number) { return new GenesisName(['resource', j]) }
}
type Id = Bytes32 | GenesisName
/** The same shape with a name wherever an id may stand. */
type Named<T> = T extends Uint8Array ? T | GenesisName : T extends readonly (infer X)[] ? readonly Named<X>[]
  : T extends object ? { readonly [K in keyof T]: Named<T[K]> } : T
export interface GenesisForm {
  /** Programs in their canonical bytes. */
  readonly programs?: readonly Uint8Array[]
  readonly resources?: readonly (Named<Pick<ResourceDescriptor, 'salt' | 'metadataDigest'>> & { readonly issuer: Id; readonly policyPredicateRef: CasRef | null }
    & Pick<ResourceDescriptor, 'kind' | 'displayDecimals' | 'maxSupply' | 'supplyPolicy'>)[]
  readonly accounts?: readonly { readonly owner: Id; readonly resourceId: Id; readonly amount: U256 }[]
  readonly objects?: readonly {
    /** A value and not its bytes, so that names can stand in it. Amounts in it are 32 bytes. */
    readonly datum: unknown
    readonly ownership: { readonly kind: 'immutable' } | { readonly kind: 'ownedByPrincipal'; readonly principalId: Id }
      | { readonly kind: 'ownedByPredicate'; readonly predicateRef: CasRef; readonly paramsDigest: Id; readonly checkOnInit: boolean }
      | { readonly kind: 'sharedByPredicate'; readonly domainId: GenesisName | string; readonly predicateRef: CasRef; readonly paramsDigest: Id }
    readonly resources?: readonly ({ readonly resourceId: Id; readonly amount: U256 } | { readonly resourceId: Id; readonly units: readonly Id[] })[]
    readonly capability?: Named<Capability> | null
  }[]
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
  const limits = (c: Named<Capability>) => ({ ...c.limits, total: amount(c.limits.total), perTx: amount(c.limits.perTx),
    period: c.limits.period && { ...c.limits.period, amount: amount(c.limits.period.amount) } })
  const out: Uint8Array[] = []
  write({
    programs: form.programs ?? [], resources: (form.resources ?? []).map(r => ({ ...r, maxSupply: amount(r.maxSupply) })),
    accounts: (form.accounts ?? []).map(a => ({ ...a, amount: amount(a.amount) })),
    objects: (form.objects ?? []).map(o => ({ ...o, resources: (o.resources ?? []).map(r => 'amount' in r ? { ...r, amount: amount(r.amount) } : r),
      capability: o.capability ? { ...o.capability, limits: limits(o.capability) } : null })),
  }, out, 0)
  const bytes = concatBytes(...out)
  if (bytes.length > MAX_CBOR_BYTES) throw new RangeError('CBOR byte cap')
  return bytes
}
