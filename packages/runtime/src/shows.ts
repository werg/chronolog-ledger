import { encodeKernelCbor } from '@chronolog/peer-session'
import type { Path } from '@chronolog/peer-session/canonical'
import type { ShownWithKeys } from '@chronolog/peer-session/log-service'
import { readRows } from '@chronolog/peer-session/shown'
import { shownSize, toPathSteps, type ShownFrom, type ShownPart, type ShownZk } from '@chronolog-ledger/core'

const from = (of: ShownWithKeys['rows'][number]['of']): ShownFrom => {
  if (of === null) return { kind: 'none' }
  if (typeof of === 'string') return { kind: 'source', name: of }
  const [logId, domainId] = of
  if (logId === 'self') return { kind: 'self', domainId }
  return { kind: 'log', logId, domainId }
}

const ZK_SHAPES = ['seat', 'message', 'total', 'lasting', 'map_message', 'balance'] as const
function decodeZkPart(proof: readonly unknown[], taker: Path | null): ShownZk {
  const [, verifier, statement, , anchorPath] = proof as [string, string, Uint8Array, Uint8Array, Path, Uint8Array, Uint8Array | null]
  const shape = ZK_SHAPES[statement[0]!]
  if (shape === undefined) throw new Error('shown:form: invalid zk statement shape')
  const view = new DataView(statement.buffer, statement.byteOffset, statement.byteLength)
  let least = 0n
  for (let i = 11; i >= 0; i--) least = (least << 8n) | BigInt(statement[119 + i]!)
  return {
    verifier,
    shape,
    anchorPath: toPathSteps(anchorPath),
    depth: BigInt(statement[1]!),
    listRoot: statement.slice(3, 35),
    mark: statement.slice(35, 67),
    scope: statement.slice(67, 99),
    cohortsMask: view.getBigUint64(99, true),
    validAtMinute: BigInt(view.getUint32(107, true)),
    secretBeforeMinute: BigInt(view.getUint32(111, true)),
    memberSinceMaxMinute: BigInt(view.getUint32(115, true)),
    least,
    msgKind: BigInt(view.getUint32(131, true)),
    to: BigInt(view.getUint32(135, true)),
    purpose: statement.slice(139, 171),
    taken: taker ? toPathSteps(taker) : null,
  }
}

/** How many bytes these rows are once a ledger's program is given them: what a plan that shows them says in `shows`. It throws where the proof doesn't hold. */
export const showsOf = ({ rows }: Pick<ShownWithKeys, 'rows'>): number => shownSize(rows.map((part): ShownPart => {
  const of = from(part.of)
  const throughMs = part.of === null ? null : BigInt(Number.MAX_SAFE_INTEGER)
  if (Array.isArray(part.proof) && part.proof[0] === 'zk') {
    return { of, root: part.root, throughMs, rows: [], zk: decodeZkPart(part.proof, part.rows[0]?.taker ?? null) }
  }
  return {
    // Every time of day is as long as this one
    of, root: part.root, throughMs,
    rows: readRows(part, null).given.rows.map(({ path, found, value, taken }) => ({
      path: toPathSteps(path), taken: taken && toPathSteps(taken),
      value: found === false ? null : value instanceof Uint8Array ? value : encodeKernelCbor(value),
    })),
  }
}))
