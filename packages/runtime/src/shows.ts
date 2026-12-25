import { encodeKernelCbor } from '@chronolog/peer-session'
import type { ShownWithKeys } from '@chronolog/peer-session/log-service'
import { readRows } from '@chronolog/peer-session/shown'
import { shownSize, toPathSteps, type ShownFrom } from '@chronolog-ledger/core'

/** How many bytes these rows are once a ledger's program is given them: what a plan that shows them says in `shows`. It throws where the proof doesn't hold. */
export const showsOf = ({ rows }: Pick<ShownWithKeys, 'rows'>): number => shownSize(rows.map(part => {
  const of: ShownFrom = part.of === null ? { kind: 'none' } : typeof part.of === 'string' ? { kind: 'source', name: part.of } : { kind: 'log', logId: part.of[0], domainId: part.of[1] }
  return {
    // Every time of day is as long as this one
    of, root: part.root, throughMs: part.of === null ? null : BigInt(Number.MAX_SAFE_INTEGER),
    rows: readRows(part, null).given.rows.map(({ path, found, value, taken }) => ({
      path: toPathSteps(path as (string | number | Uint8Array)[]), taken: taken && toPathSteps(taken as (string | number | Uint8Array)[]),
      value: found === false ? null : value instanceof Uint8Array ? value : encodeKernelCbor(value),
    })),
  }
}))
