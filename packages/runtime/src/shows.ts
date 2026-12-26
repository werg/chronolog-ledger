import { encodeKernelCbor } from '@chronolog/peer-session'
import type { ShownWithKeys } from '@chronolog/peer-session/log-service'
import { readRows } from '@chronolog/peer-session/shown'
import { shownSize, toPathSteps, type ShownFrom } from '@chronolog-ledger/core'

/** The ledger's program takes no rows of another domain of its own log: it refuses the entry (`crates/ledger/src/imports.rs`). */
const from = (of: ShownWithKeys['rows'][number]['of']): ShownFrom => {
  if (of === null) return { kind: 'none' }
  if (typeof of === 'string') return { kind: 'source', name: of }
  const [logId, domainId] = of
  if (logId === 'self') throw new Error('shown:sibling_domain')
  return { kind: 'log', logId, domainId }
}

/** How many bytes these rows are once a ledger's program is given them: what a plan that shows them says in `shows`. It throws where the proof doesn't hold. */
export const showsOf = ({ rows }: Pick<ShownWithKeys, 'rows'>): number => shownSize(rows.map(part => {
  const of = from(part.of)
  return {
    // Every time of day is as long as this one
    of, root: part.root, throughMs: part.of === null ? null : BigInt(Number.MAX_SAFE_INTEGER),
    rows: readRows(part, null).given.rows.map(({ path, found, value, taken }) => ({
      path: toPathSteps(path as (string | number | Uint8Array)[]), taken: taken && toPathSteps(taken as (string | number | Uint8Array)[]),
      value: found === false ? null : value instanceof Uint8Array ? value : encodeKernelCbor(value),
    })),
  }
}))
