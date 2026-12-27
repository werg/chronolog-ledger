import { AUTHORITY_DOMAIN, encodeKernelCbor, type LogSession } from '@chronolog/peer-session'
import type { ShownWithKeys } from '@chronolog/peer-session/log-service'
import { readRows } from '@chronolog/peer-session/shown'
import { shownSize, toPathSteps, type SeatOpens, type ShownFrom } from '@chronolog-ledger/core'

/** The ledger's program takes no rows of another domain of its own log: it refuses the entry (`crates/ledger/src/imports.rs`). */
const from = (of: ShownWithKeys['rows'][number]['of']): ShownFrom => {
  if (of === null) return { kind: 'none' }
  if (typeof of === 'string') return { kind: 'source', name: of }
  const [logId, domainId] = of
  if (logId === 'self') throw new Error('shown:sibling_domain')
  return { kind: 'log', logId, domainId }
}

type Part = ShownWithKeys['rows'][number]
/** What the log says itself of who enters something. It shows for who pays, and nothing to the transaction. */
const isOwn = ({ of }: Part) => Array.isArray(of) && of[0] === 'self' && of[1] === AUTHORITY_DOMAIN
/** How many bytes these rows are once a ledger's program is given them: what a plan that shows them says in `shows`. It throws where the proof doesn't hold. */
export const showsOf = ({ rows }: Pick<ShownWithKeys, 'rows'>): number => shownSize(rows.filter(part => !isOwn(part)).map(part => {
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

/**
 * That this device is one of somebody in that audience of the log, by the newest state that enough of the log's signers signed: what it opens of their seat, and the rows for it. Null: nothing
 * signed says so yet. They sign once somebody asked them to, which this does, and then anew within a day. `throughMs`: the time of that state.
 */
export async function ownSeat(session: LogSession, audience: string): Promise<{ readonly opens: SeatOpens; readonly throughMs: number; readonly shown: ShownWithKeys } | null> {
  const said = await session.seatFor('self', [audience])
  if (said === null) return null
  const [seated] = said.says, [person] = seated?.relation === 'seated' ? seated.people : [], [part] = said.shown.rows
  // It is made for another log, whom the signers' votes come to with the log's steps. This one knows its own steps, and takes the votes alone
  const votes = (part?.word as readonly unknown[] | null | undefined)?.at(-1)
  if (!person || !part || !Array.isArray(votes) || votes[0] !== 'votes') return null
  const [, vote] = votes as [string, readonly [head: unknown, parts: readonly (readonly [part: readonly unknown[], ...unknown[]])[], ...unknown[]]], throughMs = vote[1].find(([p]) => p[0] === 'root')?.[0][1]
  if (typeof throughMs !== 'number') return null
  return { opens: { slots: person.slots, until: person.until, cohort: person.cohort }, throughMs, shown: { ...said.shown, rows: [{ ...part, of: ['self', AUTHORITY_DOMAIN], word: votes }] } }
}
