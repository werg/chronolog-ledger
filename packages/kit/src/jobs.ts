import { codec, concatBytes, fromHex, rowId, toHex, utf8, type LaidRow, type Of } from '@chronolog-ledger/core'
import { accountOf, type Sum } from './accounts.js'
import type { Asking, IntentPlan, Party, Thing } from './intent.js'
import { capture, hold, type LyingRow, type Until } from './rows.js'

/**
 * What somebody is to do outside the ledger, such as pay out money in the bank or send a parcel (`crates/contracts/jobs`, Spec 15 §1). Each job is a row that stands until its keeper
 * says it is done. What is paid for it lies in a row of its own for the keeper (`hold`): they take it when they are done, or it is the other's again on the day it ends.
 *
 * A keeper lists the jobs with `stateOf` and `openJobs`, and **does one only once `readFinal` shows it**, and the row with its money too: before, an entry can still fall away.
 * One who stops between doing a job and saying so finds it again. So `jobReference` goes along to whatever does it, such as a bank that takes each reference once.
 */
const { choice, id, list, raw: bytes, record } = codec
export const Desk = record({ keeper: id })
export type Desk = Of<typeof Desk>
export const Job = record({ tx: id, from: id, what: bytes })
export type Job = Of<typeof Job>
const DeskWish = choice({ begin: { keeper: id }, order: { name: id, what: bytes, asker: id }, done: { names: list(id) } })
export const DESK_KEY = utf8('desk'), JOB_PREFIX = utf8('job/')
export const openJobKey = (name: Uint8Array): Uint8Array => concatBytes(JOB_PREFIX, name)
/** At most so many are done in one entry. */
export const MAX_DONE = 15

/** A list of jobs for `keeper`: a person, or an account that several decide about. */
export const newDesk = (program: Uint8Array, keeper: Uint8Array): IntentPlan =>
  ({ asks: [{ thing: null, program, input: DeskWish.encode({ kind: 'begin', keeper }), reads: [DESK_KEY] }] })
const at = (desk: Thing, wish: Of<typeof DeskWish>, names: readonly Uint8Array[], more: Partial<Asking>): Asking =>
  ({ ...desk, input: DeskWish.encode(wish), reads: [DESK_KEY, ...names.map(openJobKey)], ...more })
const wordOf = (by: Party): Partial<Asking> => by instanceof Uint8Array ? { signers: [by] } : { after: [by] }

export interface Order {
  readonly from: Party
  /** At most 1024 bytes, for the keeper to read. */
  readonly what: Uint8Array
  /** What the keeper may have for it, and the day from which it is `from`'s again. */
  readonly pays?: { readonly sum: Sum; readonly until: Until }
  /** 32 random bytes, made up where nothing is said. */
  readonly name?: Uint8Array
}
/** Have something done by whoever keeps `desk`. */
export function orderJob(desk: Thing, { keeper }: Desk, { from, what, pays, name = crypto.getRandomValues(new Uint8Array(32)) }: Order): IntentPlan {
  const ask = at(desk, { kind: 'order', name, what, asker: accountOf(from) }, [name], wordOf(from))
  return { ...pays && hold({ from, to: keeper, ...pays }), asks: [ask] }
}
/** What stands on a desk, of all that its state holds (`LedgerSession.stateOf`), by name (hex). */
export function openJobs(state: ReadonlyMap<string, Uint8Array>): Map<string, Job> {
  const prefix = toHex(JOB_PREFIX)
  return new Map([...state].flatMap(([key, row]) => key.startsWith(prefix) ? [[key.slice(prefix.length), Job.decode(row)] as const] : []))
}
/** What calls a job wherever it is done: the same each time it is found, and never that of another one. */
export const jobReference = (name: Uint8Array, job: Job): string => toHex(job.tx) + toHex(name)
/** What can be laid in one transaction: 32 takes of people, and 16 by each of 16 things. */
const PLACES = 32 + 16 * 16
/** What lies there for a job: those of `rows` that its entry laid. `rows`: what is held for the keeper (`LedgerSession.rows({ named: keeper })`). */
export const paidFor = (job: Job, rows: Pick<ReadonlyMap<string, LaidRow>, 'get'>): LyingRow[] => Array.from({ length: PLACES }, (_, i) => toHex(rowId(job.tx, i)))
  .flatMap(name => { const row = rows.get(name); return row ? [{ rowId: fromHex(name), row }] : [] })
/** These are done: `takes` says how much the keeper has of each row that was laid for them. The rest of it goes back at once, so with 0 they turn a job down. */
export function jobsDone(desk: Thing, keeper: Party, names: readonly Uint8Array[], takes: readonly { readonly held: LyingRow; readonly amount: bigint }[] = []): IntentPlan {
  if (names.length === 0 || names.length > MAX_DONE) throw new RangeError(`jobs: one to ${MAX_DONE} at a time`)
  return { asks: [at(desk, { kind: 'done', names }, names, wordOf(keeper))], takes: takes.flatMap(t => capture(t.held, keeper, t.amount).takes ?? []) }
}
