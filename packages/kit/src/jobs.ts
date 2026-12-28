import { newContract } from './intent.js'
import { codec, concatBytes, equalBytes, toHex, utf8, type Of } from '@chronolog-ledger/core'
import { accountOf, type Sum } from './accounts.js'
import type { Asking, IntentPlan, Party, Contract } from './intent.js'
import { aside, capture, hold, setAside, type Lot, type Until } from './terms.js'

/**
 * What somebody is to do outside the ledger, such as pay out money in the bank or send a parcel (`crates/contracts/jobs`, Spec 15 §1). Each job is a row that stands until its keeper
 * says it is done. What is paid for it is held for the keeper in an account of its own (`terms.hold`): they take it when they are done, or it is the other's again when its time is up.
 *
 * A keeper lists the jobs with `stateOf` and `openJobs`, and what is held for them with `contracts`, and **does one only once `readFinal` shows it**, and its money too: before, an entry can still fall away.
 * One who stops between doing a job and saying so finds it again. So `jobReference` goes along to whatever does it, such as a bank that takes each reference once.
 */
const { choice, id, list, raw: bytes, record } = codec
export const Desk = record({ keeper: id })
export type Desk = Of<typeof Desk>
export const Job = record({ tx: id, from: id, what: bytes })
export type Job = Of<typeof Job>
const DeskOpening = record({ keeper: id })
const DeskWish = choice({ order: { name: id, what: bytes, asker: id }, done: { names: list(id) } })
export const DESK_KEY = utf8('desk'), JOB_PREFIX = utf8('job/')
export const openJobKey = (name: Uint8Array): Uint8Array => concatBytes(JOB_PREFIX, name)
/** At most so many are done in one entry. */
export const MAX_DONE = 15

/** A list of jobs for `keeper`: a person, or an account that several decide about. */
export const newDesk = (program: Uint8Array, keeper: Uint8Array): IntentPlan =>
  ({ asks: [newContract(program, DeskOpening.encode({ keeper }))] })
const at = (desk: Contract, wish: Of<typeof DeskWish>, names: readonly Uint8Array[], more: Partial<Asking>): Asking =>
  ({ ...desk, input: DeskWish.encode(wish), ...more })
const wordOf = (by: Party): Partial<Asking> => by instanceof Uint8Array ? { signers: [by] } : { after: [by] }

export interface Order {
  readonly from: Party
  /** At most 1024 bytes, for the keeper to read. */
  readonly what: Uint8Array
  /** What the keeper may have for it, and until when. `program`: that of the accounts under terms. */
  readonly pays?: { readonly program: Uint8Array; readonly sum: Sum; readonly until: Until }
  /** 32 random bytes, made up where nothing is said. */
  readonly name?: Uint8Array
}
/** Have something done by whoever keeps `desk`. */
export function orderJob(desk: Contract, { keeper }: Desk, { from, what, pays, name = crypto.getRandomValues(new Uint8Array(32)) }: Order): IntentPlan {
  const ask = at(desk, { kind: 'order', name, what, asker: accountOf(from) }, [name], wordOf(from))
  if (!pays) return { asks: [ask] }
  const held = setAside(aside(pays.program, hold({ owner: accountOf(from), to: keeper, sum: pays.sum, until: pays.until, reference: name })), from)
  return { ...held, asks: [ask, ...held.asks!] }
}
/** What stands on a desk, of all that its state holds (`LedgerSession.stateOf`), by name (hex). */
export function openJobs(state: ReadonlyMap<string, Uint8Array>): Map<string, Job> {
  const prefix = toHex(JOB_PREFIX)
  return new Map([...state].flatMap(([key, row]) => key.startsWith(prefix) ? [[key.slice(prefix.length), Job.decode(row)] as const] : []))
}
/** What calls a job wherever it is done: the same each time it is found, and never that of another one. */
export const jobReference = (name: Uint8Array, job: Job): string => toHex(job.tx) + toHex(name)
/**
 * What is held for a job: those of `lots` that are held for it by whoever ordered it, as `orderJob` has it. `lots`: what names the keeper. Anybody can set something aside
 * that names them, under any terms, so what they could not count on is left out: what its owner can have back, what somebody else may take, what may go elsewhere.
 */
export function paidFor(name: Uint8Array, job: Job, keeper: Uint8Array, lots: readonly Lot[]): Lot[] {
  const is = (a: Uint8Array | null | undefined, b: Uint8Array) => !!a && equalBytes(a, b)
  return lots.filter(({ aside: { terms: t } }) => is(t.reference, name) && is(t.owner, job.from) && t.bound && is(t.to, keeper) &&
    t.takers?.length === 1 && is(t.takers[0], keeper) && t.price === null && t.period === null && t.fromMs === 0n && t.until !== null)
}
/** These are done: `takes` says how much the keeper has of what is held for them. The rest of it goes back at once, so with 0 they turn a job down. */
export function jobsDone(desk: Contract, keeper: Party, names: readonly Uint8Array[], takes: readonly { readonly held: Lot; readonly amount: bigint }[] = []): IntentPlan {
  if (names.length === 0 || names.length > MAX_DONE) throw new RangeError(`jobs: one to ${MAX_DONE} at a time`)
  const taken = takes.map(t => capture(t.held, t.amount, keeper))
  return { asks: [at(desk, { kind: 'done', names }, names, wordOf(keeper)), ...taken.flatMap(p => p.asks ?? [])], gives: taken.flatMap(p => p.gives ?? []) }
}
