import { newContract } from './intent.js'
import { codec, equalBytes, fixedBytes, prefixedHash, u256ToBytes, utf8, type Of } from '@chronolog-ledger/core'
import { accountOf } from './accounts.js'
import type { Asking, IntentPlan, Party, Contract } from './intent.js'

/**
 * Somebody has one asset and wants another, and doesn't care by which way (`crates/contracts/solvers`, Spec 26 §4). Solvers look at every pool and shelf there is, and offer how much they
 * would pay. Each offer is a public hash first, and all are opened together later. Whoever offered most does it, and pays just that. If they don't, the next one may, and their bond is the owner's.
 *
 * Each job is a thing of its own. Whose turn it is and who loses a bond is proved (`crates/contracts/offers`).
 */
const { amount, choice, id, list, nullable, record, u64 } = codec
/** The places of a job, as `solvers::MAX_OFFERS`. In a full one a larger bond takes the place of the smallest. */
export const MAX_OFFERS = 12
export const JobTerms = record({ sell: id, want: id, least: amount, amount, bondOf: id, turnMs: u64, leastBond: amount, openEndMs: u64, offersEndMs: u64 })
export type JobTerms = Of<typeof JobTerms>
/** `amount`: null until it is opened. */
export const Offered = record({ bond: amount, amount: nullable(amount), solver: id, commitHash: id })
export type Offered = Of<typeof Offered>
/** What stands at `JOB_KEY`. `done`: by whose offer. */
export const SolverJob = record({ done: nullable(id), owner: id, terms: JobTerms, offers: list(Offered) })
export type SolverJob = Of<typeof SolverJob>
export const JOB_KEY = utf8('job')
const Part = record({ to: id, amount })
/** What a job begins with. */
const JobOpening = record({ owner: id, terms: JobTerms })
export const SolverWish = choice({
  offer: { stake: amount, solver: id, commitHash: id },
  open: { salt: id, amount, solver: id },
  settle: { parts: list(Part), solver: id },
  end: {},
})
const asked = (at: Contract, wish: Of<typeof SolverWish>, more: Partial<Asking> = {}): Asking => ({ ...at, input: SolverWish.encode(wish), ...more })
/** On whose word it is: a key's, which signs, or an account's, which is asked before. */
const wordOf = (by: Party): Partial<Asking> => by instanceof Uint8Array ? { signers: [by] } : { after: [by] }

/** Put in `terms.amount` of `terms.sell`, for whoever pays most of `terms.want` for all of it. The first of what the plan begins is the job. */
export function newJob(program: Uint8Array, owner: Party, terms: JobTerms): IntentPlan {
  const who = accountOf(owner), job: Asking = { ...newContract(program, JobOpening.encode({ owner: who, terms })), ...wordOf(owner) }
  return { asks: [job], takes: [{ from: { owner: who, resourceId: terms.sell }, amount: terms.amount, to: job, by: owner }] }
}
/** What stands for an offer until it is opened. The job is in it, so nobody can take somebody's offer over to another one. */
export const offerCommitment = (job: Uint8Array, solver: Uint8Array, amount: bigint, salt: Uint8Array): Uint8Array =>
  prefixedHash('chronolog-ledger/offer/v1', fixedBytes(job), fixedBytes(solver), u256ToBytes(amount).slice(16), fixedBytes(salt))
/** Lay down a bond, and say only the hash of the offer. `offer` stays with whoever makes it until it is opened, the salt above all: without it the bond is lost. */
export function offerTo(it: Contract, job: SolverJob, solver: Party, offer: { readonly amount: bigint; readonly salt: Uint8Array }, bond = job.terms.leastBond): IntentPlan {
  const who = accountOf(solver), { bondOf, least, leastBond } = job.terms
  if (offer.amount < least) throw new RangeError(`solvers: the owner takes no less than ${least}`)
  if (bond < leastBond) throw new RangeError(`solvers: no bond is less than ${leastBond}`)
  const gives = job.offers.length < MAX_OFFERS ? null : job.offers.reduce((a, b) => b.bond < a.bond ? b : a)
  return {
    asks: [asked(it, { kind: 'offer', stake: bond, solver: who, commitHash: offerCommitment(it.at, who, offer.amount, offer.salt) },
      { ...wordOf(solver), ...gives ? { rows: [{ owner: it.at, resourceId: bondOf }], pays: [{ of: bondOf, to: gives.solver }] } : {} })],
    takes: [{ from: { owner: who, resourceId: bondOf }, amount: bond, to: it.at, by: solver }],
  }
}
/**
 * Say how much it was, once no more offers are taken and before `openEndMs`. Do so only when all that was written before `offersEndMs` is final on the log: otherwise somebody who
 * sees it could still date an offer back to before then.
 */
export const openOffer = (it: Contract, solver: Party, offer: { readonly amount: bigint; readonly salt: Uint8Array }): IntentPlan =>
  ({ asks: [asked(it, { kind: 'open', solver: accountOf(solver), ...offer }, wordOf(solver))] })
/** The offers that count, in the order of their turns: most first, and of two that are the same the earlier one. */
export const turnsOf = (job: SolverJob): readonly (Offered & { readonly amount: bigint })[] =>
  job.offers.flatMap(o => o.amount !== null && o.amount >= job.terms.least ? [{ ...o, amount: o.amount }] : []).sort((a, b) => a.amount > b.amount ? -1 : a.amount < b.amount ? 1 : 0)
/** Whose turn it is. Null: nobody's, before the offers are open, once it was done, or after all turns. */
export function turnAt(job: SolverJob, nowMs: bigint): (Offered & { readonly amount: bigint }) | null {
  const { openEndMs, turnMs } = job.terms
  return job.done || nowMs < openEndMs ? null : turnsOf(job)[Number((nowMs - openEndMs) / turnMs)] ?? null
}
/**
 * Pay what you offered, and get what the owner put in, or have it go where you say: to the pools through which you trade it, in the same transaction (`IntentPlan`s are put together
 * by their parts). A pool pays you, and you pay the job out of what you have: nothing can be paid with money that only comes in the same transaction.
 */
export function settleJob(it: Contract, job: SolverJob, solver: Party, parts?: readonly { readonly to: Uint8Array; readonly amount: bigint }[]): IntentPlan {
  const who = accountOf(solver), mine = job.offers.find(o => equalBytes(o.solver, who)), { sell, want, amount } = job.terms
  if (!mine || mine.amount === null) throw new RangeError('solvers: there is no open offer of yours')
  const all = parts ?? [{ to: who, amount }]
  if (all.reduce((n, p) => n + p.amount, 0n) !== amount) throw new RangeError(`solvers: the parts have to be ${amount} together`)
  return {
    asks: [asked(it, { kind: 'settle', parts: [...all], solver: who }, { ...wordOf(solver), rows: [{ owner: it.at, resourceId: sell }], pays: all.map(p => ({ of: sell, to: p.to })) })],
    takes: [{ from: { owner: who, resourceId: want }, amount: mine.amount, to: it.at, by: solver }],
  }
}
/** Hand everything out, once it was done or all turns went by: anybody may. The owner may also before anybody made an offer. */
export function endJob(it: Contract, job: SolverJob, by: Party): IntentPlan {
  const { sell, want, bondOf } = job.terms, assets = [sell, want, bondOf].filter((a, i, all) => all.findIndex(b => equalBytes(a, b)) === i)
  return { asks: [asked(it, { kind: 'end' }, { ...wordOf(by), rows: assets.map(resourceId => ({ owner: it.at, resourceId })),
    pays: [...assets.map(of => ({ of, to: job.owner })), ...job.offers.filter(o => !equalBytes(o.solver, job.owner)).map(o => ({ of: bondOf, to: o.solver }))] })] }
}
