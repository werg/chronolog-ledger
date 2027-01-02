import { codec, concatBytes, equalBytes, fixedBytes, prefixedHash, toHex, utf8, type Of } from '@chronolog-ledger/core'
import { group, newAccount, rules } from './account.js'
import { accountOf } from './accounts.js'
import { newContract, type Asking, type Contract, type IntentPlan, type Party } from './intent.js'
import { resultAt } from './results.js'
import { bill, billable, bondRequired, readersOf, reputation } from './sums.js'

/**
 * A market for computation (`crates/contracts/compute`, Spec 23): what its contract keeps and is asked, and the plans of everybody who takes part.
 *
 * Somebody asks an executor to run a program for pay. The executor says what came out, first as a hash. A coin that neither side can foresee says whether others who offer that
 * run it again. If they all say the same it is settled. If not, the market's judges run it, and whoever was wrong pays them. What is run, and what comes out, are
 * Chronolog's formats (`@chronolog/derivations/runs`): here they are ids of 32 bytes, and the 40 bytes that are claimed of a run. `compute-desk.ts` of the runtime
 * joins the two and does by itself what each role has to do in time.
 *
 * **The bond is reckoned by what a job pays.** Where a wrong answer is worth more to somebody than the job, chance and bond have to follow that: `bondAgainst` says how much.
 */
const { amount, choice, flag, id, list, nullable, oneOf, raw, record, sized, u32, u64 } = codec

/* ---- What the contract keeps ---- */

export const MARKET_KEY = utf8('market')
/** How many stand in the list of those who check. */
export const PEERS_KEY = utf8('peers')
const u64be = (n: bigint): Uint8Array => { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, n, false); return b }
export const executorKey = (who: Uint8Array): Uint8Array => concatBytes(utf8('exec/'), who)
/** Where an executor's ML-KEM-768 key stands: the 1,184 bytes as they are. */
export const kemKeyOf = (who: Uint8Array): Uint8Array => concatBytes(utf8('kem/'), who)
export const peerKey = (slot: bigint): Uint8Array => concatBytes(utf8('peer/'), u64be(slot))
export const buyerKey = (buyer: Uint8Array): Uint8Array => concatBytes(utf8('buyer/'), buyer)
export const jobKey = (jobId: Uint8Array): Uint8Array => concatBytes(utf8('job/'), jobId)
/** What stands at `buyerKey`: how many jobs a buyer has asked for, which is the next one's number. */
export const JobCount = u64
/** What stands at `PEERS_KEY`, and at `peerKey`. */
export const PeerCount = u64
export const PeerAt = id

/** What a market begins with. It never changes. */
export const ComputeMarket = record({
  asset: id,
  /** The account whose members judge (`newJudges`). */
  checkers: id,
  /** How long each has: to refuse, to toss, to open, to show, to object, to judge. None is 0. */
  takeMs: u64, tossMs: u64, openMs: u64, showMs: u64, windowMs: u64, verdictMs: u64,
  /** Of the escrow, what an executor locks for a job who never lost a bond. */
  bondBps: u64,
  /** Of a bond or a stake, what it costs not to be there. */
  missBps: u64,
  /** What the judges get from each who was wrong. */
  judgeFee: amount,
  /** Of a lost bond, once the judges have theirs, what goes to who found it. */
  finderBps: u64,
  /** So many lost bonds, and somebody is given no more jobs. */
  maxSlashes: u64,
  /** Of the most that a job can cost, what one check of it is paid. */
  checkPayBps: u64,
  challengeBondBps: u64,
})
export type ComputeMarket = Of<typeof ComputeMarket>

/** `executorKey`: what somebody offers, what lies for it, and what they are known for. */
export const ComputeExecutor = record({
  bond: amount, locked: amount,
  /** Their place in the list of those who check. */
  slot: nullable(u64),
  /** So many checks that they were drawn for are open. */
  drawn: u64,
  longestMs: u64,
  /** For 10^9 units. */
  leastPrice: amount,
  sinceMs: u64,
  completed: u64, checked: u64, late: u64, missed: u64, slashes: u64,
})
export type ComputeExecutor = Of<typeof ComputeExecutor>

/** 32 bytes of a run's result and 8 of its units, big-endian (`saidOf` in Chronolog). */
const Claim = sized(40)
/** Somebody who was drawn. */
export const ComputePeer = record({ who: id, said: nullable(id), shown: nullable(Claim), delivered: flag })
export type ComputePeer = Of<typeof ComputePeer>
export const JOB_PHASES = ['open', 'claimed', 'drawn', 'ready', 'shown', 'seen', 'asked', 'heard'] as const
/** `jobKey`, from the ask to the end. */
export const ComputeJob = record({
  buyer: id, executor: id, request: id, work: id,
  phase: oneOf(...JOB_PHASES), sinceMs: u64, askedMs: u64, claimedMs: u64, deadlineMs: u64,
  maxUnits: u64, price: amount, escrow: amount, lateMs: u64, lateBps: u64,
  /** The executor's bond for it. */
  locked: amount,
  /** So many checks are paid for, each with `checkPay`. */
  peers: u64, checkPay: amount, chanceBps: u64,
  /** The hash of the buyer's coin. */
  coin: id, tossed: flag, drawn: list(ComputePeer),
  /** Only the executor can read it, so those who are drawn need an opening. `opened`: they can. */
  sealed: flag, opened: flag, openings: record({ buyer: nullable(id), executor: nullable(id) }),
  /** The hash of what the executor claims, and that itself once it is shown, with the output. */
  said: nullable(id), shown: nullable(Claim), output: nullable(id),
  /** 1: the judges decide in any case. */
  wait: u32,
  /** The buyer has asked for the output once more. */
  missing: flag,
  challenge: nullable(record({ who: id, bond: amount })),
})
export type ComputeJob = Of<typeof ComputeJob>

/** Why an executor doesn't take a job, as Chronolog names it for a run. */
export const REFUSALS = ['unreadable', 'other_run', 'incomplete', 'too_much', 'terms', 'busy'] as const
export const ComputeWish = choice({
  offer: { executor: id, kemKey: raw, deposit: amount, longestMs: u64, leastPrice: amount, checks: flag },
  withdraw: { executor: id, amount },
  ask: {
    buyer: id, number: u64, request: id, work: id, sealed: flag, executor: id, maxUnits: u64, price: amount, escrow: amount, deadlineMs: u64,
    lateMs: u64, lateBps: u64, chanceBps: u64, peers: u64, coinHash: id, wait: u32,
  },
  refuse: { jobId: id, reason: oneOf(...REFUSALS) },
  claim: { jobId: id, said: id },
  toss: { jobId: id, secret: id },
  open: { jobId: id, party: id, opening: id },
  report: { jobId: id, peer: id, said: id },
  show: { jobId: id, party: id, result: id, units: u64, nonce: id, output: nullable(id), delivered: nullable(flag) },
  missing: { jobId: id },
  challenge: { jobId: id, challenger: id },
  settle: { jobId: id },
})
export type ComputeWish = Of<typeof ComputeWish>

/** What the contract's numbers say. The ledger gives them as `no:<number>`. */
export const COMPUTE_ERRORS: Readonly<Record<number, string>> = {
  1: 'compute:not_named',
  2: 'compute:malformed',
  3: 'compute:not_authorized',
  4: 'compute:not_found',
  5: 'compute:barred',
  6: 'compute:insufficient_bond',
  7: 'compute:wrong_state',
  8: 'compute:too_early',
  9: 'compute:too_late',
  10: 'compute:bill',
  11: 'compute:not_offered',
  12: 'compute:out_of_turn',
}

/* ---- Names and hashes ---- */

/** What a job is called: by its market, its buyer and how many jobs the buyer has asked for there before. No name ever comes again, so what was found of one job says nothing about another. */
export const computeJobId = (market: Uint8Array, buyer: Uint8Array, number: bigint): Uint8Array =>
  prefixedHash('chronolog-ledger/compute/job/v1', fixedBytes(market), fixedBytes(buyer), u64be(number))
/** What the ask says of the buyer's coin. */
export const coinHash = (coin: Uint8Array): Uint8Array => prefixedHash('chronolog-ledger/compute/coin/v1\0', fixedBytes(coin))
/** What somebody says before they show it: an executor with its output, a peer with none (null). `nonce`: 32 bytes that nobody else knows, or whoever guesses the claim confirms it by this. */
export const saidHash = (jobId: Uint8Array, who: Uint8Array, claim: Uint8Array, output: Uint8Array | null, nonce: Uint8Array): Uint8Array =>
  prefixedHash('chronolog-ledger/compute/said/v1\0', fixedBytes(jobId), fixedBytes(who), fixedBytes(claim, 40), output ? fixedBytes(output) : new Uint8Array(32), fixedBytes(nonce))
/** Whether a claim is checked, and from which place of the list on peers are looked for (null: it isn't). `said`: the claim's hash. */
export function drawnAt(jobId: Uint8Array, coin: Uint8Array, said: Uint8Array, chanceBps: bigint, listed: bigint): bigint | null {
  const d = prefixedHash('chronolog-ledger/compute/draw/v1\0', fixedBytes(jobId), fixedBytes(coin), fixedBytes(said)), at = new DataView(d.buffer, d.byteOffset)
  return listed === 0n || at.getBigUint64(0) % 10_000n >= chanceBps ? null : at.getBigUint64(8) % listed
}
/** The 40 bytes of a run with this result (32 bytes) and so many units. */
export const claimOf = (result: Uint8Array, units: bigint): Uint8Array => concatBytes(fixedBytes(result), u64be(units))
const partsOf = (claim: Uint8Array): { readonly result: Uint8Array; readonly units: bigint } => {
  const all = fixedBytes(claim, 40)
  return { result: all.slice(0, 32), units: new DataView(all.buffer, all.byteOffset).getBigUint64(32) }
}
/** What judges record where the run is as claimed and its output can't be had or opened. Nobody may claim it. */
export const undelivered = (): Uint8Array => new Uint8Array(40).fill(0xff)
/** What a peer says whose opening doesn't open. Nobody may claim that either. */
export const garbled = (): Uint8Array => new Uint8Array(40).fill(0xee)

/* ---- Where a job stands ---- */

export type JobStage = ComputeJob['phase'] | 'late' | 'closed' | 'unshown' | 'stood'
const told = (job: ComputeJob) => job.drawn.some(p => p.shown !== null)
/** Where time alone takes a job from there, one step on. */
function lapse(at: { readonly phase: JobStage; readonly sinceMs: bigint }, job: ComputeJob, m: ComputeMarket, nowMs: bigint): { readonly phase: JobStage; readonly sinceMs: bigint } {
  const after = (ms: bigint, phase: JobStage) => nowMs >= at.sinceMs + ms ? { phase, sinceMs: at.sinceMs + ms } : at
  switch (at.phase) {
    case 'open': return nowMs >= job.deadlineMs ? { phase: 'late', sinceMs: job.deadlineMs } : at
    case 'claimed': return after(m.tossMs, 'ready')
    case 'drawn': return job.opened ? after(m.openMs + job.deadlineMs - job.askedMs, 'ready') : after(m.openMs, 'closed')
    case 'ready': case 'asked': return after(m.showMs, 'unshown')
    case 'shown': return after(m.windowMs, 'stood')
    case 'seen': return after(m.showMs, job.wait === 1 || told(job) ? 'heard' : 'shown')
    default: return at
  }
}
/** Where a job stands at `nowMs` and since when, as `compute_sla::stage`: its row says where an entry has brought it, and time takes it on from there without one. */
export function jobStage(job: ComputeJob, market: ComputeMarket, nowMs: bigint): { readonly phase: JobStage; readonly sinceMs: bigint } {
  const { phase, sinceMs } = lapse(lapse(job, job, market, nowMs), job, market, nowMs)
  return { phase, sinceMs }
}
/** Whether it is for the judges now, as `compute_sla::judged`: somebody who was drawn showed something else or got no output, somebody challenged the claim, or the buyer wanted it. */
export const isJudged = (job: ComputeJob, market: ComputeMarket, nowMs: bigint): boolean => jobStage(job, market, nowMs).phase === 'heard' &&
  (job.wait === 1 || job.challenge !== null || job.drawn.some(p => p.shown && !(p.delivered && job.shown && equalBytes(p.shown, job.shown))))
/** Whether `settle` would end it now. `noted`: the judges have recorded something (`resultAt`). */
export function canSettle(job: ComputeJob, market: ComputeMarket, nowMs: bigint, noted: boolean): boolean {
  const { phase, sinceMs } = jobStage(job, market, nowMs)
  if (phase === 'heard') return !isJudged(job, market, nowMs) || noted || nowMs >= sinceMs + market.verdictMs
  return phase === 'late' || phase === 'closed' || phase === 'unshown' || phase === 'stood'
}

/* ---- What somebody is known for ---- */

/** What an executor is known for, in parts of 10 000 (`reputation`). */
export const reputationBps = (x: Pick<ComputeExecutor, 'completed' | 'late' | 'missed' | 'slashes'>): bigint => reputation(x.completed, x.late, x.missed, x.slashes)
/** What share of the escrow an executor has to lock: 5 000 more for each bond they lost, as `compute_sla::effective_bond_bps`. */
export const effectiveBondBps = (baseBondBps: bigint, { slashes }: Pick<ComputeExecutor, 'slashes'>): bigint => baseBondBps + slashes * 5_000n
/** Whether somebody, such as an agent that looks for an executor by itself, would take this one. */
export function meetsExecutorPolicy(x: ComputeExecutor, nowMs: bigint, policy: {
  readonly minReputationBps?: bigint; readonly minAgeMs?: bigint; readonly minFreeBond?: bigint; readonly maxSlashes?: bigint
}): boolean {
  return reputationBps(x) >= (policy.minReputationBps ?? 0n) && nowMs - x.sinceMs >= (policy.minAgeMs ?? 0n) && x.bond - x.locked >= (policy.minFreeBond ?? 0n) &&
    (policy.maxSlashes === undefined || x.slashes <= policy.maxSlashes)
}

/* ---- Who reads a job ---- */

const more = (a: bigint, b: bigint) => a > b ? a : b
/** Of 10 000, as people read it: `10 %`, `2.5 %`. */
const inPercent = (percent: bigint, hundredths: bigint) => `${percent}${hundredths === 0n ? '' : '.' + String(hundredths).padStart(2, '0').replace(/0$/u, '')} %`
export interface ReadBy {
  readonly peers: bigint
  readonly chanceBps: bigint
  /** How many offer to check (`PEERS_KEY`), and how many of them are the executor and the buyer themselves. */
  readonly listed: bigint
  readonly apart?: bigint
  /** How many members the market's account of judges has. */
  readonly judges: number
}
/** What whoever asks is told before anything is sealed: who will read it in plaintext. */
export function whoReads({ peers, chanceBps, listed, apart = 0n, judges }: ReadBy): string {
  const { drawn, of, percent, hundredths } = readersOf(peers, chanceBps, listed, apart), one = drawn === 1n
  const others = drawn === 0n || chanceBps === 0n ? 'Nobody is drawn to check it.' : `With chance ${inPercent(percent, hundredths)}, ${drawn} more out of ${of}, whom you don't choose, ${one ? 'reads' : 'read'} it too.`
  return `The executor reads this. ${others} In a dispute the ${judges === 1 ? 'judge does' : `${judges} judges do`}.`
}

/* ---- Plans ---- */

/** The account of a market's judges. Unless `agree` says otherwise more than half of them have to find the same: two of three. */
export const newJudges = (accountProgram: Uint8Array, members: readonly Uint8Array[], agree = Math.floor(members.length / 2) + 1): ReturnType<typeof newAccount> =>
  newAccount(accountProgram, rules(group(agree, ...members)))

const MINUTE = 60_000n
/**
 * What a market has unless whoever opens it says otherwise. The bond is 8 times the escrow: with one peer at a chance of 10 %, and a fifth of those who check
 * friends of the executor and a tenth of them away, making something up then pays less than working (Spec 23).
 */
export const USUAL_MARKET = {
  takeMs: 10n * MINUTE, tossMs: 10n * MINUTE, openMs: 10n * MINUTE, showMs: 30n * MINUTE, windowMs: 60n * MINUTE, verdictMs: 24n * 60n * MINUTE,
  bondBps: 80_000n, missBps: 1_000n, finderBps: 2_500n, checkPayBps: 10_000n, challengeBondBps: 10_000n, maxSlashes: 3n,
} as const
export type NewMarket = Pick<ComputeMarket, 'asset' | 'checkers' | 'judgeFee'> & Partial<ComputeMarket>
/** All the terms of a market, with the usual ones where nothing is said. `judgeFee` should pay for a run by each judge: about twice what a job pays. */
export const marketTerms = (terms: NewMarket): ComputeMarket => ({ ...USUAL_MARKET, ...terms })
export const newComputeMarket = (program: Uint8Array, terms: ComputeMarket): IntentPlan => ({ asks: [newContract(program, ComputeMarket.encode(terms))] })

/** How likely a check is unless the ask says otherwise, and for a public request how many then check. */
export const USUAL_CHANCE_BPS = 1_000n
export const USUAL_PEERS = 1n

interface AskTerms {
  readonly buyer: Party
  /** `JobCount` of the buyer as it stands, 0 for the first. The job is then called `computeJobId(market, buyer, number)`. */
  readonly number: bigint
  /** The id of the run request and of the work that it names, whose bytes the entry declares as content. */
  readonly request: Uint8Array
  readonly work: Uint8Array
  readonly executor: Uint8Array
  readonly maxUnits: bigint
  /** For 10^9 units. */
  readonly price: bigint
  /** What is put aside for it: the most it can cost, unless more is said. The executor's bond goes by it. */
  readonly escrow?: bigint
  readonly deadlineMs: bigint
  /** Later than so long after the ask, the executor loses `lateBps` of the pay. */
  readonly lateMs?: bigint
  readonly lateBps?: bigint
  readonly chanceBps?: bigint
  /** 32 bytes that nobody else knows until the claim is there. Keep it: without it nobody checks, and the pay for it goes to the executor. */
  readonly coin: Uint8Array
  /** The judges decide in any case. */
  readonly judged?: boolean
}
/** What somebody asks for. Those who check read all of it, so of a sealed request it has to be said how many may (`whoReads`): 0 is an answer, and none is a mistake. */
export type ComputeAsk = AskTerms & ({ readonly sealed: false; readonly peers?: bigint } | { readonly sealed: true; readonly peers: bigint })

/** What a peer or the executor shows of what they said before. */
export interface Showing { readonly claim: Uint8Array; readonly nonce: Uint8Array }

/** Everything that people do with the market `at`, as plans. */
export function computeMarket(at: Contract, market: ComputeMarket) {
  const wordOf = (who: Party): Partial<Asking> => who instanceof Uint8Array ? { signers: [who] } : { after: [who] }
  const asks = (wish: ComputeWish, rest: Partial<Asking> = {}): IntentPlan => ({ asks: [{ ...at, input: ComputeWish.encode(wish), ...rest }] })
  /** With money that `who` puts in. */
  const puts = (wish: ComputeWish, who: Party, sum: bigint): IntentPlan => sum === 0n ? asks(wish, wordOf(who))
    : { ...asks(wish, who instanceof Uint8Array ? {} : { after: [who] }), gives: [{ from: { owner: who, resourceId: market.asset }, amount: sum, to: at.at }] }
  /** With money that the market pays out to some of these. */
  const pays = (...to: readonly Uint8Array[]): Partial<Asking> => ({ from: [{ owner: at.at, resourceId: market.asset }], pays: to.map(who => ({ of: market.asset, to: who })) })
  const checkPay = (maxUnits: bigint, price: bigint) => bondRequired(bill(maxUnits, price, 0n).pay, market.checkPayBps)
  return {
    /** What one check of such a job is paid. */
    checkPay,
    /** What whoever challenges puts up. */
    challengeBond: (escrow: bigint) => more(bondRequired(escrow, market.challengeBondBps), market.judgeFee),
    /** What an executor has to have free for a job with this escrow. */
    bondFor: (escrow: bigint, known: Pick<ComputeExecutor, 'slashes'>) => more(bondRequired(escrow, effectiveBondBps(market.bondBps, known)), market.judgeFee),
    /** What a drawn peer has to have free. */
    stakeFor: (job: Pick<ComputeJob, 'checkPay'>) => job.checkPay + market.judgeFee,

    /** Offers to run jobs, or changes that, and puts `deposit` to the bond. `checks`: others' jobs as well, when drawn. With `longestMs` 0 no job comes: so a judge publishes a key. */
    offer: (executor: Party, o: { readonly kemKey: Uint8Array; readonly deposit: bigint; readonly longestMs: bigint; readonly leastPrice: bigint; readonly checks: boolean }): IntentPlan =>
      puts({ kind: 'offer', executor: accountOf(executor), ...o }, executor, o.deposit),
    /** Takes out what is free of a bond. */
    withdraw: (executor: Party, sum: bigint): IntentPlan =>
      asks({ kind: 'withdraw', executor: accountOf(executor), amount: sum }, { ...pays(accountOf(executor)), ...wordOf(executor) }),
    /** Asks for a run. It takes the escrow and the pay for all checks, and what isn't needed comes back with `settle`. */
    ask: (a: ComputeAsk): IntentPlan => {
      const peers = a.peers ?? (a.sealed ? null : USUAL_PEERS)
      if (peers === null) throw new TypeError('compute: say how many more may read a sealed request (peers; 0 is an answer)')
      const escrow = a.escrow ?? bill(a.maxUnits, a.price, 0n).pay
      if (!billable(a.maxUnits, a.maxUnits, a.price, escrow)) throw new RangeError('compute: the escrow is less than what the job can cost')
      return puts({
        kind: 'ask', buyer: accountOf(a.buyer), number: a.number, request: a.request, work: a.work, sealed: a.sealed, executor: a.executor, maxUnits: a.maxUnits, price: a.price, escrow,
        deadlineMs: a.deadlineMs, lateMs: a.lateMs ?? 0n, lateBps: a.lateBps ?? 0n, chanceBps: a.chanceBps ?? USUAL_CHANCE_BPS, peers, coinHash: coinHash(a.coin), wait: a.judged ? 1 : 0,
      }, a.buyer, escrow + checkPay(a.maxUnits, a.price) * peers)
    },
    /** The executor doesn't take it. All goes back to the buyer. */
    refuse: (jobId: Uint8Array, job: Pick<ComputeJob, 'buyer'>, executor: Party, reason: typeof REFUSALS[number]): IntentPlan =>
      asks({ kind: 'refuse', jobId, reason }, { ...pays(job.buyer), ...wordOf(executor) }),
    /** The executor has run it, and fixes what it will show: the 40 bytes, and its output's id. */
    claim: (jobId: Uint8Array, executor: Party, { claim, nonce }: Showing, output: Uint8Array): IntentPlan =>
      asks({ kind: 'claim', jobId, said: saidHash(jobId, accountOf(executor), claim, output, nonce) }, wordOf(executor)),
    /** Whoever has the coin, once the claim is final: before that an executor could still claim something else, and would know. */
    toss: (jobId: Uint8Array, coin: Uint8Array): IntentPlan => asks({ kind: 'toss', jobId, secret: coin }),
    /** Lets others read it: the executor those who were drawn, the buyer the judges. `opening`: the id of the content that does. */
    open: (jobId: Uint8Array, party: Party, opening: Uint8Array): IntentPlan => asks({ kind: 'open', jobId, party: accountOf(party), opening }, wordOf(party)),
    /** A peer fixes what it will show. */
    report: (jobId: Uint8Array, peer: Party, { claim, nonce }: Showing): IntentPlan =>
      asks({ kind: 'report', jobId, peer: accountOf(peer), said: saidHash(jobId, accountOf(peer), claim, null, nonce) }, wordOf(peer)),
    /** The executor shows its claim with the output's id, also once more after `missing`; a peer shows its own, and whether the output came. */
    show: (jobId: Uint8Array, party: Party, { claim, nonce }: Showing, it: { readonly output: Uint8Array } | { readonly delivered: boolean }): IntentPlan => asks({
      kind: 'show', jobId, party: accountOf(party), nonce, ...partsOf(claim), output: 'output' in it ? it.output : null, delivered: 'delivered' in it ? it.delivered : null,
    }, wordOf(party)),
    /** The buyer can't get the output or can't open it. Once. */
    missing: (jobId: Uint8Array, buyer: Party): IntentPlan => asks({ kind: 'missing', jobId }, wordOf(buyer)),
    /** Somebody found something else. Their bond is lost if the judges find what was claimed, or nothing. */
    challenge: (jobId: Uint8Array, job: Pick<ComputeJob, 'escrow'>, challenger: Party): IntentPlan =>
      puts({ kind: 'challenge', jobId, challenger: accountOf(challenger) }, challenger, more(bondRequired(job.escrow, market.challengeBondBps), market.judgeFee)),
    /** Ends it, whoever enters this. It names the judges' note in any case, since without it the contract says no where they have to speak. */
    settle: (jobId: Uint8Array, job: Pick<ComputeJob, 'buyer' | 'executor' | 'challenge' | 'drawn'>): IntentPlan => asks({ kind: 'settle', jobId }, {
      ...pays(job.buyer, job.executor, market.checkers, ...job.challenge ? [job.challenge.who] : [], ...job.drawn.map(p => p.who)),
      reads: [resultAt({ at: market.checkers, program: new Uint8Array(32) }, jobId)],
    }),
  }
}
export type ComputePlans = ReturnType<typeof computeMarket>

/** The jobs of a market, out of all that its state holds (`LedgerSession.stateOf`), by id (hex). */
export function computeJobs(state: ReadonlyMap<string, Uint8Array>): Map<string, ComputeJob> {
  const prefix = toHex(utf8('job/'))
  return new Map([...state].flatMap(([key, row]) => key.startsWith(prefix) ? [[key.slice(prefix.length), ComputeJob.decode(row)] as const] : []))
}
