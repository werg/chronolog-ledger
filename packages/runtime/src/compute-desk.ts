/**
 * The desk of a market for computation (Spec 23): between a ledger and whoever runs programs for others or has them run. Chronolog OS's `executor` and `checker` work on
 * it as on that of a log (`RunDesk`, `RunCheckDesk`), and it does by itself what the market wants of each in time:
 *
 *   const desk = new ComputeDesk({ ledger, market, journal, secret, secretKeys, runIdOf, offers })
 *   await executor(desk, { … })        // claims go out as hashes; it opens the input to those who are drawn, and shows once they have reported
 *   await checker(desk, { … })         // the same for what this device is drawn to check
 *   await desk.ask({ … })              // as a buyer: it keeps the coin, and tosses once the claim is final
 *
 * Coins and nonces are made of `secret` and the job, so they are the same after a crash. What is to be shown later lies in `journal` before its hash is entered.
 * What to do next is read from the ledger each time, never remembered, so a desk that starts again goes on from there. **One process to a journal.**
 */
import { parseCasRef, readBlobDag, type BytesStore } from '@chronolog/peer-session/kernel'
import {
  MAX_RUN_CONTENT_BYTES, makeOpening, openWork, openWorkWith, readRunRequest, RunFormatError, runRequestId,
  type RunAsk, type RunCheckDesk, type RunDesk, type RunRefusal, type RunRequest,
} from '@chronolog/derivations/runs'
import { BookInput, concatBytes, contentRef, equalBytes, fixedBytes, fromHex, onceId, Payload, prefixedHash, sha256, toHex, utf8 } from '@chronolog-ledger/core'
import {
  AccountRules, buyerKey, canSettle, claimOf, computeJobId, ComputeExecutor, ComputeJob, computeJobs, computeMarket, ComputeMarket, ComputeWish, executorKey, garbled, idOf, isJudged, jobKey, jobStage, JobCount, kemKeyOf, keySigner, MARKET_KEY,
  draw, PeerCount, PEERS_KEY, resultAt, RULES_KEY, signDrawn, USUAL_CHANCE_BPS, USUAL_PEERS, whoReads,
  type ComputeAsk, type ComputePlans, type Contract, type IntentPlan, type JobStage, type Showing, type Signer,
} from '@chronolog-ledger/kit'
import type { LedgerSession } from './ledger-session.js'

/** Where this device keeps what it will show. `put` has to be on disk when it resolves. */
export type DeskJournal = Pick<BytesStore, 'get' | 'put' | 'delete'>
/** What an executor offers. The most units that it runs aren't part of it: it refuses a job with more. */
export interface RunOffer {
  /** So much is in the bond after `offer`, if it was less. */
  readonly bond: bigint
  readonly longestMs: bigint
  /** For 10^9 units. */
  readonly leastPrice: bigint
  /** Check others' jobs as well, when drawn. Without people who do, nobody can be drawn. */
  readonly checks: boolean
}
export interface ComputeDeskOptions {
  readonly ledger: LedgerSession
  readonly market: Contract
  readonly journal: DeskJournal
  /** 32 random bytes of this device, kept for good and told to nobody. */
  readonly secret: Uint8Array
  /** The ML-KEM-768 secret keys of its offer, the one that is offered first, for the input of jobs that it opens to others. */
  readonly secretKeys?: readonly Uint8Array[]
  /** The id of a run, from its record (`runIdOf` of Chronolog OS). */
  readonly runIdOf: (record: unknown) => string
  readonly offers?: RunOffer
  /** Who takes part. By default whoever has this replica. */
  readonly signer?: Signer
  /** How often the ledger is looked at, besides whenever it changes. */
  readonly pollMs?: number
  /** Told what went wrong here, or was refused. It has no part of any input or output. */
  readonly report?: (problem: string, error: unknown) => void
}
/** What somebody asks for. `content`: the work, or its box; `key`: what opens it, or null for a public request (`sealWork`). */
export type DeskAsk = Omit<ComputeAsk, 'buyer' | 'number' | 'request' | 'work' | 'sealed' | 'executor' | 'maxUnits' | 'coin' | 'peers'> & {
  readonly request: RunRequest; readonly content: Uint8Array; readonly key: Uint8Array | null; readonly peers?: bigint
}
export type RunCheck = RunAsk & { readonly opening: Uint8Array | null; readonly untilMs: number }
/** What a pass has found for the loops that run programs. */
export interface DeskPass { readonly asks: readonly RunAsk[]; readonly checks: readonly RunCheck[] }

const REF = 'cas:sha256-'
const refOf = (hash: Uint8Array): string => REF + toHex(hash)
const SETTLE_MS = 100
/** After so many refusals of one thing it is left. */
const TRIES = 5

/** The request as its job names it: by the hash of this content. */
export const runRequestContent = (request: RunRequest): Uint8Array => utf8(JSON.stringify(readRunRequest(request)))
/** The request of a job from that content, or null where it isn't one, or says something else than the job. */
export function requestOf(job: ComputeJob, content: Uint8Array): RunRequest | null {
  let request: RunRequest
  try { request = readRunRequest(JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(content))) } catch { return null }
  return request.work === refOf(job.work) && request.sealed === job.sealed && BigInt(request.maxFuel) === job.maxUnits && request.runs.executor === toHex(job.executor) ? request : null
}

/** A job as it stands now, and as far as it is final. */
interface Seen { readonly id: string; readonly key: Uint8Array; readonly job: ComputeJob; readonly stage: JobStage; readonly sinceMs: bigint; readonly final: ComputeJob | null; readonly finalStage: JobStage | null }

export class ComputeDesk implements RunDesk, RunCheckDesk {
  readonly #o: ComputeDeskOptions
  readonly #signer: Signer
  readonly #me: Uint8Array
  readonly #report: (problem: string, error: unknown) => void
  readonly #place: string
  #terms: { readonly market: ComputeMarket; readonly plans: ComputePlans } | null = null
  /** One pass after the other. */
  #turn: Promise<unknown> = Promise.resolve()
  #listing: Promise<unknown> = Promise.resolve()
  readonly #refused = new Map<string, number>()
  /** How to tell whether an output came, for what this device reported. */
  readonly #delivered = new Map<string, (output: Uint8Array | null) => Promise<boolean>>()

  constructor(options: ComputeDeskOptions) {
    fixedBytes(options.secret)
    this.#o = options
    this.#signer = options.signer ?? keySigner(options.ledger.session.identity)
    this.#me = this.#signer.principalId
    this.#report = options.report ?? (() => undefined)
    this.#place = `${options.ledger.session.logId}/${options.ledger.domain}/${toHex(options.market.at)}`
  }

  /** What the market goes by, and its plans. */
  async terms(): Promise<{ readonly market: ComputeMarket; readonly plans: ComputePlans }> {
    if (this.#terms) return this.#terms
    const row = await this.#o.ledger.state(this.#o.market.at, MARKET_KEY)
    if (!row) throw new Error('COMPUTE_NO_MARKET: no market stands there')
    const market = ComputeMarket.decode(row)
    return this.#terms = { market, plans: computeMarket(this.#o.market, market) }
  }

  // --- What is secret, and what is kept ---

  #derive(what: 'coin' | 'nonce', job: Uint8Array): Uint8Array { return prefixedHash('chronolog-ledger/compute/desk/v1\0', this.#o.secret, utf8(what), job) }
  #at(what: 'word' | 'key' | 'opening' | 'judges' | 'output' | 'kept', id: string): string { return `chronolog-ledger/compute-desk/v1/${this.#place}/${what}/${id}` }
  async #keep(key: string, bytes: Uint8Array): Promise<void> { await this.#o.journal.put(key, bytes, { durability: 'strict' }) }
  /** The jobs that something is kept for until they have ended. */
  async #keptFor(): Promise<readonly string[]> { const row = await this.#o.journal.get(this.#at('kept', '')); return row ? JSON.parse(new TextDecoder().decode(row)) as string[] : [] }
  /** The same for something that is needed for no longer than its job. The list first: a job without anything harms nothing. */
  async #keepFor(what: 'word' | 'opening' | 'judges', id: string, bytes: Uint8Array): Promise<void> {
    // One after the other, since the list is written whole
    const listed = this.#listing.then(async () => {
      const kept = await this.#keptFor()
      if (!kept.includes(id)) await this.#keep(this.#at('kept', ''), utf8(JSON.stringify([...kept, id])))
    })
    this.#listing = listed.catch(() => undefined)
    await listed
    await this.#keep(this.#at(what, id), bytes)
  }
  /** Drops what is kept for jobs that have ended for good. One that is gone only here and now may still come back with its bond. */
  async #tidy(): Promise<void> {
    const { ledger, market: { at }, journal } = this.#o, kept = await this.#keptFor()
    if (kept.length === 0) return
    const standing = computeJobs(await ledger.stateOf(at)), gone = kept.filter(id => !standing.has(id))
    if (gone.length === 0) return
    const read = await ledger.readFinal(...gone.map(id => ({ kind: 'state' as const, account: at, rowKey: jobKey(fromHex(id)) })))
    const ended = read.kind === 'final' ? gone.filter((_, i) => read.answers[i] === null) : []
    if (ended.length === 0) return
    for (const id of ended) for (const what of ['word', 'opening', 'judges'] as const) await journal.delete?.(this.#at(what, id))
    this.#listing = this.#listing.then(async () => this.#keep(this.#at('kept', ''), utf8(JSON.stringify((await this.#keptFor()).filter(id => !ended.includes(id)))))).catch(() => undefined)
    await this.#listing
  }
  /** What this device said of a job: the 40 bytes, and for an executor its output behind them. The first one stays, since its hash may be out. */
  async #word(id: string, say?: Uint8Array): Promise<{ readonly showing: Showing; readonly output: Uint8Array } | null> {
    let kept = await this.#o.journal.get(this.#at('word', id))
    if (!kept && say) { await this.#keepFor('word', id, say); kept = say }
    return kept && { showing: { claim: kept.slice(0, 40), nonce: this.#derive('nonce', fromHex(id)) }, output: kept.slice(40) }
  }

  // --- Entries ---

  /**
   * Enters something about a job, and says whether it counts. The same again is the same entry. One that was refused is tried anew at the next pass where the ledger still
   * wants it, such as after one that came a moment too early.
   */
  async #enter(what: string, id: string, plan: IntentPlan, content: readonly string[] = []): Promise<boolean> {
    const { ledger } = this.#o, name = `${what}.${id}`, tried = this.#refused.get(name) ?? 0
    if (tried >= TRIES) return false
    const commandId = `compute.${name}.${tried}`
    const terms = await ledger.terms(), drawn = await draw(terms, { ...plan, once: { at: this.#me, id: onceId(null, sha256(utf8(commandId)).slice(4)) } }, below => ledger.needs(below), this.#me)
    const entry = signDrawn(terms, drawn, [this.#signer])
    const { outcome } = await ledger.submit(entry, { commandId, approved: idOf(entry), keys: [this.#signer.publicKey], content })
    if (outcome === 'accepted' || outcome === 'pending') return true
    this.#refused.set(name, tried + 1)
    this.#report(`${what} refused`, new Error(`COMPUTE_REFUSED: ${outcome}`))
    return false
  }

  /** Content by its reference, or null where nobody has it. */
  async content(ref: string): Promise<Uint8Array | null> {
    const { cas, session } = this.#o.ledger, hash = parseCasRef(ref)
    const gone = (error: unknown) => error instanceof Error && (error.message === 'CAS_BLOB_READ_LIMIT_EXCEEDED' || error.message.startsWith('CONTENT_MISSING'))
    const read = () => readBlobDag(cas, hash, 'any', { maxBytes: MAX_RUN_CONTENT_BYTES })
    try {
      // Part of it may be here: then reading it fails, and the rest is fetched
      const here = await read().catch((error: unknown) => { if (error instanceof Error && error.message === 'CAS_BLOB_READ_LIMIT_EXCEEDED') throw error; return null })
      if (here) return here
      await session.fetchContent([hash])
      return await read()
    } catch (error) {
      if (gone(error)) return null
      throw error
    }
  }

  // --- The executor ---

  async offer(key: Uint8Array): Promise<void> {
    const { offers, ledger, market } = this.#o
    if (!offers) throw new TypeError('compute: this desk was given nothing to offer')
    const { bond, longestMs, leastPrice, checks } = offers, { plans } = await this.terms()
    const [row, kem] = await ledger.read({ kind: 'state', account: market.at, rowKey: executorKey(this.#me) }, { kind: 'state', account: market.at, rowKey: kemKeyOf(this.#me) })
    const mine = row && ComputeExecutor.decode(row), deposit = mine && mine.bond >= bond ? 0n : bond - (mine?.bond ?? 0n)
    if (mine && kem && deposit === 0n && equalBytes(kem, key) && mine.longestMs === longestMs && mine.leastPrice === leastPrice && (mine.slot !== null) === checks) return
    // The same offer can come again after another one, so it has no name of its own; that it stands already was looked at
    if (!await this.#enter('offer', toHex(crypto.getRandomValues(new Uint8Array(16))), plans.offer(this.#me, { kemKey: key, deposit, longestMs, leastPrice, checks }))) throw new Error('COMPUTE_OFFER_REFUSED')
  }
  async *asks(signal: AbortSignal): AsyncGenerator<RunAsk> { for await (const { asks } of this.#passes(signal)) yield* asks }
  /** Fixes what this device will show, and keeps it. The output goes out only with that: after the peers have reported. */
  async claim(ask: RunAsk, said: Uint8Array, output: Uint8Array): Promise<void> {
    const word = (await this.#word(ask.id, concatBytes(fixedBytes(said, 40), output)))!, job = await this.#job(ask.id)
    if (job?.phase !== 'open') return
    await this.#enter('claim', ask.id, (await this.terms()).plans.claim(fromHex(ask.id), this.#me, word.showing, contentRef(word.output)))
  }
  async refuse(ask: RunAsk, code: RunRefusal): Promise<void> {
    const job = await this.#job(ask.id)
    if (job?.phase === 'open') await this.#refuse(ask.id, job, code)
  }
  async #refuse(id: string, job: ComputeJob, code: RunRefusal): Promise<void> { await this.#enter('refuse', id, (await this.terms()).plans.refuse(fromHex(id), job, this.#me, code)) }

  // --- Who is drawn ---

  async *checks(signal: AbortSignal): AsyncGenerator<RunCheck> { for await (const { checks } of this.#passes(signal)) yield* checks }
  /** Fixes what this device found (null: the opening doesn't open) and keeps it. It is shown once the executor has shown. After a restart `checks` names the job again, so that `delivered` is there for it. */
  async report(ask: RunAsk, said: Uint8Array | null, delivered: (output: Uint8Array | null) => Promise<boolean>): Promise<void> {
    const word = (await this.#word(ask.id, said ? fixedBytes(said, 40) : garbled()))!
    this.#delivered.set(ask.id, delivered)
    const mine = this.#peerOf(await this.#job(ask.id))
    if (mine && !mine.said) await this.#enter('report', ask.id, (await this.terms()).plans.report(fromHex(ask.id), this.#me, word.showing))
  }

  // --- The buyer ---

  /** Who will read a job, in a sentence: what an app shows before anything is sealed. `peers` has to be said for a sealed request. */
  async whoReads(executor: Uint8Array, { peers, chanceBps = USUAL_CHANCE_BPS }: { readonly peers: bigint; readonly chanceBps?: bigint }): Promise<string> {
    const { ledger, market } = this.#o, row = (who: Uint8Array) => ({ kind: 'state', account: market.at, rowKey: executorKey(who) }) as const
    const [count, theirs, own] = await ledger.read({ kind: 'state', account: market.at, rowKey: PEERS_KEY }, row(executor), row(this.#me))
    const listed = (x: Uint8Array | null) => x && ComputeExecutor.decode(x).slot !== null ? 1n : 0n
    const apart = listed(theirs) + (equalBytes(executor, this.#me) ? 0n : listed(own))
    return whoReads({ peers, chanceBps, listed: count ? PeerCount.decode(count) : 0n, apart, judges: (await this.#judges()).length })
  }
  /** Asks for a run, and gives the job's id. Of a sealed request the content key is kept before: without it the output can't be read. Asked again, as after a crash, it gives the job that is open for this request. */
  async ask({ request, content, key, peers, ...rest }: DeskAsk): Promise<Uint8Array> {
    const { ledger, market } = this.#o, { plans } = await this.terms(), { work, sealed, maxFuel, runs } = readRunRequest(request)
    if (sealed !== (key !== null)) throw new TypeError('compute: a sealed request comes with its key, a public one with null')
    if (sealed && peers === undefined) throw new TypeError('compute: say how many more may read a sealed request (peers; 0 is an answer)')
    if (refOf(contentRef(content)) !== work) throw new TypeError('compute: this is not the content that the request names')
    // What an executor would refuse is an error here
    if (key) await openWorkWith(key, request, content, this.#o.runIdOf)
    const named = runRequestContent(request), hash = contentRef(named)
    for (const [id, job] of computeJobs(await ledger.stateOf(market.at))) if (equalBytes(job.buyer, this.#me) && equalBytes(job.request, hash)) return fromHex(id)
    const count = await ledger.state(market.at, buyerKey(this.#me)), number = count ? JobCount.decode(count) : 0n
    const job = computeJobId(market.at, this.#me, number), id = toHex(job)
    if (key) await this.#keep(this.#at('key', id), key)
    const refs = [await ledger.putContent(named), await ledger.putContent(content)]
    const plan = plans.ask({ ...rest, buyer: this.#me, number, request: hash, work: fromHex(work.slice(REF.length)), executor: fromHex(runs.executor), maxUnits: BigInt(maxFuel), coin: this.#derive('coin', job), sealed, peers: peers ?? USUAL_PEERS })
    if (!await this.#enter('ask', id, plan, refs)) throw new Error('COMPUTE_ASK_REFUSED')
    return job
  }
  /** What came of a job that this device asked for: the 40 bytes that were claimed and the output as it was delivered. Null: nothing yet. */
  async result(job: Uint8Array): Promise<{ readonly claim: Uint8Array; readonly output: Uint8Array; readonly key: Uint8Array | null } | null> {
    const id = toHex(job), key = await this.#o.journal.get(this.#at('key', id)), kept = await this.#o.journal.get(this.#at('output', id))
    if (kept) return { claim: kept.slice(0, 40), output: kept.slice(40), key }
    const shown = this.#shownInLog(job), output = shown && await this.content(refOf(shown.output))
    return shown && output ? { claim: shown.claim, output, key } : null
  }
  /** What the executor of a job showed, from its entry: the job's row goes when it ends, and that may have been while this device was away. */
  #shownInLog(job: Uint8Array): { readonly claim: Uint8Array; readonly output: Uint8Array } | null {
    const { ledger: { session, domain }, market } = this.#o
    const shownBy = ({ parts }: { readonly parts: readonly { readonly input?: unknown; readonly outcome?: string }[] }) => {
      for (const { input, outcome } of parts) if (outcome === 'accepted' && input instanceof Uint8Array) {
        for (const ask of BookInput.decode(Payload.decode(input).book.input).deal.asks) if (equalBytes(ask.at, market.at) && ask.input) {
          const wish = ComputeWish.decode(ask.input)
          if (wish.kind === 'show' && wish.output && equalBytes(wish.jobId, job)) return { claim: claimOf(wish.result, wish.units), output: wish.output }
        }
      }
      return null
    }
    for (const command of [...session.provisionalCommands(domain)].reverse()) { const found = shownBy(command); if (found) return found }
    for (let before: { readonly authorTimeMs: number; readonly factId: string } | undefined; ;) {
      const page = session.finalCommands(domain, { last: true, ...before && { before } })
      for (const command of [...page].reverse()) { const found = shownBy(command); if (found) return found }
      const first = page[0]
      if (!first || first.authorTimeMs === null) return null
      before = { authorTimeMs: first.authorTimeMs, factId: first.factId }
    }
  }
  /** This device needs nothing of the job any more. */
  async forget(job: Uint8Array): Promise<void> { for (const what of ['key', 'output'] as const) await this.#o.journal.delete?.(this.#at(what, toHex(job))) }
  /** The output can't be had or doesn't open: the executor has to show it once more, or loses its bond. */
  async missing(job: Uint8Array): Promise<boolean> { return this.#enter('missing', toHex(job), (await this.terms()).plans.missing(job, this.#me)) }
  /** Something else came out here. It costs a bond, which is lost unless the judges agree. */
  async challenge(job: Uint8Array): Promise<boolean> {
    const row = await this.#job(toHex(job))
    return row !== null && this.#enter('challenge', toHex(job), (await this.terms()).plans.challenge(job, row, this.#me))
  }

  // --- The judges ---

  /** Those who judge here: the members of the market's account. */
  async #judges(): Promise<readonly Uint8Array[]> {
    const row = await this.#o.ledger.state((await this.terms()).market.checkers, RULES_KEY)
    return row ? AccountRules.decode(row).own.members.map(m => m.who) : []
  }
  /** The jobs that wait for the judges, as far as they are final, for a `ResultChecker` with `run` as the job's id. */
  async toJudge(): Promise<readonly Uint8Array[]> {
    const { market } = await this.terms(), now = this.#now(), found: Uint8Array[] = []
    for (const { key, final } of await this.#seen(() => true)) if (final && isJudged(final, market, now) && !await this.#noted(key)) found.push(key)
    return found
  }
  /** What a judge needs to run a job again (`evaluateRequests` of Chronolog OS). `job`: its id in hex. Null: there is nothing to judge. */
  async toCheck(job: string): Promise<{ readonly request: RunRequest; readonly said: Uint8Array; readonly work: Uint8Array | null; readonly openings: readonly Uint8Array[]; readonly output: Uint8Array | null } | null> {
    const row = await this.#job(job)
    if (!row?.shown || !row.output) return null
    const named = await this.content(refOf(row.request)), request = named && requestOf(row, named)
    if (!request) return null
    const openings: Uint8Array[] = []
    for (const ref of [row.openings.executor, row.openings.buyer]) { const opening = ref && await this.content(refOf(ref)); if (opening) openings.push(opening) }
    return { request, said: row.shown, work: await this.content(request.work), openings, output: await this.content(refOf(row.output)) }
  }

  // --- What is due ---

  #now(): bigint { return BigInt(this.#o.ledger.session.nowMs()) }
  async #job(id: string): Promise<ComputeJob | null> { const row = await this.#o.ledger.state(this.#o.market.at, jobKey(fromHex(id))); return row && ComputeJob.decode(row) }
  #peerOf(job: ComputeJob | null) { return job?.drawn.find(p => equalBytes(p.who, this.#me)) ?? null }
  async #noted(job: Uint8Array): Promise<boolean> {
    const { at, key } = resultAt({ at: (await this.terms()).market.checkers, program: new Uint8Array(32) }, job)
    return await this.#o.ledger.state(at, key) !== null
  }
  async #seen(about: (job: ComputeJob) => boolean): Promise<Seen[]> {
    const { ledger, market: { at } } = this.#o, { market } = await this.terms(), now = this.#now()
    const jobs = [...computeJobs(await ledger.stateOf(at))].filter(([, job]) => about(job)).map(([id, job]) => ({ id, key: fromHex(id), job }))
    if (jobs.length === 0) return []
    const read = await ledger.readFinal(...jobs.map(({ key }) => ({ kind: 'state' as const, account: at, rowKey: jobKey(key) })))
    return jobs.map(({ id, key, job }, i) => {
      const row = read.kind === 'final' ? read.answers[i] ?? null : null, final = row && ComputeJob.decode(row), { phase, sinceMs } = jobStage(job, market, now)
      return { id, key, job, stage: phase, sinceMs, final, finalStage: final && read.kind === 'final' ? jobStage(final, market, BigInt(read.cut.throughMs)).phase : null }
    })
  }

  /** One look at the ledger: does what is due by now, and gives what is to be run. `asks` and `checks` do this whenever something changes. */
  pass(): Promise<DeskPass> {
    const done = this.#turn.then(() => this.#pass())
    this.#turn = done.catch(() => undefined)
    return done
  }
  async #pass(): Promise<DeskPass> {
    const asks: RunAsk[] = [], checks: RunCheck[] = [], mine = (who: Uint8Array) => equalBytes(who, this.#me)
    for (const seen of await this.#seen(job => mine(job.buyer) || mine(job.executor) || this.#peerOf(job) !== null || job.challenge !== null && mine(job.challenge.who))) {
      try {
        if (mine(seen.job.buyer)) await this.#asBuyer(seen)
        if (await this.#settle(seen)) continue
        if (mine(seen.job.executor)) asks.push(...await this.#asExecutor(seen))
        if (this.#peerOf(seen.job)) checks.push(...await this.#asPeer(seen))
      } catch (error) {
        // The next pass tries it again
        this.#report('job not looked after', error)
      }
    }
    await this.#tidy()
    return { asks, checks }
  }
  /**
   * Whether it is time for a step that belongs to this stage. What tells others something waits until the stage is final, so that nobody can still change what they said before.
   * Where that takes more than half of the time there is, it goes by what stands now: a log that is slow to settle costs no bond.
   */
  #due({ stage, sinceMs, finalStage }: Seen, at: JobStage, ms: bigint): boolean { return stage === at && (finalStage === at || this.#now() >= sinceMs + ms / 2n) }

  async #settle({ id, key, job }: Seen): Promise<boolean> {
    const { market, plans } = await this.terms()
    if (!canSettle(job, market, this.#now(), await this.#noted(key)) || !await this.#enter('settle', id, plans.settle(key, job))) return false
    this.#delivered.delete(id)
    return true
  }

  async #asBuyer(seen: Seen): Promise<void> {
    const { id, key, job, stage, final } = seen, { plans } = await this.terms()
    // Before the claim is final its executor could still put another one in its place, and would know the coin
    if (stage === 'claimed' && final?.phase === 'claimed') await this.#enter('toss', id, plans.toss(key, this.#derive('coin', key)))
    if (job.shown && job.output && !await this.#o.journal.get(this.#at('output', id))) {
      // The job's row goes when it ends
      const output = await this.content(refOf(job.output))
      if (output) await this.#keep(this.#at('output', id), concatBytes(job.shown, output))
    }
    await this.#openToJudges(seen, async () => this.#o.journal.get(this.#at('key', id)))
  }

  async #asExecutor(seen: Seen): Promise<RunAsk[]> {
    const { id, key, job, stage, finalStage, sinceMs } = seen, { market, plans } = await this.terms()
    if (stage === 'open' && finalStage === 'open') {
      const named = await this.content(refOf(job.request)), request = named && requestOf(job, named)
      if (request) return [this.#askOf(seen, request)]
      // It may still be on its way
      if (named || this.#now() >= sinceMs + market.takeMs / 2n) await this.#refuse(id, job, named ? 'unreadable' : 'incomplete')
      return []
    }
    if (job.sealed && !job.opened && this.#due(seen, 'drawn', market.openMs)) {
      const ref = await this.#opening('opening', seen, job.drawn.map(p => p.who), () => this.#contentKey(job))
      if (ref) await this.#enter('open', id, plans.open(key, this.#me, fromHex(ref.slice(REF.length))), [ref])
    }
    if (this.#due(seen, 'ready', market.showMs) || this.#due(seen, 'asked', market.showMs)) {
      const word = await this.#word(id)
      if (!word) throw new Error('COMPUTE_WORD_LOST: the journal has nothing of what this device claimed')
      const ref = await this.#o.ledger.putContent(word.output)
      // Once more only after `missing`, and then under another name
      await this.#enter(stage === 'asked' ? 'show-again' : 'show', id, plans.show(key, this.#me, word.showing, { output: fromHex(ref.slice(REF.length)) }), [ref])
    }
    await this.#openToJudges(seen, () => this.#contentKey(job))
    return []
  }

  async #asPeer(seen: Seen): Promise<RunCheck[]> {
    const { id, key, job, stage, sinceMs, finalStage } = seen, { market, plans } = await this.terms(), mine = this.#peerOf(job)!, tell = this.#delivered.get(id)
    if (stage === 'seen' && mine.said && !mine.shown && tell) {
      if (!this.#due(seen, 'seen', market.showMs)) return []
      const word = await this.#word(id), output = job.output && await this.content(refOf(job.output))
      // An output that nobody hands out may still be on its way
      if (!word || !output && this.#now() < sinceMs + market.showMs / 2n) return []
      const opened = !equalBytes(word.showing.claim, garbled()), delivered = opened && await tell(output)
      if (await this.#enter('tell', id, plans.show(key, this.#me, word.showing, { delivered }))) this.#delivered.delete(id)
      return []
    }
    const checkMs = market.openMs + job.deadlineMs - job.askedMs
    // Reported, and not by this process: whoever runs it is asked again, which finds its word and comes to `report` with it
    const again = mine.said !== null && mine.shown === null && !tell && (stage === 'drawn' || stage === 'ready' || stage === 'seen')
    if (!again && !(stage === 'drawn' && finalStage === 'drawn' && !mine.said && job.opened)) return []
    const named = await this.content(refOf(job.request)), request = named && requestOf(job, named)
    if (!request) return []
    let opening: Uint8Array | null = null
    if (job.sealed) {
      opening = job.openings.executor && await this.content(refOf(job.openings.executor))
      if (!opening) {
        // One that can't be had opens nothing
        if (!again && this.#now() < sinceMs + checkMs / 2n) return []
        opening = new Uint8Array()
      }
    }
    return [{ ...this.#askOf(seen, request), opening, untilMs: Number(sinceMs + (again ? checkMs + 2n * market.showMs : checkMs)) }]
  }

  #askOf({ id, job }: Seen, request: RunRequest): RunAsk {
    return { place: this.#place, id, request, deadlineMs: Number(job.deadlineMs), pays: { maxUnits: job.maxUnits, price: job.price } }
  }
  /** What opens a job's input, with the key that it was sealed to. */
  async #contentKey(job: ComputeJob): Promise<Uint8Array | null> {
    const named = await this.content(refOf(job.request)), request = named && requestOf(job, named), box = request && await this.content(request.work)
    if (!request || !box) return null
    for (const secretKey of this.#o.secretKeys ?? []) {
      try { return (await openWork(request, box, secretKey, this.#o.runIdOf)).key } catch (error) { if (!(error instanceof RunFormatError)) throw error }
    }
    return null
  }
  /** Content that lets these read a job, by its reference: made once, then the same again. Null: there is nobody to open it to, or nothing to open it with. */
  async #opening(what: 'opening' | 'judges', { id, job }: Seen, to: readonly Uint8Array[], contentKey: () => Promise<Uint8Array | null>): Promise<string | null> {
    const { ledger, market } = this.#o
    let bytes = await this.#o.journal.get(this.#at(what, id))
    if (!bytes) {
      const key = await contentKey(), named = await this.content(refOf(job.request)), request = named && requestOf(job, named)
      const readers: { readonly to: string; readonly key: Uint8Array }[] = []
      for (const who of to) { const theirs = await ledger.state(market.at, kemKeyOf(who)); if (theirs) readers.push({ to: toHex(who), key: theirs }) }
      if (!key || !request || readers.length === 0) return null
      bytes = await makeOpening(runRequestId(request), key, readers)
      await this.#keepFor(what, id, bytes)
    }
    return ledger.putContent(bytes)
  }
  /** If it is for the judges, buyer and executor both let them read it: each of them would lose by their silence. */
  async #openToJudges(seen: Seen, contentKey: () => Promise<Uint8Array | null>): Promise<void> {
    const { id, key, job } = seen, { market, plans } = await this.terms()
    if (!job.sealed || !isJudged(job, market, this.#now()) || await this.#noted(key)) return
    const ref = await this.#opening('judges', seen, await this.#judges(), contentKey), there = equalBytes(job.executor, this.#me) ? job.openings.executor : job.openings.buyer
    if (ref && !(there && refOf(there) === ref)) await this.#enter('open-judges', id, plans.open(key, this.#me, fromHex(ref.slice(REF.length))), [ref])
  }

  /** A pass at once, then whenever there may be something new, until `signal`. */
  async *#passes(signal: AbortSignal): AsyncGenerator<DeskPass> {
    const { ledger: { session }, pollMs = 2_000 } = this.#o
    let changed = false, wake: () => void = () => undefined
    const leave = session.onChange(() => { changed = true; wake() }), ended = () => { wake() }
    signal.addEventListener('abort', ended, { once: true })
    try {
      while (!signal.aborted) {
        changed = false
        const found = await this.pass().catch((error: unknown) => { this.#report('market not read', error); return null })
        if (signal.aborted) return
        if (found) yield found
        // So that what comes close together is one pass
        await new Promise(resolve => { setTimeout(resolve, SETTLE_MS) })
        if (signal.aborted || changed) continue
        await new Promise<void>(resolve => {
          const timer = setTimeout(resolve, pollMs)
          wake = () => { clearTimeout(timer); resolve() }
        })
      }
    } finally {
      leave()
      signal.removeEventListener('abort', ended)
    }
  }
}
