import { describe, expect, it } from 'vitest'
import { generateMlKemKeyPair } from '@chronolog/peer-session'
import { MemoryBytesStore } from '@chronolog/peer-session/kernel'
import {
  openOutput, openWork, openWorkWith, readOpening, runRequest, runRequestId, saidOf, sealOutput, sealWork, encodeRunWork, type RunAsk, type RunRequest, type RunWork,
} from '@chronolog/derivations/runs'
import { contentRef, encodeGenesis, equalBytes, fromHex, sha256, toHex, utf8 } from '@chronolog-ledger/core'
import { asset, computeJobs, ComputeExecutor, executorKey, keySigner, marketTerms, newComputeMarket, newJudges, type ComputeJob, type Contract } from '@chronolog-ledger/kit'
import { ComputeDesk, requestOf, runRequestContent, type DeskPass, type RunCheck } from './compute-desk.js'
import { loadContract, loadLedgerPrograms } from './content.js'
import { LEDGER_DOMAIN, type LedgerSession } from './ledger-session.js'
import { onceNo } from './ordered.fixture.js'
import { admitAs, createLedgerLog, createLogIdentity, openLedger, reconcilePeerSessions } from './replica.js'
import { ResultChecker } from './result-checker.js'
import { beginning, enter, genesisOf, give, signed } from './testing.js'

const QUIET = 1_000, MINUTE = 60_000, NAMES = ['buyer', 'executor', 'peer', 'judge'] as const
type Name = typeof NAMES[number]
/** Some id of a run, made of its record. What makes it is Chronolog OS's; the desk is handed it. */
const runIdOf = (record: unknown): string => { const { fn, inputs, context, answers } = record as RunWork['record']; return toHex(sha256(utf8(JSON.stringify([fn, inputs, context, answers])))) }
const ref = (name: string) => `cas:sha256-${toHex(sha256(utf8(name)))}`
const FUEL = 1_000_000_000
const work: RunWork = { format: 'chronolog-run-work/v1', record: { format: 'chronolog-run-record/v1', fn: ref('a program'), inputs: 'twenty-one, twice', context: null, answers: [] }, nodes: [] }
/** What the program gives, or what somebody makes up. */
const ANSWER = 'forty-two', MADE_UP = 'forty-three'
const claimed = (salt: Uint8Array, answer: string) => saidOf(salt, new Uint8Array([...sha256(utf8(answer)), 0, 0, 0, 1]), FUEL)

/** Four people with a replica each, a market, and desks over journals that stay when a desk goes. */
async function setup() {
  const clock = { t: 1_000_000 }, now = () => clock.t, ids = NAMES.map(() => createLogIdentity()), [owner, ...others] = ids
  const { genesis, entries } = createLedgerLog({
    creator: owner!, createdAtMs: clock.t, finality: { signers: { roles: ['owner', 'admin'] }, quietMs: QUIET, intervalMs: 0 }, initialAuthority: others.flatMap(o => admitAs(o.id, 'admin')),
  })
  const replicas = await Promise.all(ids.map(identity => openLedger({ genesis, identity, now }))) as [LedgerSession, LedgerSession, LedgerSession, LedgerSession]
  const on = Object.fromEntries(NAMES.map((n, i) => [n, replicas[i]!])) as Record<Name, LedgerSession>
  const signer = Object.fromEntries(NAMES.map((n, i) => [n, keySigner(ids[i]!)])) as Record<Name, ReturnType<typeof keySigner>>
  const who = Object.fromEntries(NAMES.map(n => [n, signer[n].principalId])) as Record<Name, Uint8Array>
  await give(on.buyer, entries)

  // Nothing here brings a replica content: what one of them stores comes to the others when they sync, but for what is withheld
  const stored = new Map<string, Uint8Array>(), withheld = new Set<string>(), puts = new Map(replicas.map(l => [l, l.putContent.bind(l)]))
  for (const l of replicas) l.putContent = async content => {
    const bytes = typeof content === 'string' ? utf8(content) : content, at = await puts.get(l)!(bytes)
    stored.set(at, bytes)
    return at
  }
  const sync = async () => {
    for (const [at, bytes] of stored) if (!withheld.has(at)) { for (const put of puts.values()) await put(bytes); stored.delete(at) }
    for (const [i, a] of replicas.entries()) for (const b of replicas.slice(i + 1)) await reconcilePeerSessions(a.session, b.session)
  }
  const round = async (ms: number) => {
    clock.t += ms
    for (const l of replicas) await l.session.publishVotes()
    await sync()
  }
  const settle = async () => { await sync(); await round(1); await round(QUIET + 10); await round(1) }

  const usd = asset({ logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN }, who.buyer, { name: 'TEST_USD', supply: 'fixed' })
  const programs = await loadLedgerPrograms(), account = loadContract('account'), compute = loadContract('compute')
  const start = encodeGenesis(genesisOf({ assets: [usd], accounts: NAMES.map(n => ({ owner: who[n], resourceId: usd.resourceId, amount: 100_000n })) }))
  for (const content of [programs.rules, programs.book, start, account.bytes, compute.bytes]) for (const put of puts.values()) await put(content)
  await on.buyer.bind({ ...programs, contracts: [account.bytes, compute.bytes] }, start)
  await sync()
  const begin = async (plan: ReturnType<typeof newComputeMarket>, name: string, n: number): Promise<Contract> => {
    const entry = await signed(on.buyer, { ...plan, signers: [who.buyer], once: { id: onceNo(n) } }, [signer.buyer])
    expect((await enter(on.buyer, entry, { commandId: name, authorTimeMs: ++clock.t })).outcome).toBe('accepted')
    return beginning(entry)
  }
  const checkers = await begin({ asks: [newJudges(account.id, [who.judge])] }, 'judges', 1)
  const terms = marketTerms({
    asset: usd.resourceId, checkers: checkers.at, judgeFee: 200n, takeMs: BigInt(10 * MINUTE), tossMs: BigInt(10 * MINUTE), openMs: BigInt(10 * MINUTE), showMs: BigInt(10 * MINUTE), windowMs: BigInt(10 * MINUTE), verdictMs: BigInt(10 * MINUTE),
  })
  const market = await begin(newComputeMarket(compute.id, terms), 'market', 2)
  await settle()

  const keys = Object.fromEntries(NAMES.map(n => [n, generateMlKemKeyPair()])) as Record<Name, ReturnType<typeof generateMlKemKeyPair>>
  const journals = Object.fromEntries(NAMES.map(n => [n, new MemoryBytesStore()])) as Record<Name, MemoryBytesStore>
  const problems: string[] = []
  const open = (n: Name) => new ComputeDesk({
    ledger: on[n], market, journal: journals[n], secret: sha256(utf8('the secret of ' + n)), secretKeys: [keys[n].secretKey], runIdOf,
    offers: { bond: n === 'judge' ? 0n : 5_000n, longestMs: n === 'judge' ? 0n : BigInt(60 * MINUTE), leastPrice: 1n, checks: n === 'peer' },
    report: (problem, error) => { problems.push(`${n}: ${problem}: ${error instanceof Error ? error.message : String(error)}`) },
  })
  const desks = Object.fromEntries(NAMES.map(n => [n, open(n)])) as Record<Name, ComputeDesk>
  const has = async (at: Uint8Array) => (await on.buyer.balances(at)).get(toHex(usd.resourceId)) ?? 0n
  const jobs = async (l = on.buyer): Promise<Map<string, ComputeJob>> => computeJobs(await l.stateOf(market.at))
  const exec = async (n: Name) => ComputeExecutor.decode((await on.buyer.state(market.at, executorKey(who[n])))!)
  return { clock, on, who, keys, journals, desks, open, problems, withheld, sync, settle, has, jobs, exec, checkers, market, terms }
}
type World = Awaited<ReturnType<typeof setup>>

/** All three who can be asked for something say what they offer. */
async function offered(w: World) {
  for (const n of ['executor', 'peer', 'judge'] as const) await w.desks[n].offer(w.keys[n].publicKey)
  await w.settle()
}
const sealed = (w: World) => sealWork(work, runIdOf(work.record), { maxFuel: FUEL, runs: { mode: 'trusted', executor: toHex(w.who.executor) } }, w.keys.executor.publicKey)
const asking = async (w: World) => {
  const { box, draft, key } = await sealed(w), request = runRequest(draft, `cas:sha256-${toHex(contentRef(box))}`)
  return { request, content: box, key, price: 100n, deadlineMs: BigInt(w.clock.t + 30 * MINUTE), chanceBps: 10_000n, peers: 1n }
}

/** What an executor of Chronolog OS does with an ask, with this answer. */
async function runs(w: World, ask: RunAsk, answer: string) {
  const desk = w.desks.executor, { key, salt } = await openWork(ask.request, (await desk.content(ask.request.work))!, w.keys.executor.secretKey, runIdOf)
  await desk.claim(ask, claimed(salt, answer), await sealOutput(key, runRequestId(ask.request), { output: answer, nodes: [] }))
}
/** And what one of its checkers does. */
async function checks(w: World, check: RunCheck, answer: string) {
  const desk = w.desks.peer, id = runRequestId(check.request), key = await readOpening(check.opening!, id, toHex(w.who.peer), w.keys.peer.secretKey)
  if (!key) { await desk.report(check, null, async () => false); return }
  const { salt } = await openWorkWith(key, check.request, (await desk.content(check.request.work))!, runIdOf)
  await desk.report(check, claimed(salt, answer), async output => output !== null && await openOutput(key, id, output).then(() => true, () => false))
}
/** Everybody's desk looks once, and what it gives is run. Then the others hear of it and it turns final. */
async function everybody(w: World, answers: { readonly executor?: string; readonly peer?: string } = {}, tries: (n: Name, what: () => Promise<void>) => Promise<void> = (_, what) => what()) {
  for (const n of ['buyer', 'executor', 'peer'] as const) await tries(n, async () => {
    const found: DeskPass = await w.desks[n].pass()
    for (const ask of found.asks) await runs(w, ask, answers.executor ?? ANSWER)
    for (const check of found.checks) await checks(w, check, answers.peer ?? ANSWER)
  })
  await w.settle()
}
const judge = (w: World) => new ResultChecker({
  ledger: w.on.judge, checkers: w.checkers,
  // As `evaluateRequests` of Chronolog OS: it opens the work by one of the openings and runs it
  evaluate: async run => {
    const it = await w.desks.judge.toCheck(toHex(run))
    if (!it?.work) return null
    for (const opening of it.openings) {
      const key = await readOpening(opening, runRequestId(it.request), toHex(w.who.judge), w.keys.judge.secretKey)
      if (key) return claimed((await openWorkWith(key, it.request, it.work, runIdOf)).salt, ANSWER)
    }
    return null
  },
})
async function until(w: World, done: () => Promise<boolean>, step: () => Promise<void>) {
  for (let i = 0; i < 20; i++) { if (await done()) return; await step() }
  throw new Error(`not done: ${w.problems.join('; ')}`)
}
const over = (w: World) => async () => (await w.jobs()).size === 0

describe('the desk of a market for computation', () => {
  it('brings a sealed job from its ask to its pay, and its output to who asked', async () => {
    const w = await setup()
    await offered(w)
    // The same offer once more is no entry
    const before = w.on.executor.session.provisionalCommands(LEDGER_DOMAIN).length
    await w.desks.executor.offer(w.keys.executor.publicKey)
    expect(w.on.executor.session.provisionalCommands(LEDGER_DOMAIN)).toHaveLength(before)
    expect(await w.desks.buyer.whoReads(w.who.executor, { peers: 1n, chanceBps: 10_000n })).toBe("The executor reads this. With chance 100 %, 1 more out of 1, whom you don't choose, reads it too. In a dispute the judge does.")

    const a = await asking(w), had = await w.has(w.who.buyer), job = await w.desks.buyer.ask(a), id = toHex(job)
    await expect(w.desks.buyer.ask({ ...a, peers: undefined })).rejects.toThrow('say how many more may read')
    // Asked again it is the same job
    expect(await w.desks.buyer.ask(a)).toEqual(job)
    expect((await w.jobs()).size).toBe(1)
    expect(had - await w.has(w.who.buyer)).toBe(200n)
    // Nobody begins before it is final
    await w.sync()
    expect((await w.desks.executor.pass()).asks).toEqual([])
    await w.settle()
    const { asks: [ask] } = await w.desks.executor.pass()
    expect(ask).toMatchObject({ id, request: a.request, deadlineMs: Number(a.deadlineMs), pays: { maxUnits: BigInt(FUEL), price: 100n } })
    await runs(w, ask!, ANSWER)
    // Neither the output nor what it says goes out with the claim, and the coin stays until the claim is final
    await w.sync()
    expect((await w.jobs()).get(id)).toMatchObject({ phase: 'claimed', shown: null, output: null })
    await w.desks.buyer.pass()
    expect((await w.jobs()).get(id)!.phase).toBe('claimed')
    await w.settle()
    await w.desks.buyer.pass()
    expect((await w.jobs()).get(id)!.phase).toBe('drawn')
    await w.settle()

    await until(w, over(w), () => everybody(w))
    const { key, output, claim } = (await w.desks.buyer.result(job))!
    expect((await openOutput(key, runRequestId(a.request), output)).output).toBe(ANSWER)
    expect(claim.length).toBe(40)
    expect(await w.exec('executor')).toMatchObject({ completed: 1n, checked: 1n, locked: 0n })
    expect([await w.has(w.who.executor), await w.has(w.who.peer)]).toEqual([95_100n, 95_100n])
    expect(w.problems).toEqual([])
    // What was kept for it alone is gone once its end is final
    for (const n of ['executor', 'peer'] as const) {
      await w.desks[n].pass()
      expect((await w.journals[n].keys()).filter(k => k.endsWith(id))).toEqual([])
    }
    await w.desks.buyer.forget(job)
    expect((await w.journals.buyer.keys()).filter(k => k.endsWith(id))).toEqual([])
  })

  it('comes to the same after a crash before and after each entry', async () => {
    const w = await setup(), crashed = new Set<string>(), met = new Set<string>()
    for (const n of NAMES) {
      const l = w.on[n], submit = l.submit.bind(l)
      l.submit = async (entry, write) => {
        // `compute.<what>.<job>.<try>`
        const what = `${n} ${write.commandId.split('.')[1]}`
        met.add(what)
        for (const when of ['before', 'after'] as const) if (!crashed.has(`${what} ${when}`)) {
          crashed.add(`${what} ${when}`)
          if (when === 'after') await submit(entry, write)
          throw new Error('CRASH')
        }
        return submit(entry, write)
      }
    }
    /** Whoever crashed begins anew over its journal. The desk tells of an error in a pass, and throws one that whoever runs programs caused. */
    const tries = async (n: Name, what: () => Promise<void>) => {
      for (let i = 0; i < 12; i++) {
        const told = w.problems.length, crash = await what().then(() => false, (error: unknown) => { if (error instanceof Error && error.message === 'CRASH') return true; throw error })
        if (!crash && !w.problems.slice(told).some(p => p.endsWith('CRASH'))) return
        w.desks[n] = w.open(n)
      }
      throw new Error(`${n} gets nowhere`)
    }
    for (const n of ['executor', 'peer', 'judge'] as const) await tries(n, () => w.desks[n].offer(w.keys[n].publicKey))
    await w.settle()
    const a = await asking(w)
    let job: Uint8Array = new Uint8Array()
    await tries('buyer', async () => { job = await w.desks.buyer.ask(a) })
    await w.settle()
    await until(w, over(w), () => everybody(w, {}, tries))
    expect([...met].sort()).toEqual(expect.arrayContaining(['buyer ask', 'buyer toss', 'executor claim', 'executor offer', 'executor open', 'executor show', 'judge offer', 'peer offer', 'peer report', 'peer tell']))
    expect([...crashed].filter(c => c.endsWith('after'))).toHaveLength(met.size)
    expect((await openOutput(a.key, runRequestId(a.request), (await w.desks.buyer.result(job))!.output)).output).toBe(ANSWER)
    // Each thing was done once: one job's pay, one check's, and one bond each
    expect([await w.has(w.who.executor), await w.has(w.who.peer), await w.has(w.who.buyer)]).toEqual([95_100n, 95_100n, 99_800n])
    expect(w.problems.filter(p => !p.endsWith('CRASH'))).toEqual([])
  })

  it('brings what differs before the judges, lets them read it, and settles by what they found', async () => {
    const w = await setup()
    await offered(w)
    const a = await asking(w), job = await w.desks.buyer.ask(a)
    await w.settle()
    await until(w, async () => (await w.desks.judge.toJudge()).length > 0, () => everybody(w, { executor: MADE_UP }))
    expect((await w.desks.judge.toJudge()).map(toHex)).toEqual([toHex(job)])
    // Buyer and executor have each let the judge read it by then, or do so now
    await everybody(w, { executor: MADE_UP })
    expect((await w.desks.judge.toCheck(toHex(job)))!.openings.length).toBeGreaterThan(0)
    expect(await judge(w).record(job, { commandId: 'verdict' })).toMatchObject({ status: 'recorded', outcome: 'accepted' })
    await w.settle()
    expect(await w.desks.judge.toJudge()).toEqual([])
    await until(w, over(w), () => everybody(w))
    expect(await w.exec('executor')).toMatchObject({ bond: 4_200n, slashes: 1n, locked: 0n })
    // Of the bond the judge has 200, and of the 600 left the peer a quarter
    expect([await w.has(w.checkers.at), await w.has(w.who.peer), await w.has(w.who.buyer)]).toEqual([200n, 95_250n, 100_350n])
  })

  it('refuses what it can\'t run, and looks for a while for what isn\'t there yet', async () => {
    const w = await setup()
    await offered(w)
    const a = await asking(w), named = `cas:sha256-${toHex(contentRef(runRequestContent(a.request)))}`
    w.withheld.add(named)
    // A replica fetches what an entry names when it is read: nobody having it is said where the executor reads
    const desk = w.desks.executor, read = desk.content.bind(desk)
    desk.content = async ref => w.withheld.has(ref) ? null : read(ref)
    await w.desks.buyer.ask(a)
    await w.settle()
    expect((await w.desks.executor.pass()).asks).toEqual([])
    expect((await w.jobs(w.on.executor)).size).toBe(1)
    w.clock.t += 5 * MINUTE
    await w.desks.executor.pass()
    // Nobody had it after half of the time there is to refuse
    expect((await w.jobs(w.on.executor)).size).toBe(0)
    await w.settle()
    expect(await w.has(w.who.buyer)).toBe(100_000n)
  })

  it('gives the loops of an executor what is there at once, and ends when told to', async () => {
    const w = await setup()
    await offered(w)
    await w.desks.buyer.ask(await asking(w))
    await w.settle()
    const stop = new AbortController(), seen: string[] = []
    for await (const ask of w.desks.executor.asks(stop.signal)) { seen.push(ask.id); stop.abort() }
    expect(seen).toEqual([...(await w.jobs()).keys()])
  })
})

describe('a request of a job', () => {
  it('has to say what its job says', () => {
    const executor = sha256(utf8('an executor')), at = contentRef(encodeRunWork(work))
    const request: RunRequest = runRequest({ run: runIdOf(work.record), sealed: false, maxFuel: FUEL, runs: { mode: 'trusted', executor: toHex(executor) } }, `cas:sha256-${toHex(at)}`)
    const job = { work: at, sealed: false, maxUnits: BigInt(FUEL), executor } as ComputeJob, content = runRequestContent(request)
    expect(requestOf(job, content)).toEqual(request)
    for (const other of [{ work: sha256(at) }, { sealed: true }, { maxUnits: BigInt(FUEL) + 1n }, { executor: sha256(executor) }]) expect(requestOf({ ...job, ...other }, content)).toBeNull()
    expect(requestOf(job, utf8('{}'))).toBeNull()
    expect(equalBytes(contentRef(content), contentRef(runRequestContent(request)))).toBe(true)
  })
})
