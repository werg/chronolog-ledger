/**
 * A ledger for an app that is proved in Lean (`formal/pay`, `@chronolog/ui`): what the app is told of somebody's money, and how a payment that it sends gets there. The bytes of a
 * payment are Lean's (`Pay.rules`). The key signs just these, which `ledger.submit` holds to the name of what is in the entry, and nothing else (`OnLedger.OnlyMade`).
 * Somebody's money lies in their account (`formal/pay/Person.lean`), which the key speaks for.
 */
import type { LogApplicationSession } from '@chronolog/peer-session/log-service'
import { assetId, Deal, EMPTY_OWN, EMPTY_OWN_BYTES, equalBytes, fromHex, Own, principalId, toHex, topic, verifyMLDSA65Sync, utf8 } from '@chronolog-ledger/core'
import { AccountRules, AccountWish, acting, AGENT_KEY, AgentState, BOOK_KEY, drawnFrom, drawUp, formatAmount, GOVERNANCE_KEY, GovernanceState, goesIn, idOf, isReady, newOnce, openPlan, openPlans, pay, personOf, PoolBook, PoolTicket, Right, rightKey, RULES_KEY, ticketKey, toSign, votesOf, type LedgerTerms, type OpenPlan, type Signable, type SignedEntry, type Contract } from '@chronolog-ledger/kit'
import { LEDGER_DOMAIN, LedgerSession, NoticeWatch, type Foretold, type RulesStand, type ShortNotice } from '@chronolog-ledger/runtime/page'
import { followEntry, type MakeWorld } from '@chronolog/ui/device'
import type { Standing } from '@chronolog/ui/sent'
import { TRANSACTION } from './asked.js'
import { ledgerParts } from './attestation.js'
import { askingFor } from './asking.js'
import type { AccountState, AgentControlState, CrossLedgerCommand, CrossLedgerHold, CrossLedgerSide, CrossLedgerState, PayState, PocketState, PoolState, SharedState } from './schemas.js'
import type { Approved, WorkerContext } from './worker.js'

/** What the ledger doesn't know: which asset the app is about, and what it calls people, by their principals. */
export interface About {
  /** The program of accounts (`account.wasm`), by its id, which the ledger has to have: what somebody has lies in theirs. */
  readonly accountProgram: Uint8Array
  readonly currency: { readonly name: string; readonly asset: Uint8Array }
  readonly people: readonly { readonly key: Uint8Array; readonly name: string }[]
  /** What else has a name in the approval window, by its principal in hex. */
  readonly names?: Readonly<Record<string, string>>
}

/** For the app that also sets money aside (`formal/pay/Account.lean`). */
export interface AccountAbout extends About {
  /** What offers are priced in. */
  readonly quoteCurrency: { readonly name: string; readonly asset: Uint8Array }
  /** Payments up to this go out with one press. Above it they stand on a sheet first. */
  readonly everyday: bigint
  /** The program of accounts for something set aside (`terms.wasm`), by its id, which the ledger has to have. */
  readonly termsProgram: Uint8Array
}

/** For the liquidity pool app (`formal/pay/Pool.lean` over `crates/contracts/market`). */
export interface PoolAbout {
  readonly accountProgram: Uint8Array
  readonly poolId: Uint8Array
  readonly poolProgram: Uint8Array
  readonly assetA: { readonly name: string; readonly asset: Uint8Array }
  readonly assetB: { readonly name: string; readonly asset: Uint8Array }
  readonly people: readonly { readonly key: Uint8Array; readonly name: string }[]
}
/** For the app of an account that several decide about (`formal/pay/Shared.lean` over `crates/contracts/account`). `people`: whom it can pay, and what its members are called. */
export interface SharedAbout extends About {
  readonly accountId: Uint8Array
  readonly name: string
}
/** For the app of whoever owns an agent's purse (`formal/pay/AgentControl.lean` over `crates/contracts/agent`). */
export interface AgentAbout extends About {
  readonly agentId: Uint8Array
  readonly agentProgram: Uint8Array
  readonly name: string
}
/** `said`: what the app was told became of it, and undefined before that. `waits`: whoever still waits for the first answer. */
interface Sent { readonly once: Uint8Array; readonly at: Uint8Array; readonly name: Uint8Array; factId: string | null; said: string | null | undefined; waits: ((why: string | null) => void) | null }

/**
 * The public key of somebody's passkey in this ledger (`ApprovalWindow.key`), or null as long as they haven't said which. The money is that key's then, the approval window signs
 * for it, and the key of this device owns nothing. Left out, the device's key pays.
 */
export interface Passkey { key: Uint8Array | null; /** Once they said which. */ readonly used?: (key: Uint8Array) => Promise<void> }

/** As the approval window has it: with more, nobody can read an amount. */
const MOST_DECIMALS = 18
/**
 * With how many places after the point an asset's amounts are written (`UiKit.amount`), by its definition. With another number the app would say a hundredth of what goes out, or a hundredfold,
 * so nobody who sets up a page says it. A definition is what its id is the hash of, so it is looked up once for each.
 */
const decimalsIn = (ledger: LedgerSession) => {
  const known = new Map<string, number>()
  return async ({ name, asset }: About['currency']): Promise<number> => {
    const id = toHex(asset), before = known.get(id)
    if (before !== undefined) return before
    const is = (await ledger.assets()).find(a => equalBytes(assetId(a.definition), asset))?.definition.displayDecimals
    if (is === undefined || is > MOST_DECIMALS) throw Object.assign(new Error(is === undefined ? `This ledger does not know ${name}` : `${name} has ${is} decimals, which is more than anybody can read`), { code: 'APP_CURRENCY_REFUSED' })
    known.set(id, is)
    return is
  }
}

const SENT = 64
const WORDS: Readonly<Record<string, string>> = {
  'deal:too_little': 'The account does not hold that much',
  // What was signed still carried what begins it, and nothing begins twice. What is shown next leaves that out
  'program:begun': 'The account began just now, by something else done with it. Nothing was paid: press again',
}
const inPlainWords = (code: string): string => WORDS[code] ?? `The ledger says ${code}`
const nat = (n: bigint) => (n <= BigInt(Number.MAX_SAFE_INTEGER) ? Number(n) : String(n))

/** Certified equivocation banner text from `LedgerSession.dispute()`, or null when history is undisputed (Spec 18 S3). */
const disputeMessage = (ledger: LedgerSession): string | null => {
  const d = ledger.dispute()
  if (!d) return null
  return `Committee equivocation at height ${d.fromHeight} (${d.signers.length} ${d.signers.length === 1 ? 'signer' : 'signers'}, ${d.facts.length} disputed ${d.facts.length === 1 ? 'fact' : 'facts'})`
}

const DAY_MS = 86_400_000
const inWords = (ms: number) => { const days = Math.round(ms / DAY_MS); return days >= 2 ? `${days} days` : `${Math.max(1, Math.round(ms / 3_600_000))} hours` }
/** What becomes of payments that wait here for others to agree, as this device tried them (`LedgerSession.foretell`). */
const then = (waits: readonly Foretold[]): string[] => {
  const n = (kind: Foretold['kind']) => waits.filter(w => w.kind === kind).length, said = ([['refused', 'would then be refused'], ['other', 'would then come to something else'], ['over', 'would be over before that'], ['untried', 'can\'t be tried yet']] as const)
    .flatMap(([kind, what]) => (n(kind) === 0 ? [] : [`${n(kind)} ${what}`]))
  return waits.length === 0 ? [] : [`Of ${waits.length === 1 ? 'the one payment' : `the ${waits.length} payments`} waiting here, ${said.length === 0 ? 'nothing would change' : said.join(', ')}`]
}
/** What everybody who has something here is told of the rules without asking (Spec 12 §4): what is decided and waits, and what came sooner than was promised. Null: nothing. */
export const changeMessage = ({ decides, noticeMs, waiting }: RulesStand, short: ShortNotice | null, waits: readonly Foretold[] = []): string | null => {
  const [next] = waiting, said = [
    ...short === null ? [] : [`Other rules hold now. ${inWords(short.promisedMs)} were promised to look at them, and this device ${short.seenMs < 3_600_000 ? 'had not seen them before' : `saw them for ${inWords(short.seenMs)}`}. ${short.open ? 'Whoever orders this ledger may have kept them back' : 'It was not open all that time'}`],
    ...next === undefined ? [] : [`${decides === 'voters' ? 'Its voters' : 'Its owner'} decided on other rules. They can hold from ${new Date(next.dueMs).toISOString().slice(0, 16).replace('T', ' ')} UTC on${next.noticeMs !== undefined && next.noticeMs < noticeMs ? `, and later changes then wait for ${next.noticeMs === 0 ? 'no time at all' : `only ${inWords(next.noticeMs)}`}` : ''}. Until then what holds now goes on`, ...then(waits)],
  ]
  return said.length === 0 ? null : `${said.join('. ')}.`
}

/** An entry with what its deal says: whatever an app signs, or lets others see, is a deal and nothing else. `signatures`: null for whoever enters it. */
const entered = async (ledger: LedgerSession, what: Signable, signatures: readonly (Uint8Array | null)[]): Promise<SignedEntry> => ({ ...await drawnFrom(what, below => ledger.needs(below)), signatures })
/** More fuel than a program asks for an empty input, since that also grows a little with the length (by 1 for some 700 bytes), and an app adds the length alone. */
const SPARE = 10
/** What a program needs for what it is asked, beside as much as that has bytes: the apps work out from this what they give it. A program never changes, so once is enough for each. */
const workOf = (ledger: LedgerSession) => {
  const known = new Map<string, number>()
  return async (program: Uint8Array): Promise<number> => {
    const id = toHex(program), work = known.get(id) ?? Number((await ledger.needs({ program, config: new Uint8Array(), input: new Uint8Array() })).fuel) + SPARE
    known.set(id, work)
    return work
  }
}

/** The account of the person whose principal that is (Spec 28 §13.8). */
const accountOf = (program: Uint8Array, key: Uint8Array): Uint8Array => personOf(program, key).at
/** What a proved app is told of the accounts, and of that of whoever looks (`Person.Own`). Uses an O(1) point query on `RULES_KEY` instead of scanning `LedgerTables`. */
const ownAccount = async (ledger: LedgerSession, work: (program: Uint8Array) => Promise<number>, program: Uint8Array, me: Uint8Array) => ledger.binding === null
  ? { program: toHex(program), work: 0, begun: false }
  : { program: toHex(program), work: await work(program), begun: (await ledger.state(accountOf(program, me), RULES_KEY)) !== null }
/** Names for the approval window: of people's keys and of their accounts. */
const named = (people: readonly { readonly key: Uint8Array; readonly name: string }[] = [], program?: Uint8Array) =>
  Object.fromEntries(people.flatMap(p => [[toHex(p.key), p.name], ...program ? [[toHex(accountOf(program, p.key)), p.name]] : []]))

/** The ledger that a world is about. A log can have several, and `several` one app over all of them. */
const ledgerOf = ({ app, domain = LEDGER_DOMAIN }: WorkerContext): LedgerSession => LedgerSession.on(app, { domain })

/** What is proved of a ledger and of the programs that an app speaks of there (`World.proofs`). Nothing as long as there is none. */
const proofsOf = (ledger: LedgerSession, programs: () => Promise<Omit<Parameters<typeof ledgerParts>[0], 'book'> | null>) => async () => {
  const of = await ledger.refusal() === null ? await programs() : null
  return of === null ? [] : ledgerParts({ ...of, book: ledger.config.book })
}

/** Shared Guard-backed ledger transport for `ofLedger`, `ofAccount`, `ofPool`, `ofAgent`, and `ofShared`. */
const ledgerTransport = (
  context: WorkerContext,
  later: (id: string, why: string | null) => Promise<void>,
  passkey: Passkey | undefined,
  namesFor: (app: LogApplicationSession) => Promise<Readonly<Record<string, string>>>,
  shared?: LedgerSession,
) => {
  const { app, identity } = context, ledger = shared ?? ledgerOf(context), payer = () => (passkey ? passkey.key : identity.publicKey), sent = new Map<string, Sent>()
  const became = async ({ once, at, name, factId }: Sent): Promise<string | null | undefined> => {
    if (factId === null) {
      const [{ mark }] = await ledger.read({ kind: 'mark', mark: { kind: 'once', onceId: once }, topic: topic('account', at) })
      return mark && equalBytes(mark.txId, name) ? null : undefined
    }
    const code = ledger.outcome(factId)
    return code === undefined || code === 'pending' ? undefined : code === 'accepted' ? null : inPlainWords(code)
  }
  const check = async (id: string, it: Sent): Promise<void> => {
    const why = await became(it)
    if (why !== undefined && why !== it.said) {
      it.said = why
      if (it.waits) { it.waits(why); it.waits = null } else await later(id, why)
    }
    if (it.factId !== null && ledger.status(it.factId) === 'final') sent.delete(id)
  }
  /** How an entry stands, as the ledger says it: refused in this page's words, and nothing that its signers contradict each other about is final. */
  const standing = (is: Standing): Standing => {
    if (is.is === 'pending' || is.is === 'undetermined') return is
    const open = ledger.dispute()?.facts.some(f => f.factId === is.fact) ?? false, { fact, before, dated } = is
    if (is.is !== 'refused') return open ? { fact, before, dated, is: 'taken', ends: true } : is
    const code = ledger.outcome(is.fact)
    return { ...is, final: is.final && !open, why: code === undefined || code === 'accepted' || code === 'pending' ? is.why : inPlainWords(code) }
  }
  const stop = app.onChange(() => { for (const [id, it] of sent) check(id, it).catch(() => {}) })
  const watch = new NoticeWatch(app.session.nowMs())
  let short: ShortNotice | null = null, tried: { readonly of: string | null; readonly waits: readonly Foretold[] } = { of: null, waits: [] }
  /** What stands over everything on the screen (`Finality.banners`). */
  const news = async (open: readonly Signable[] = []) => {
    if (ledger.binding === null) return { dispute: null, change: null }
    const stand = ledger.rulesStand, [next] = stand.waiting
    // Tried once for each change and each set of plans: it takes a copy of the state
    const of = next && open.length > 0 ? JSON.stringify([next.id, ledger.rulesName, open.map(what => toHex(idOf(what)))]) : null
    if (of !== tried.of) tried = { of, waits: of === null ? [] : await ledger.foretell(next!, await Promise.all(open.map(what => entered(ledger, what, what.deal.signers.map(() => null))))) }
    short = watch.look(ledger.rulesName, stand, app.session.nowMs()) ?? short
    return { dispute: disputeMessage(ledger), change: changeMessage(stand, short, tried.waits) }
  }
  return {
    ledger, payer, news, work: workOf(ledger),
    base: {
      ...passkey && { passkey: {
        creator: app.genesis.creator, get has() { return passkey.key !== null },
        async use(key: Uint8Array) {
          const own = Uint8Array.from(key)
          principalId(own)
          passkey.key = own
          await passkey.used?.(passkey.key)
        },
      } },
      concerns: () => true,
      async send(id: string, _: unknown, sign: (once: Uint8Array) => Uint8Array | null, ask: (kind: string, of: unknown) => Promise<unknown>) {
        const once = newOnce(undefined, app.session.nowMs()), bytes = sign(once)
        if (bytes === null) return 'This can\'t be written as a ledger transaction'
        const deal = Deal.decode(bytes), what: Signable = { deal, own: EMPTY_OWN }
        if (deal.signers.length !== 1) return 'This is to be paid by another key than the one in use here'
        // Beside a passkey this device has its own key, for what was laid aside for it. That needs no window
        const purse = payer(), own = equalBytes(deal.signers[0]!, principalId(identity.publicKey)), key = own ? identity.publicKey : purse
        if (purse === null || key === null || !equalBytes(deal.signers[0]!, principalId(key))) return 'This is to be paid by another key than the one in use here'
        const signs = passkey !== undefined && !own
        let signature: Uint8Array | null = null
        try {
          if (signs) {
            const { signature: signed } = await ask(TRANSACTION, await askingFor(ledger, (domain, rows) => app.show(domain, rows), what, principalId(purse), { names: await namesFor(app) })) as Approved
            if (!(signed instanceof Uint8Array && verifyMLDSA65Sync(purse, toSign(what), signed))) return 'What came back is no signature of your passkey for this. Nothing was sent'
            signature = signed
          }
        } catch (error) { return `It was not approved. ${error instanceof Error ? error.message : String(error)}` }
        const it: Sent = { once: deal.once.id, at: deal.once.at, name: idOf(what), factId: null, said: undefined, waits: null }
        const answer = new Promise<string | null>(resolve => { it.waits = resolve })
        sent.set(id, it)
        for (const old of [...sent.keys()].slice(0, -SENT)) sent.delete(old)
        try {
          it.factId = (await ledger.submit(await entered(ledger, what, [signature]), { commandId: id, keys: [key], approved: it.name })).factId
          if (it.said === undefined) await check(id, it)
        } catch (error) {
          sent.delete(id)
          it.waits = null
          throw error
        }
        return await answer
      },
      /** What became of it, in the ledger's log, also after the page was opened anew: it was written there under this `id`. */
      follow(id: string, _: unknown, tell: (is: Standing | null) => void): () => void {
        let last: Standing | null | undefined
        const say = (): void => { if (last !== undefined) tell(last && standing(last)) }
        const end = followEntry(app, ledger.domain, id, is => { last = is; say() })
        // A dispute can begin after an entry was final, and then nothing more is told of that
        const deaf = app.onChange(say)
        return () => { deaf(); end() }
      },
      close() {
        stop()
        for (const it of sent.values()) {
          it.waits?.('Closed before confirmation.')
          it.waits = null
        }
        sent.clear()
      },
    },
  }
}

/** `early`: the app can be seen before anybody has begun the ledger. Nobody has anything then, and no definition says yet how amounts are written. */
export interface Early { readonly early?: { readonly decimals: number } }
/** For an app over `Pay.rules`: `export default provedApp(released(…), ofLedger(…))` is a whole `worker-extensions.mjs`. `about`: null as long as there is no money here. */
const ofLedgerWith = (about: (app: LogApplicationSession) => Promise<About | null>, passkey?: Passkey, { early, shared }: Early & { readonly shared?: LedgerSession } = {}): MakeWorld<WorkerContext> => (context, later) => {
  const { app } = context
  const { ledger, payer, base, news, work } = ledgerTransport(context, later, passkey, async a => {
    const of = await about(a)
    return { ...named(of?.people, of?.accountProgram), ...of?.names, ...of && { [toHex(of.currency.asset)]: of.currency.name } }
  }, shared), decimals = decimalsIn(ledger)
  return {
    ...base,
    proofs: proofsOf(ledger, async () => { const of = await about(app); return of && { account: of.accountProgram } }),
    async known() {
      const begun = ledger.binding !== null, of = (begun ? await ledger.refusal() === null : early !== undefined) ? await about(app) : null, key = payer()
      if (!of || !key) return null
      const me = principalId(key)
      const { asset, name } = of.currency
      const others = of.people.filter(p => !equalBytes(p.key, me)), keys = [me, ...others.map(p => p.key)]
      // What each of them has lies in their account
      const asked = keys.map(key => ({ kind: 'balance' as const, owner: accountOf(of.accountProgram, key), resourceId: asset }))
      const has = begun ? await ledger.read(...asked) : asked.map(() => 0n), final = begun ? await ledger.readFinal(...asked) : null
      const person = (i: number, called: string) => ({ key: toHex(keys[i]!), id: toHex(keys[i]!), name: called, source: ['directory'] as const, has: nat(has[i]!), final: nat(final?.kind === 'final' ? final.answers[i]! : 0n) })
      // Who shares a name with somebody is told apart here. The promise lets nobody be paid whose name says less than who it is
      const calls = (p: { key: Uint8Array; name: string }) => (others.some(q => q !== p && q.name === p.name) ? `${p.name} (${toHex(p.key).slice(0, 8)})` : p.name)
      const state: PayState = {
        me: person(0, of.people.find(p => equalBytes(p.key, me))?.name ?? 'You'), others: others.map((p, i) => person(i + 1, calls(p))),
        currency: { name, logId: app.session.logId, domainId: ledger.domain, asset: toHex(asset), decimals: begun ? await decimals(of.currency) : early!.decimals },
        own: await ownAccount(ledger, work, of.accountProgram, me), ...await news(),
      }
      return { me: toHex(me), state }
    },
  }
}
export const ofLedger = (about: (app: LogApplicationSession) => Promise<About | null>, passkey?: Passkey, options: Early = {}): MakeWorld<WorkerContext> => ofLedgerWith(about, passkey, options)

/** The day until which something lasts, as the apps write it. */
const dayOf = (ms: bigint | null | undefined): string => {
  const day = ms === null || ms === undefined ? null : new Date(Number(ms))
  return day && !Number.isNaN(day.getTime()) ? day.toISOString().slice(0, 10) : 'you take it back'
}
/** The rights in an account that somebody gave from it themselves, by their ids. */
const rightsIn = (state: ReadonlyMap<string, Uint8Array>): { readonly id: string; readonly right: Right }[] => {
  const prefix = toHex(rightKey(new Uint8Array()))
  return [...state].flatMap(([key, value]) => {
    const right = key.startsWith(prefix) ? Right.decode(value) : null
    return right && right.from === null ? [{ id: key.slice(prefix.length), right }] : []
  })
}
/** For an app over `Account.rules`: the same, with what others may have of theirs that they can end whenever they like. */
export const ofAccount = (about: (app: LogApplicationSession) => Promise<AccountAbout | null>, passkey?: Passkey): MakeWorld<WorkerContext> => async (context, later) => {
  let of: AccountAbout | null = null
  const ledger = ledgerOf(context), work = workOf(ledger), decimals = decimalsIn(ledger), world = await ofLedgerWith(async app => (of = await about(app)), passkey, { shared: ledger })(context, later)
  return { ...world, proofs: proofsOf(ledger, async () => { const is = await about(context.app); return is && { account: is.accountProgram, terms: is.termsProgram } }), async known() {
    const is = await world.known(), { quoteCurrency: quote, currency, everyday, termsProgram } = of ?? {}
    if (!is || !quote || !currency || everyday === undefined || !termsProgram) return null
    const state = is.state as unknown as PayState
    const me = fromHex(is.me), mine = accountOf(of!.accountProgram, me)
    const nameOf = (account: Uint8Array) => {
      const name = state.others.find(p => equalBytes(accountOf(of!.accountProgram, fromHex(p.key)), account))?.name
      return name === undefined ? toHex(account).slice(0, 8) : `${name} (directory)`
    }
    const offers = (await ledger.lots(mine, termsProgram)).flatMap(({ aside: { at, terms: t }, has, untilMs }) => {
      // Only what is theirs, of this money, and theirs to have back whenever they like
      if (!equalBytes(t.owner, mine) || !equalBytes(t.of, currency.asset) || t.bound) return []
      // Something for a price that a taker of `per` or less gets all of is an offer for that price
      const offer = t.takers === null && t.price && (t.price.per === null || has <= t.price.per) && equalBytes(t.price.of, quote.asset) ? ['offer', nat(t.price.least)] as const : null
      return offer === null ? [] : [{ id: toHex(at), account: toHex(at), much: nat(has), use: offer, until_: dayOf(untilMs) }]
    })
    // What somebody may take: a right with an amount in all and no other condition but its end
    const allowances = rightsIn(await ledger.stateOf(mine)).flatMap(({ id, right: { terms: t, taken } }) => {
      if (!equalBytes(t.of, currency.asset) || t.holder === null || t.to !== null || t.mints || !t.buys || t.total === null || t.once !== null || t.period !== null || t.fromMs !== 0n || t.depth !== 0 || t.holds !== null) return []
      const left = t.total - taken.all
      return left > 0n ? [{ id, account: id, much: nat(left), use: ['allowance', nameOf(t.holder)] as const, until_: dayOf(t.untilMs) }] : []
    })
    const next: AccountState = { ...state, everyday: nat(everyday), quoteCurrency: { ...state.currency, name: quote.name, asset: toHex(quote.asset), decimals: await decimals(quote) }, asides: [...offers, ...allowances],
      termsProgram: toHex(of!.termsProgram), work: ledger.binding === null ? 0 : await work(of!.termsProgram), today: Math.floor(context.app.session.nowMs() / DAY_MS) }
    return { me: is.me, state: next }
  } }
}

/** For an app over `Pool.rules` (`formal/pay/Pool.lean` over `crates/contracts/market`): swaps and unconditional `leave`. */
export const ofPool = (about: (app: LogApplicationSession) => Promise<PoolAbout | null>, passkey?: Passkey): MakeWorld<WorkerContext> => (context, later) => {
  const { app } = context
  const { ledger, payer, base, news, work } = ledgerTransport(context, later, passkey, async a => {
    const of = await about(a)
    return {
      ...named(of?.people, of?.accountProgram),
      ...of && { [toHex(of.assetA.asset)]: of.assetA.name, [toHex(of.assetB.asset)]: of.assetB.name, [toHex(of.poolId)]: 'Pool' },
    }
  }), decimals = decimalsIn(ledger)
  return {
    ...base,
    proofs: proofsOf(ledger, async () => { const of = await about(app); return of && { account: of.accountProgram, pool: of.poolProgram } }),
    async known() {
      const of = await ledger.refusal() === null ? await about(app) : null, key = payer()
      if (!of || !key) return null
      const me = principalId(key)
      const [bookRaw] = await ledger.read({ kind: 'state', account: of.poolId, rowKey: BOOK_KEY })
      if (!bookRaw) return null
      const book = PoolBook.decode(bookRaw), { logId, domainId } = await ledger.terms(), account = accountOf(of.accountProgram, me)
      const asked = [
        { kind: 'balance' as const, owner: account, resourceId: of.assetA.asset },
        { kind: 'balance' as const, owner: account, resourceId: of.assetB.asset },
        { kind: 'balance' as const, owner: account, resourceId: book.share },
      ]
      const has = await ledger.read(...asked), final = await ledger.readFinal(...asked)
      const fin = (i: number) => nat(final.kind === 'final' ? final.answers[i]! : 0n)
      const meName = of.people.find(p => equalBytes(p.key, me))?.name ?? 'You'
      // What I have coming: whatever is through, or else what is through next
      const out = toHex(ticketKey(new Uint8Array())), today = BigInt(Math.floor(app.session.nowMs() / DAY_MS))
      const mine = book.limit ? [...await ledger.stateOf(of.poolId)].filter(([key]) => key.startsWith(out)).map(([key, row]) => ({ ticket: key.slice(out.length), waits: PoolTicket.decode(row) }))
        .filter(x => equalBytes(x.waits.payee, account)).map(x => ({ ...x, ready: isReady(book, x.waits, today) })).sort((a, b) => Number(b.ready) - Number(a.ready) || Number(a.waits.day - b.waits.day)) : []
      const first = mine[0]
      const state: PoolState = {
        logId: toHex(logId), domainId, meKey: toHex(me), meName,
        waitDays: book.limit && nat(BigInt(book.limit.limit.days)),
        waiting: first ? { ticket: first.ticket, getsA: nat(first.waits.gets[0]!), getsB: nat(first.waits.gets[1]!), by_: new Date(Number(first.waits.day) * 86_400_000).toISOString().slice(0, 10), ready: first.ready } : null,
        poolId: toHex(of.poolId), poolProgram: toHex(of.poolProgram), work: await work(of.poolProgram), own: await ownAccount(ledger, work, of.accountProgram, me),
        assetA: { name: of.assetA.name, asset: toHex(of.assetA.asset), decimals: await decimals(of.assetA), poolHas: nat(book.has[0]!), myHas: nat(has[0]!), myFinal: fin(0) },
        assetB: { name: of.assetB.name, asset: toHex(of.assetB.asset), decimals: await decimals(of.assetB), poolHas: nat(book.has[1]!), myHas: nat(has[1]!), myFinal: fin(1) },
        shareAsset: toHex(book.share), totalShares: nat(book.shares), myShares: nat(has[2]!), myFinalShares: fin(2),
        ...await news(),
      }
      return { me: toHex(me), state }
    },
  }
}

/** For an app over `AgentControl.rules`: what an agent has and may pay. Its owner sets the limits and can stop it at any time; everybody else can put money in. */
export const ofAgent = (about: (app: LogApplicationSession) => Promise<AgentAbout | null>, passkey?: Passkey): MakeWorld<WorkerContext> => (context, later) => {
  const { app } = context
  const { ledger, payer, base, news, work } = ledgerTransport(context, later, passkey, async a => {
    const of = await about(a)
    return { ...named(of?.people, of?.accountProgram), ...of && { ...of.names, [toHex(of.currency.asset)]: of.currency.name, [toHex(of.agentId)]: of.name } }
  }), decimals = decimalsIn(ledger)
  return {
    ...base,
    proofs: proofsOf(ledger, async () => { const of = await about(app); return of && { account: of.accountProgram, agent: of.agentProgram } }),
    async known() {
      const of = await ledger.refusal() === null ? await about(app) : null, key = payer()
      if (!of || !key) return null
      const me = principalId(key), [raw, rules] = await ledger.read({ kind: 'state', account: of.agentId, rowKey: AGENT_KEY }, { kind: 'state', account: of.agentId, rowKey: GOVERNANCE_KEY })
      if (!raw) return null
      // Whoever let an agent go (`graduateAgent`) can't stop it any more, nor limit it: the program refuses both
      const owns = rules === null || !GovernanceState.decode(rules).sovereign
      const is = AgentState.decode(raw), { asset } = of.currency, { logId, domainId } = await ledger.terms()
      if (!equalBytes(is.asset, asset)) throw new Error(`${of.name} has another asset than ${of.currency.name}`)
      const purse = { kind: 'balance' as const, owner: of.agentId, resourceId: asset }
      const [has, mine] = await ledger.read(purse, { kind: 'balance', owner: accountOf(of.accountProgram, me), resourceId: asset }), final = await ledger.readFinal(purse)
      // As the program counts: a period that the state doesn't know of yet begins with nothing spent
      const { constitution: { epochMs, maxPerTx, longestTaskMs, maxEpochDrawdown, minRunwayReserve, maxComputePerEpoch } } = is
      const now = epochMs === 0n ? 0n : BigInt(app.session.nowMs()) / epochMs
      const state: AgentControlState = {
        logId: toHex(logId), domainId, meKey: toHex(me), owner: owns && equalBytes(is.owner, me), agentName: of.name, account: toHex(of.agentId), program: toHex(of.agentProgram), work: await work(of.agentProgram),
        asset: toHex(asset), unitName: of.currency.name, decimals: await decimals(of.currency), frozen: is.frozen, has: nat(has!), final: nat(final.kind === 'final' ? final.answers[0]! : 0n),
        promised: nat(is.encumbered), spent: nat(now > is.epoch ? 0n : is.economicSpent),
        limits: { epochMs: nat(epochMs), maxPerTx: nat(maxPerTx), longestTaskMs: nat(longestTaskMs), maxEpochDrawdown: nat(maxEpochDrawdown), minRunwayReserve: nat(minRunwayReserve), maxComputePerEpoch: nat(maxComputePerEpoch) },
        myHas: nat(mine!), own: await ownAccount(ledger, work, of.accountProgram, me), ...await news(),
      }
      return { me: toHex(me), state }
    },
  }
}

/** So much of an asset to somebody, if a plan that waits in an account is that and nothing else, and gives the account's program no more fuel than the app would: whoever enters it uses that up. */
const paymentOf = (terms: LedgerTerms, at: Contract, work: number, resourceId: Uint8Array, { word, what: { deal, own }, untilMs }: OpenPlan): { readonly to: Uint8Array; readonly amount: bigint } | null => {
  try {
    const { input, fuel } = deal.asks[0]!
    if (input === null) return null
    const wish = AccountWish.decode(input)
    if (fuel > work + input.length || !equalBytes(Own.encode(own), EMPTY_OWN_BYTES)) return null
    const [give, ...rest] = wish.kind === 'act' ? wish.gives : []
    if (!give || rest.length || give.to.kind !== 'account') return null
    const { amount, to: { owner: to } } = { amount: give.amount, to: give.to }
    const same = openPlan(word, drawUp(terms, { ...pay({ from: acting(at, {}, { word }), to, resourceId, amount }), once: { id: deal.once.id } }, () => ({ fuel, uses: [], signers: [] })))
    return same.untilMs === untilMs && equalBytes(Deal.encode(same.what.deal), Deal.encode(deal)) ? { to, amount } : null
  } catch { return null }
}
/**
 * For an app over `Shared.rules`: what is in an account, and the payments out of it that wait for more of its members to agree. A plan that is anything but such
 * a payment isn't shown here: the app could not say what it is.
 */
export const ofShared = (about: (app: LogApplicationSession) => Promise<SharedAbout | null>, passkey?: Passkey): MakeWorld<WorkerContext> => (context, later) => {
  const { app } = context
  const { ledger, payer, base, news, work } = ledgerTransport(context, later, passkey, async a => {
    const of = await about(a)
    return { ...named(of?.people, of?.accountProgram), ...of && { ...of.names, [toHex(of.currency.asset)]: of.currency.name, [toHex(of.accountId)]: of.name } }
  }), decimals = decimalsIn(ledger)
  return {
    ...base,
    proofs: proofsOf(ledger, async () => { const of = await about(app); return of && { account: of.accountProgram } }),
    async known() {
      const of = await ledger.refusal() === null ? await about(app) : null, key = payer()
      if (!of || !key) return null
      const me = principalId(key), at = { at: of.accountId, program: of.accountProgram }, state = await ledger.stateOf(of.accountId), raw = state.get(toHex(RULES_KEY)), { asset } = of.currency
      if (!raw) return null
      const { own } = AccountRules.decode(raw), terms = await ledger.terms(), needed = await work(of.accountProgram), purse = { kind: 'balance' as const, owner: of.accountId, resourceId: asset }
      const [has, mine] = await ledger.read(purse, { kind: 'balance', owner: accountOf(of.accountProgram, me), resourceId: asset }), final = await ledger.readFinal(purse), now = BigInt(app.session.nowMs())
      const lacks = (said: readonly Uint8Array[]) => { const left = own.threshold - votesOf(own, said); return nat(left > 0n ? left : 0n) }
      const calls = (p: SharedAbout['people'][number]) => (of.people.some(q => q !== p && q.name === p.name) ? `${p.name} (${toHex(p.key).slice(0, 8)})` : p.name)
      const saidBy = (who: Uint8Array) => { const p = of.people.find(q => equalBytes(q.key, who)); return equalBytes(who, me) ? 'you' : p ? calls(p) : toHex(who).slice(0, 8) }
      const payments = openPlans(state).flatMap(open => { const is = paymentOf(terms, at, needed, asset, open); return is === null ? [] : [{ open, is }] })
      // The plan pays an account, and the app speaks of whose it is
      const whose = (account: Uint8Array) => of.people.find(p => equalBytes(accountOf(of.accountProgram, p.key), account))?.key ?? account
      const waiting = payments.map(({ open, is }) => (
        {
          id: toHex(open.word).slice(0, 16), word: toHex(open.word), once: toHex(open.what.deal.once.id), fuel: open.what.deal.asks[0]!.fuel, to: toHex(whose(is.to)), much: nat(is.amount), until_: new Date(Number(open.untilMs)).toISOString().slice(0, 10),
          said: open.said.map(saidBy).join(', '), mine: open.said.some(who => equalBytes(who, me)), lacks: lacks([...open.said, me]), over: open.untilMs <= now,
        }
      )).sort((a, b) => (a.until_ < b.until_ || a.until_ === b.until_ && a.id < b.id ? -1 : 1))
      const wire: SharedState = {
        logId: toHex(terms.logId), domainId: terms.domainId, meKey: toHex(me), accountName: of.name, account: toHex(of.accountId), program: toHex(of.accountProgram), work: needed, asset: toHex(asset), unitName: of.currency.name, decimals: await decimals(of.currency),
        has: nat(has!), final: nat(final.kind === 'final' ? final.answers[0]! : 0n), lacks: lacks([me]), waiting, myHas: nat(mine!), own: await ownAccount(ledger, work, of.accountProgram, me),
        people: of.people.map(p => ({ key: toHex(p.key), id: toHex(p.key), name: calls(p), source: ['directory'] as const })),
        // As the last of them would enter it, who is asked here
        ...await news(payments.map(({ open }) => goesIn(open, me))),
      }
      return { me: toHex(me), state: wire }
    },
  }
}

/** What the account's program says of a payment by a device's right, in the app's words. */
const RIGHT_WORDS: Readonly<Record<string, string>> = {
  'no:4': 'The time in which this device could pay without your passkey is over', 'no:5': 'That is more than this device can still pay without your passkey', 'no:6': 'This device can\'t pay without your passkey any more',
}

/**
 * For an app over `Pocket.rules`: somebody's passkey speaks for their account, and this device pays out of it by itself by a right that they gave it there, up to so
 * much a day. The app shows the rights of devices and no others: those with an amount a day and in all.
 */
export const ofPocket = (about: (app: LogApplicationSession) => Promise<About | null>, passkey?: Passkey, options: Early = {}): MakeWorld<WorkerContext> => async (context, later) => {
  const { app, identity } = context, device = principalId(identity.publicKey), ledger = ledgerOf(context)
  const say = (why: string | null) => (why === null ? null : Object.entries(RIGHT_WORDS).find(([code]) => why.endsWith(code))?.[1] ?? why)
  const world = await ofLedgerWith(async a => { const of = await about(a); return of && { ...of, names: { ...of.names, [toHex(device)]: 'The device you are at' } } }, passkey, { ...options, shared: ledger })(context, async (id, why) => { await later(id, say(why)) })
  return { ...world,
    async known() {
      const is = await world.known()
      if (!is) return null
      const pay = is.state as unknown as PayState, now = app.session.nowMs(), today = Math.floor(now / DAY_MS)
      const asset = fromHex(pay.currency.asset)
      const found = pay.own.begun ? rightsIn(await ledger.stateOf(accountOf(fromHex(pay.own.program), fromHex(is.me)))) : []
      const rights = found.flatMap(({ id, right: { terms: t, taken } }) => {
        // Of a right that the app can't show, all it says would be wrong
        if (!equalBytes(t.of, asset) || t.holder === null || t.to !== null || t.mints || t.buys || t.total === null || t.once !== null || t.period?.ms !== BigInt(DAY_MS) || t.fromMs !== 0n || t.untilMs === null || t.depth !== 0 || t.holds !== null) return []
        const rest = t.total - taken.all
        // As the program counts: what was taken in a later period than this device's clock says counts too
        const ofToday = taken.period >= BigInt(today) ? t.period.amount - taken.latest : t.period.amount
        return [{ id, key: id, each: nat(t.period.amount), left: nat(ofToday < rest ? ofToday : rest), rest: nat(rest), here: equalBytes(t.holder, device), live: BigInt(now) < t.untilMs, until_: dayOf(t.untilMs) }]
      })
      const pocketState: PocketState = { pay, device: toHex(device), today, rights }
      return { me: is.me, state: pocketState }
    },
    send: async (id, command, sign, ask) => say(await world.send(id, command, sign, ask)),
    follow: (id, command, tell) => world.follow!(id, command, is => tell(is?.is === 'refused' ? { ...is, why: say(is.why)! } : is)),
  }
}

/** Configuration for one leg of a coordinated two-ledger deal (`formal/pay/CrossLedger.lean`, Spec 19 §7 #1). */
export interface CrossLedgerSideAbout {
  readonly label: string
  readonly domain: string
  readonly accountProgram: Uint8Array
  readonly termsProgram: Uint8Array
  readonly currency: { readonly name: string; readonly asset: Uint8Array }
}
/** Configuration for `ofCrossLedger`: two ledgers on the same log coordinated as one proved UI act. */
export interface CrossLedgerAbout {
  readonly counterparty: { readonly key: Uint8Array; readonly name: string }
  readonly meName?: string
  readonly giveSide: CrossLedgerSideAbout
  readonly getSide: CrossLedgerSideAbout
}

/**
 * For an app over `CrossLedger.rules` (`formal/pay/CrossLedger.lean`, Spec 19 §7 #1): coordinates two ledgers
 * (`giveSide` and `getSide`) as one proved screen with timelocked `terms` escape hatches (`always_can_reclaim`).
 */
export const ofCrossLedger = (about: (app: LogApplicationSession) => Promise<CrossLedgerAbout | null>, passkey?: Passkey): MakeWorld<WorkerContext> => (context, later) => {
  const { app } = context
  const transports = new Map<string, ReturnType<typeof ledgerTransport> & { readonly decimals: ReturnType<typeof decimalsIn> }>()
  const forDomain = (domain: string) => {
    let t = transports.get(domain)
    if (!t) {
      const over = ledgerTransport({ ...context, domain }, later, passkey, async a => {
        const of = await about(a)
        if (!of) return {}
        const side = of.giveSide.domain === domain ? of.giveSide : of.getSide
        return {
          ...named([of.counterparty], side.accountProgram),
          [toHex(side.currency.asset)]: side.currency.name,
        }
      })
      t = { ...over, decimals: decimalsIn(over.ledger) }
      transports.set(domain, t)
    }
    return t
  }
  const readSide = async (side: CrossLedgerSideAbout, me: Uint8Array, counterparty: Uint8Array): Promise<{ readonly wire: CrossLedgerSide; readonly hold: CrossLedgerHold | null }> => {
    const { ledger, news, work, decimals } = forDomain(side.domain)
    const mine = accountOf(side.accountProgram, me), them = accountOf(side.accountProgram, counterparty)
    const q = { kind: 'balance' as const, owner: mine, resourceId: side.currency.asset }
    const [has] = await ledger.read(q), final = await ledger.readFinal(q), nowMs = BigInt(app.session.nowMs())
    const myLots = await ledger.lots(mine, side.termsProgram), theirLots = await ledger.lots(them, side.termsProgram)
    const pickHold = (lots: typeof myLots, isMine: boolean): CrossLedgerHold | null => {
      const targetOwner = isMine ? mine : them, targetTaker = isMine ? them : mine
      const found = lots.find(({ aside: { terms: t }, has: h }) =>
        h > 0n && t.bound && equalBytes(t.owner, targetOwner) && equalBytes(t.of, side.currency.asset)
        && t.takers !== null && t.takers.length === 1 && equalBytes(t.takers[0]!, targetTaker)
        && t.to !== null && equalBytes(t.to, targetTaker) && t.price === null && t.period === null)
      if (!found) return null
      return {
        id: toHex(found.aside.at).slice(0, 16), account: toHex(found.aside.at), much: nat(found.has),
        counterparty: toHex(counterparty), until_: dayOf(found.untilMs),
        expired: found.untilMs !== null && found.untilMs <= nowMs, mine: isMine,
      }
    }
    const hold = pickHold(myLots, true) ?? pickHold(theirLots, false)
    const wire: CrossLedgerSide = {
      label: side.label,
      currency: { name: side.currency.name, logId: app.session.logId, domainId: side.domain, asset: toHex(side.currency.asset), decimals: await decimals(side.currency) },
      own: await ownAccount(ledger, work, side.accountProgram, me),
      termsProgram: toHex(side.termsProgram),
      termsWork: ledger.binding === null ? 0 : await work(side.termsProgram),
      has: nat(has!),
      final: nat(final.kind === 'final' ? final.answers[0]! : 0n),
      ...await news(),
    }
    return { wire, hold }
  }
  return {
    concerns: () => true,
    async proofs() {
      const of = await about(app), sides = of === null ? [] : [of.giveSide, of.getSide]
      return (await Promise.all(sides.map(side => proofsOf(forDomain(side.domain).ledger, async () => ({ account: side.accountProgram, terms: side.termsProgram }))()))).flat()
    },
    async known() {
      const of = await about(app)
      if (!of) return null
      const tGive = forDomain(of.giveSide.domain), tGet = forDomain(of.getSide.domain), key = tGive.payer()
      if (!key || await tGive.ledger.refusal() !== null || await tGet.ledger.refusal() !== null) return null
      const me = principalId(key)
      const [give, get] = await Promise.all([readSide(of.giveSide, me, of.counterparty.key), readSide(of.getSide, me, of.counterparty.key)])
      const state: CrossLedgerState = {
        meKey: toHex(me), meName: of.meName ?? 'You',
        counterpartyKey: toHex(of.counterparty.key), counterpartyName: of.counterparty.name, counterpartySource: ['directory'],
        giveSide: give.wire, getSide: get.wire,
        giveHold: give.hold, getHold: get.hold,
        today: Math.floor(app.session.nowMs() / DAY_MS),
      }
      return { me: toHex(me), state }
    },
    async send(id, command, sign, ask) {
      const of = await about(app)
      if (!of) return 'Cross-ledger deal is not configured'
      // Route each command to the exact ledger its signed Deal names (`targets_correct_ledger`)
      const probe = sign(newOnce(undefined, app.session.nowMs()))
      if (probe === null) return 'This can\'t be written as a ledger transaction'
      const domain = Deal.decode(probe).domainId
      if (domain !== of.giveSide.domain && domain !== of.getSide.domain) return 'Unknown target ledger'
      return await forDomain(domain).base.send(id, command, sign, ask)
    },
    follow(id, command, tell) {
      const [kind] = command as CrossLedgerCommand
      let end: (() => void) | null = null, over = false
      about(app).then(of => {
        if (of && !over) end = forDomain((kind === 'lock' || kind === 'reclaim' ? of.giveSide : of.getSide).domain).base.follow(id, command, tell)
      }).catch(() => {})
      return () => { over = true; end?.() }
    },
    close() {
      for (const t of transports.values()) t.base.close()
      transports.clear()
    },
  }
}
