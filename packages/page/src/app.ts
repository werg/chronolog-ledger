/**
 * A ledger for an app that is proved in Lean (`formal/pay`, `@chronolog/ui`): what the app is told of somebody's money, and how a payment that it sends gets there. The bytes of a
 * payment are Lean's (`Pay.rules`). The key signs just these, which `ledger.submit` holds to the name of what is in the entry, and nothing else (`OnLedger.OnlyMade`).
 */
import type { LogApplicationSession } from '@chronolog/peer-session/log-service'
import { assetId, Deal, EMPTY_OWN, EMPTY_OWN_BYTES, equalBytes, concatBytes, fromHex, Own, principalId, sha256, toHex, topic, verifyMLDSA65Sync, utf8 } from '@chronolog-ledger/core'
import { AccountRules, AccountWish, acting, AGENT_KEY, AgentState, BOOK_KEY, drawnFrom, drawUp, formatAmount, goesIn, group, idOf, isReady, newAccount, newOnce, openPlan, openPlans, pay, PoolBook, PoolTicket, Right, rightKey, rules as accountRules, RULES_KEY, toSign, votesOf, type LedgerTerms, type OpenPlan, type Signable, type SignedEntry, type Contract } from '@chronolog-ledger/kit'
import { LEDGER_DOMAIN, LedgerSession, NoticeWatch, type Foretold, type RulesStand, type ShortNotice } from '@chronolog-ledger/runtime/page'
import type { MakeWorld } from '@chronolog/ui/device'
import { TRANSACTION } from './asked.js'
import { askingFor } from './asking.js'
import type { Approved, WorkerContext } from './worker.js'

/** What the ledger doesn't know: which asset the app is about, and what it calls people, by their principals. */
export interface About {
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
  readonly poolId: Uint8Array
  readonly poolProgram: Uint8Array
  readonly assetA: { readonly name: string; readonly asset: Uint8Array }
  readonly assetB: { readonly name: string; readonly asset: Uint8Array }
  readonly people: readonly { readonly key: Uint8Array; readonly name: string }[]
}
/** For the app of an account that several decide about (`formal/pay/Shared.lean` over `crates/contracts/account`). `people`: whom it can pay, and what its members are called. */
export interface SharedAbout extends About {
  readonly accountId: Uint8Array
  readonly accountProgram: Uint8Array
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

/** The apps write every amount with two decimals (`Pay.amount`). Of an asset with others they would say a hundredth of what goes out, or a hundredfold. */
const DECIMALS = 2
const hasOurDecimals = async (ledger: LedgerSession, { name, asset }: About['currency']): Promise<void> => {
  const is = (await ledger.assets()).find(a => equalBytes(assetId(a.definition), asset))
  if (is?.definition.displayDecimals !== DECIMALS) throw Object.assign(new Error(is ? `This app writes amounts with ${DECIMALS} decimals, but ${name} has ${is.definition.displayDecimals}` : `This ledger does not know ${name}`), { code: 'APP_CURRENCY_REFUSED' })
}

const SENT = 64
const WORDS: Readonly<Record<string, string>> = {
  'deal:too_little': 'The account does not hold that much',
}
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

/** The ledger that a world is about. A log can have several, and `several` one app over all of them. */
const ledgerOf = ({ app, domain = LEDGER_DOMAIN }: WorkerContext): LedgerSession => LedgerSession.on(app, { domain })

/** Shared Guard-backed ledger transport for `ofLedger`, `ofAccount`, `ofPool`, `ofAgent`, and `ofShared`. */
const ledgerTransport = (
  context: WorkerContext,
  later: (id: string, why: string | null) => Promise<void>,
  passkey: Passkey | undefined,
  namesFor: (app: LogApplicationSession) => Promise<Readonly<Record<string, string>>>,
) => {
  const { app, identity } = context, ledger = ledgerOf(context), payer = () => (passkey ? passkey.key : identity.publicKey), sent = new Map<string, Sent>()
  const became = async ({ once, at, name, factId }: Sent): Promise<string | null | undefined> => {
    if (factId === null) {
      const [{ mark }] = await ledger.read({ kind: 'mark', mark: { kind: 'once', onceId: once }, topic: topic('account', at) })
      return mark && equalBytes(mark.txId, name) ? null : undefined
    }
    const code = ledger.outcome(factId)
    return code === undefined || code === 'pending' ? undefined : code === 'accepted' ? null : WORDS[code] ?? `The ledger says ${code}`
  }
  const check = async (id: string, it: Sent): Promise<void> => {
    const why = await became(it)
    if (why !== undefined && why !== it.said) {
      it.said = why
      if (it.waits) { it.waits(why); it.waits = null } else await later(id, why)
    }
    if (it.factId !== null && ledger.status(it.factId) === 'final') sent.delete(id)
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
        const once = newOnce(), bytes = sign(once)
        if (bytes === null) return 'This can\'t be written as a ledger transaction'
        const deal = Deal.decode(bytes), what: Signable = { deal, own: EMPTY_OWN }
        // Beside a passkey this device has its own key, for what was laid aside for it. That needs no window
        const purse = payer(), own = deal.signers.every(s => equalBytes(s, principalId(identity.publicKey))), key = own ? identity.publicKey : purse
        if (purse === null || key === null || !deal.signers.every(s => equalBytes(s, principalId(key)))) return 'This is to be paid by another key than the one in use here'
        const signs = passkey !== undefined && !own
        let signature: Uint8Array | null = null
        try {
          if (signs) {
            const { signature: signed } = await ask(TRANSACTION, await askingFor(ledger, what, principalId(purse), { names: await namesFor(app) })) as Approved
            if (!(signed instanceof Uint8Array && verifyMLDSA65Sync(purse, toSign(what), signed))) return 'What came back is no signature of your passkey for this. Nothing was sent'
            signature = signed
          }
        } catch (error) { return `It was not approved. ${error instanceof Error ? error.message : String(error)}` }
        const it: Sent = { once: deal.once.id, at: deal.once.at, name: idOf(what), factId: null, said: undefined, waits: null }
        const answer = new Promise<string | null>(resolve => { it.waits = resolve })
        sent.set(id, it)
        for (const old of [...sent.keys()].slice(0, -SENT)) sent.delete(old)
        try {
          it.factId = (await ledger.submit(await entered(ledger, what, [signature]), { commandId: toHex(it.once), keys: [key], approved: it.name })).factId
          if (it.said === undefined) await check(id, it)
        } catch (error) {
          sent.delete(id)
          it.waits = null
          throw error
        }
        return await answer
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

/** For an app over `Pay.rules`: `export default provedApp(released(…), ofLedger(…))` is a whole `worker-extensions.mjs`. `about`: null as long as there is no money here. */
export const ofLedger = (about: (app: LogApplicationSession) => Promise<About | null>, passkey?: Passkey, { early = false }: { /** The app can be seen before anybody has begun the ledger. Nobody has anything then. */ readonly early?: boolean } = {}): MakeWorld<WorkerContext> => (context, later) => {
  let checked: string | null = null
  const { app } = context
  const { ledger, payer, base, news } = ledgerTransport(context, later, passkey, async a => {
    const of = await about(a)
    return { ...Object.fromEntries([...of?.people ?? []].map(p => [toHex(p.key), p.name])), ...of?.names, ...of && { [toHex(of.currency.asset)]: of.currency.name } }
  })
  return {
    ...base,
    async known() {
      const begun = ledger.binding !== null, of = (begun ? await ledger.refusal() === null : early) ? await about(app) : null, key = payer()
      if (!of || !key) return null
      const me = principalId(key)
      // A definition is what its id is the hash of, so once is enough
      if (begun && checked !== toHex(of.currency.asset)) { await hasOurDecimals(ledger, of.currency); checked = toHex(of.currency.asset) }
      const { asset, name } = of.currency
      const others = of.people.filter(p => !equalBytes(p.key, me)), keys = [me, ...others.map(p => p.key)], asked = keys.map(owner => ({ kind: 'balance' as const, owner, resourceId: asset }))
      const has = begun ? await ledger.read(...asked) : asked.map(() => 0n), final = begun ? await ledger.readFinal(...asked) : null
      const person = (i: number, called: string) => ({ key: toHex(keys[i]!), id: toHex(keys[i]!), name: called, source: ['directory'] as const, has: nat(has[i]!), final: nat(final?.kind === 'final' ? final.answers[i]! : 0n) })
      // Who shares a name with somebody is told apart here. The promise lets nobody be paid whose name says less than who it is
      const calls = (p: { key: Uint8Array; name: string }) => (others.some(q => q !== p && q.name === p.name) ? `${p.name} (${toHex(p.key).slice(0, 8)})` : p.name)
      return { me: toHex(me), state: {
        me: person(0, of.people.find(p => equalBytes(p.key, me))?.name ?? 'You'), others: others.map((p, i) => person(i + 1, calls(p))),
        currency: { name, logId: app.session.logId, domainId: ledger.domain, asset: toHex(asset) },
        ...await news(),
      } }
    },
  }
}

/** For an app over `Account.rules`: the same, with what somebody set aside that they can have back whenever they like. */
export const ofAccount = (about: (app: LogApplicationSession) => Promise<AccountAbout | null>, passkey?: Passkey): MakeWorld<WorkerContext> => async (context, later) => {
  let of: AccountAbout | null = null, checked: string | null = null, set: LedgerSession | null = null
  const ledger = ledgerOf(context), work = workOf(ledger), world = await ofLedger(async app => (of = await about(app)), passkey)(context, later)
  return { ...world, async known() {
    const is = await world.known(), { quoteCurrency: quote, currency, everyday, termsProgram } = of ?? {}
    if (!is || !quote || !currency || everyday === undefined || !termsProgram) return null
    set ??= LedgerSession.on(context.app, { domain: context.domain ?? LEDGER_DOMAIN, termsProgram })
    if (checked !== toHex(quote.asset)) { await hasOurDecimals(ledger, quote); checked = toHex(quote.asset) }
    const state = is.state as { readonly currency: Readonly<Record<string, string>>; readonly others: readonly { readonly key: string; readonly name: string }[] }
    const me = fromHex(is.me)
    const asides = (await set.lots(me)).flatMap(({ aside: { at, terms: t }, has, untilMs }) => {
      // Only what is theirs, of this money, and theirs to have back whenever they like
      if (!equalBytes(t.owner, me) || !equalBytes(t.of, currency.asset) || t.bound) return []
      const [taker, ...more] = t.takers ?? [], who = taker && !more.length ? toHex(taker) : null, name = state.others.find(p => p.key === who)?.name
      // Something for a price that a taker of `per` or less gets all of is an offer for that price
      const use = t.takers === null && t.price && (t.price.per === null || has <= t.price.per) && equalBytes(t.price.of, quote.asset) ? ['offer', nat(t.price.least)] as const
        : who !== null && t.price === null ? ['allowance', name === undefined ? who.slice(0, 8) : `${name} (directory)`] as const : null
      const day = untilMs === null ? null : new Date(Number(untilMs))
      return use === null ? [] : [{ id: toHex(at), account: toHex(at), much: nat(has), use, until_: day && !Number.isNaN(day.getTime()) ? day.toISOString().slice(0, 10) : 'you take it back' }]
    })
    return { me: is.me, state: { ...state, everyday: nat(everyday), quoteCurrency: { ...state.currency, name: quote.name, asset: toHex(quote.asset) }, asides,
      termsProgram: toHex(of!.termsProgram), work: ledger.binding === null ? 0 : await work(of!.termsProgram) } }
  } }
}

/** For an app over `Pool.rules` (`formal/pay/Pool.lean` over `crates/contracts/market`): swaps and unconditional `leave`. */
export const ofPool = (about: (app: LogApplicationSession) => Promise<PoolAbout | null>, passkey?: Passkey): MakeWorld<WorkerContext> => (context, later) => {
  const checked = new Set<string>(), { app } = context
  const { ledger, payer, base, news, work } = ledgerTransport(context, later, passkey, async a => {
    const of = await about(a)
    return {
      ...Object.fromEntries([...of?.people ?? []].map(p => [toHex(p.key), p.name])),
      ...of && { [toHex(of.assetA.asset)]: of.assetA.name, [toHex(of.assetB.asset)]: of.assetB.name, [toHex(of.poolId)]: 'Pool' },
    }
  })
  return {
    ...base,
    async known() {
      const of = await ledger.refusal() === null ? await about(app) : null, key = payer()
      if (!of || !key) return null
      const me = principalId(key)
      for (const cur of [of.assetA, of.assetB]) {
        const hex = toHex(cur.asset)
        if (!checked.has(hex)) { await hasOurDecimals(ledger, cur); checked.add(hex) }
      }
      const [bookRaw] = await ledger.read({ kind: 'state', account: of.poolId, rowKey: BOOK_KEY })
      if (!bookRaw) return null
      const book = PoolBook.decode(bookRaw), { logId, domainId } = await ledger.terms()
      const asked = [
        { kind: 'balance' as const, owner: me, resourceId: of.assetA.asset },
        { kind: 'balance' as const, owner: me, resourceId: of.assetB.asset },
        { kind: 'balance' as const, owner: me, resourceId: book.share },
      ]
      const has = await ledger.read(...asked), final = await ledger.readFinal(...asked)
      const fin = (i: number) => nat(final.kind === 'final' ? final.answers[i]! : 0n)
      const meName = of.people.find(p => equalBytes(p.key, me))?.name ?? 'You'
      // What I have coming: whatever is through, or else what is through next
      const out = toHex(utf8('out')), today = BigInt(Math.floor(Date.now() / 86_400_000))
      const mine = book.limit ? [...await ledger.stateOf(of.poolId)].filter(([key]) => key.startsWith(out)).map(([key, row]) => ({ ticket: key.slice(out.length), waits: PoolTicket.decode(row) }))
        .filter(x => equalBytes(x.waits.payee, me)).map(x => ({ ...x, ready: isReady(book, x.waits, today) })).sort((a, b) => Number(b.ready) - Number(a.ready) || Number(a.waits.day - b.waits.day)) : []
      const first = mine[0]
      return { me: toHex(me), state: {
        logId: toHex(logId), domainId, meKey: toHex(me), meName,
        waitDays: book.limit && nat(BigInt(book.limit.limit.days)),
        waiting: first ? { ticket: first.ticket, getsA: nat(first.waits.gets[0]!), getsB: nat(first.waits.gets[1]!), by_: new Date(Number(first.waits.day) * 86_400_000).toISOString().slice(0, 10), ready: first.ready } : null,
        poolId: toHex(of.poolId), poolProgram: toHex(of.poolProgram), work: await work(of.poolProgram),
        assetA: { name: of.assetA.name, asset: toHex(of.assetA.asset), poolHas: nat(book.has[0]!), myHas: nat(has[0]!), myFinal: fin(0) },
        assetB: { name: of.assetB.name, asset: toHex(of.assetB.asset), poolHas: nat(book.has[1]!), myHas: nat(has[1]!), myFinal: fin(1) },
        shareAsset: toHex(book.share), totalShares: nat(book.shares), myShares: nat(has[2]!), myFinalShares: fin(2),
        ...await news(),
      } }
    },
  }
}

/** For an app over `AgentControl.rules`: what an agent has and may pay. Its owner sets the limits and can stop it at any time; everybody else can put money in. */
export const ofAgent = (about: (app: LogApplicationSession) => Promise<AgentAbout | null>, passkey?: Passkey): MakeWorld<WorkerContext> => (context, later) => {
  const { app } = context
  const { ledger, payer, base, news, work } = ledgerTransport(context, later, passkey, async a => {
    const of = await about(a)
    return { ...Object.fromEntries([...of?.people ?? []].map(p => [toHex(p.key), p.name])), ...of && { ...of.names, [toHex(of.currency.asset)]: of.currency.name, [toHex(of.agentId)]: of.name } }
  })
  let checked = false
  return {
    ...base,
    async known() {
      const of = await ledger.refusal() === null ? await about(app) : null, key = payer()
      if (!of || !key) return null
      const me = principalId(key), [raw] = await ledger.read({ kind: 'state', account: of.agentId, rowKey: AGENT_KEY })
      if (!raw) return null
      const is = AgentState.decode(raw), { asset } = of.currency, { logId, domainId } = await ledger.terms()
      if (!equalBytes(is.asset, asset)) throw new Error(`${of.name} has another asset than ${of.currency.name}`)
      if (!checked) { await hasOurDecimals(ledger, of.currency); checked = true }
      const purse = { kind: 'balance' as const, owner: of.agentId, resourceId: asset }
      const [has, mine] = await ledger.read(purse, { kind: 'balance', owner: me, resourceId: asset }), final = await ledger.readFinal(purse)
      // As the program counts: a period that the state doesn't know of yet begins with nothing spent
      const { constitution: { epochMs, maxPerTx, longestTaskMs, maxEpochDrawdown, minRunwayReserve, maxComputePerEpoch } } = is
      const now = epochMs === 0n ? 0n : BigInt(app.session.nowMs()) / epochMs
      return { me: toHex(me), state: {
        logId: toHex(logId), domainId, meKey: toHex(me), owner: equalBytes(is.owner, me), agentName: of.name, account: toHex(of.agentId), program: toHex(of.agentProgram), work: await work(of.agentProgram),
        asset: toHex(asset), unitName: of.currency.name, frozen: is.frozen, has: nat(has!), final: nat(final.kind === 'final' ? final.answers[0]! : 0n),
        promised: nat(is.encumbered), spent: nat(now > is.epoch ? 0n : is.economicSpent),
        limits: { epochMs: nat(epochMs), maxPerTx: nat(maxPerTx), longestTaskMs: nat(longestTaskMs), maxEpochDrawdown: nat(maxEpochDrawdown), minRunwayReserve: nat(minRunwayReserve), maxComputePerEpoch: nat(maxComputePerEpoch) },
        myHas: nat(mine!), ...await news(),
      } }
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
    return { ...Object.fromEntries([...of?.people ?? []].map(p => [toHex(p.key), p.name])), ...of && { ...of.names, [toHex(of.currency.asset)]: of.currency.name, [toHex(of.accountId)]: of.name } }
  })
  let checked = false
  return {
    ...base,
    async known() {
      const of = await ledger.refusal() === null ? await about(app) : null, key = payer()
      if (!of || !key) return null
      const me = principalId(key), at = { at: of.accountId, program: of.accountProgram }, state = await ledger.stateOf(of.accountId), raw = state.get(toHex(RULES_KEY)), { asset } = of.currency
      if (!raw) return null
      if (!checked) { await hasOurDecimals(ledger, of.currency); checked = true }
      const { own } = AccountRules.decode(raw), terms = await ledger.terms(), needed = await work(of.accountProgram), purse = { kind: 'balance' as const, owner: of.accountId, resourceId: asset }
      const [has, mine] = await ledger.read(purse, { kind: 'balance', owner: me, resourceId: asset }), final = await ledger.readFinal(purse), now = BigInt(app.session.nowMs())
      const lacks = (said: readonly Uint8Array[]) => { const left = own.threshold - votesOf(own, said); return nat(left > 0n ? left : 0n) }
      const calls = (p: SharedAbout['people'][number]) => (of.people.some(q => q !== p && q.name === p.name) ? `${p.name} (${toHex(p.key).slice(0, 8)})` : p.name)
      const named = (who: Uint8Array) => { const p = of.people.find(q => equalBytes(q.key, who)); return equalBytes(who, me) ? 'you' : p ? calls(p) : toHex(who).slice(0, 8) }
      const payments = openPlans(state).flatMap(open => { const is = paymentOf(terms, at, needed, asset, open); return is === null ? [] : [{ open, is }] })
      const waiting = payments.map(({ open, is }) => (
        {
          id: toHex(open.word).slice(0, 16), word: toHex(open.word), once: toHex(open.what.deal.once.id), fuel: open.what.deal.asks[0]!.fuel, to: toHex(is.to), much: nat(is.amount), until_: new Date(Number(open.untilMs)).toISOString().slice(0, 10),
          said: open.said.map(named).join(', '), mine: open.said.some(who => equalBytes(who, me)), lacks: lacks([...open.said, me]), over: open.untilMs <= now,
        }
      )).sort((a, b) => (a.until_ < b.until_ || a.until_ === b.until_ && a.id < b.id ? -1 : 1))
      return { me: toHex(me), state: {
        logId: toHex(terms.logId), domainId: terms.domainId, meKey: toHex(me), accountName: of.name, account: toHex(of.accountId), program: toHex(of.accountProgram), work: needed, asset: toHex(asset), unitName: of.currency.name,
        has: nat(has!), final: nat(final.kind === 'final' ? final.answers[0]! : 0n), lacks: lacks([me]), waiting, myHas: nat(mine!),
        people: of.people.map(p => ({ key: toHex(p.key), id: toHex(p.key), name: calls(p), source: ['directory'] })),
        // As the last of them would enter it, who is asked here
        ...await news(payments.map(({ open }) => goesIn(open, me))),
      } }
    },
  }
}

/**
 * The account that somebody's device pays small amounts from (`Pocket.purse`): their passkey is its only member and it begins with nothing else, so its id follows from the
 * passkey and the log. Nobody has to look for it, and nobody else can have written anything into it.
 */
export const purseOf = (logId: Uint8Array, program: Uint8Array, me: Uint8Array) =>
  newAccount(program, accountRules(group(1, me)), { salt: sha256(concatBytes(utf8('chronolog-ledger/purse'), logId, me)) })
/** An account that is `me`'s alone, with what it lets others pay (`Pocket.Purse`), or null if this is anything else. */
const purseFrom = (state: ReadonlyMap<string, Uint8Array>, me: Uint8Array, asset: Uint8Array) => {
  const rules = state.get(toHex(RULES_KEY)), prefix = toHex(rightKey(new Uint8Array()))
  // Of nobody else, with no wait and no helpers
  if (!rules || !equalBytes(rules, AccountRules.encode(accountRules(group(1, me))))) return null
  const rights: { readonly id: Uint8Array; readonly right: Right }[] = []
  for (const [key, value] of state) {
    if (!key.startsWith(prefix)) continue
    const right = Right.decode(value), { of, holder, to, mints, total, once, period, fromMs, untilMs, depth } = right.terms
    // Of a right that the app can't show, all it says would be wrong
    if (right.from !== null || !equalBytes(of, asset) || holder === null || to !== null || mints || total !== null || once !== null || period?.ms !== BigInt(DAY_MS) || fromMs !== 0n || untilMs === null || depth !== 0) return null
    rights.push({ id: fromHex(key.slice(prefix.length)), right })
  }
  return rights
}
/** What the account's program says, in the app's words. */
const PURSE_WORDS: Readonly<Record<string, string>> = {
  'no:4': 'The time in which this device could pay without your passkey is over', 'no:5': 'That is more than this device can still pay today without your passkey', 'no:6': 'This device can\'t pay without your passkey any more',
}

/**
 * For an app over `Pocket.rules`: somebody's passkey has the money, and out of an account of theirs this device pays by itself, up to so much a day. `accounts`: the id of the program
 * of such accounts (`account.wasm`), which the ledger has to have.
 */
export const ofPocket = (about: (app: LogApplicationSession) => Promise<About | null>, accounts: Uint8Array, passkey?: Passkey, options: { readonly early?: boolean } = {}): MakeWorld<WorkerContext> => async (context, later) => {
  const { app, identity } = context, device = principalId(identity.publicKey), ledger = ledgerOf(context), work = workOf(ledger)
  let purse: Uint8Array | null = null
  const say = (why: string | null) => (why === null ? null : Object.entries(PURSE_WORDS).find(([code]) => why.endsWith(code))?.[1] ?? why)
  const names = () => ({ [toHex(device)]: 'The device you are at', ...purse && { [toHex(purse)]: 'Your money for paying without your passkey' } })
  const world = await ofLedger(async app => { const of = await about(app); return of && { ...of, names: { ...of.names, ...names() } } }, passkey, options)(context, async (id, why) => { await later(id, say(why)) })
  /** What there is in it: nothing yet, money that waits for it to begin, or what it lets devices pay. Null also where it is no purse any more. */
  const find = async (me: Uint8Array, asset: Uint8Array) => {
    const { at } = purseOf(fromHex(app.session.logId), accounts, me)
    purse = at
    const state = await ledger.stateOf(at), [has] = await ledger.read({ kind: 'balance', owner: at, resourceId: asset })
    if (state.size === 0) return has! > 0n ? { at, begun: false, has: has!, rights: [] } : null
    const rights = purseFrom(state, me, asset)
    return rights && { at, begun: true, has: has!, rights }
  }
  return { ...world,
    async known() {
      const is = await world.known()
      if (!is) return null
      const pay = is.state as { readonly currency: { readonly asset: string } }, now = Date.now(), today = Math.floor(now / DAY_MS)
      const at = ledger.binding === null ? null : await find(fromHex(is.me), fromHex(pay.currency.asset))
      const rights = at?.rights.map(({ id, right: { terms, taken } }) => {
        const each = terms.period!.amount, ends = Number(terms.untilMs!), day = new Date(ends)
        // As the program counts: what was taken in a later period than this device's clock says counts too
        const left = taken.period >= BigInt(today) ? each - taken.latest : each
        return { id: toHex(id), key: toHex(id), each: nat(each), left: nat(left), here: equalBytes(terms.holder!, device), live: now < ends, until_: Number.isNaN(day.getTime()) ? 'you end it' : day.toISOString().slice(0, 10) }
      })
      return { me: is.me, state: { pay: is.state, device: toHex(device), program: toHex(accounts), work: ledger.binding === null ? 0 : await work(accounts), today, purse: at && { begun: at.begun, has: nat(at.has), rights: rights! } } }
    },
    send: async (id, command, sign, ask) => say(await world.send(id, command, sign, ask)),
  }
}
