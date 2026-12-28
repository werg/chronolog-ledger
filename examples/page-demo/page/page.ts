import { openBrowserOwner, type BrowserPageSession } from '@tendriller/core/browser-owner'
import { loadPublicConfiguration, type PublicConfiguration } from '@tendriller/kit/helpers/boot-fetch'
import { browserProfileId } from '@tendriller/kit/helpers/browser-profile'
import { openPageStorage } from '@tendriller/kit/helpers/page-storage'
import { mountDevices, type DevicesViewHandle } from '@tendriller/kit/helpers/devices-view'
import { adoptDesign, badge, el, emptyState, mountAppShell, mountFieldEditor, mountSheet, shortHash, toast } from '@tendriller/kit/ui/design'
import {
  asset, assetOf, defineAsset, formatAmount, fromHex, ledgerClient, parseAmount, pay, principalId, terms, toHex,
  type IntentPlan, type IntentReview, type LedgerClient, type LedgerStatus,
} from './ledger.mjs'

interface MoneyConfig {
  readonly resourceId: string
  readonly name: string
}

interface NamesState {
  readonly people: Readonly<Record<string, string>>
  readonly money: MoneyConfig | null
}

interface HoldEntry {
  readonly lot: terms.Lot
  readonly payer: string
  readonly payee: string
  readonly endsMs: number
}

interface BaseViewState {
  readonly status: LedgerStatus
  readonly me: string
  readonly people: Map<string, string>
  readonly admin: boolean
}

interface ViewWithoutMoney extends BaseViewState {
  readonly money: null
}

interface ViewWithMoney extends BaseViewState {
  readonly money: MoneyConfig
  readonly holds: readonly HoldEntry[]
  readonly balances: Map<string, bigint>
}

type ViewState = ViewWithoutMoney | ViewWithMoney

interface PayFormValues extends Record<string, unknown> {
  readonly to: string
  readonly amount: string
  readonly until: string
}

interface NameFormValues extends Record<string, unknown> {
  readonly name: string
}

interface SetUpFormValues extends Record<string, unknown> {
  readonly name: string
  readonly amount: string
  readonly more: boolean
}

const DECIMALS = 2
adoptDesign(document)
document.getElementById('boot')?.remove()

let session: BrowserPageSession | null = null
let configuration: PublicConfiguration | null = null
let ledger: LedgerClient | null = null
let view: ViewState | null = null

const shell = mountAppShell(document.body, {
  icon: '🪙', title: document.title, subtitle: 'Connecting…',
  menu: [{ section: 'This page' }, { label: 'Devices & access', hint: 'Invite people, add your phone', icon: 'devices', run: () => devicesSheet.open('devices') }],
})
const main = el('div.money')
shell.main.append(main)

// ── what this device knows
async function load(): Promise<ViewState> {
  if (!ledger || !session) throw new Error('Session not ready')
  const activeLedger = ledger
  const [status, { value: names }] = await Promise.all([activeLedger.status(), session.query<NamesState>('names', {})])
  const me = toHex(status.me.principalId)
  const people = new Map(Object.entries(names.people).map(([key, name]): [string, string] => [toHex(principalId(fromHex(key))), name]))
  const money = status.ref ? names.money : null
  const admin = session.can?.('admin') ?? false
  if (!money) return { status, me, people, admin, money: null }
  const everyone = [...new Set([me, ...people.keys()])]
  const moneyAsset = fromHex(money.resourceId)
  const [balances, lots] = await Promise.all([
    Promise.all(everyone.map(who => activeLedger.balances(fromHex(who)))),
    activeLedger.lots(fromHex(me)),
  ])
  const holds: HoldEntry[] = lots.flatMap(lot => {
    const t = lot.aside.terms, payee = payeeOf(t)
    return payee && lot.untilMs !== null && toHex(t.of) === money.resourceId ? [{ lot, payer: toHex(t.owner), payee, endsMs: Number(lot.untilMs) }] : []
  })
  return {
    status, me, people, admin, money, holds,
    balances: new Map(everyone.map((who, i): [string, bigint] => [who, balances[i]?.get(money.resourceId) ?? 0n])),
  }
}

/** Whom money under these terms is set aside for, if they are a hold's: only that one has it, all or part, and its owner waits until the time is up. */
function payeeOf({ takers, to, price, period, fromMs, bound }: terms.Terms): string | null {
  const [taker, ...more] = takers ?? []
  return bound && taker && !more.length && to && toHex(to) === toHex(taker) && !price && !period && fromMs === 0n ? toHex(taker) : null
}

/** An error in words for the person, which a form shows as it is. */
const says = (userMessage: string): Error & { readonly userMessage: string } => Object.assign(new Error(userMessage), { userMessage })

/** Run one of the page's own commands; a refusal is an error. */
async function write(name: string, input: Readonly<Record<string, unknown>>): Promise<void> {
  if (!session) throw says('This page is not ready yet.')
  const result = await (await session.command(name, input)).materialized()
  if (result?.outcome && result.outcome !== 'accepted') throw says(`This was refused: ${result.rejectionCode ?? result.outcome}`)
}

const nameOf = (who: string): string => {
  if (!view) return shortHash(who)
  return who === view.me ? 'You' : view.people.get(who) ?? shortHash(who)
}

/** Days are the same everywhere: they begin and end by UTC. */
const formatDay = (ms: number): string => new Date(ms).toLocaleDateString(undefined, { dateStyle: 'medium', timeZone: 'UTC' })
const amountOf = (n: bigint): string => `${formatAmount(n, DECIMALS)} ${view?.money?.name ?? ''}`.trim()

// ── nothing is signed before its person has seen this
const strangers = (review: IntentReview): number => review.asks.filter(a => !a.terms && !a.takes).length
function describe(review: IntentReview, currency: string): string[] {
  const lines: string[] = []
  const amount = (r: { readonly amount: bigint }): string => `${formatAmount(r.amount, DECIMALS)} ${currency}`
  const until = ({ kind, ms }: terms.Until): string => (kind === 'for' ? `for ${ms / terms.DAY_MS} days` : `until ${formatDay(Number(ms))}`)
  const aside = (t: terms.Terms): string => {
    const payee = payeeOf(t)
    return payee && t.until ? `${amount(t)} for ${nameOf(payee)} ${until(t.until)}` : `${amount(t)} under terms this page does not know`
  }
  // What goes into an account that begins here is said by its terms
  const begins = new Set(review.asks.flatMap(a => a.terms ? [toHex(a.at)] : []))
  for (const r of review.gives) lines.push(`Your account goes down by ${amount(r)}.`)
  for (const p of review.pays) if (!begins.has(toHex(p.to))) lines.push(`${nameOf(toHex(p.to))} gets ${amount(p)}.`)
  for (const r of review.receives) lines.push(`Your account goes up by ${amount(r)}.`)
  for (const { terms: t } of review.asks) if (t) lines.push(`Sets aside: ${aside(t)}.`)
  for (const r of review.makes) lines.push(`Issues ${amount(r)}.`)
  for (const r of review.destroys) lines.push(`Takes ${amount(r)} out of circulation.`)
  // This page asks no contract for anything but what is set aside, so a plan that does is none of its own
  const strange = strangers(review)
  if (strange) lines.push(`Asks ${strange} contract(s) that this page does not know.`)
  if (review.concerns.length) lines.push(`Not understood: ${review.concerns.map(c => c.kind).join(', ')}.`)
  return lines
}

function ask(what: string, currency: string): (review: IntentReview) => Promise<boolean> {
  return review => new Promise(resolve => {
    const unknown = review.concerns.length > 0 || strangers(review) > 0
    const button = (kind: string, yes: boolean, label: string): HTMLElement =>
      el(`button.ds-btn${kind}`, { type: 'button', disabled: yes && unknown, onclick: () => dialog.close(yes ? 'sign' : '') }, label)
    const dialog = el('dialog.ask', { 'aria-label': 'Check before you sign' }, el('h2', 'Check before you sign'),
      el('div.review', el('p', what), describe(review, currency).map(line => el('p', line))), el('div.actions', button('', true, 'Sign'), button('.secondary', false, 'Cancel')))
    // Escape and Cancel both mean no
    dialog.addEventListener('close', () => { dialog.remove(); resolve(dialog.returnValue === 'sign') })
    document.body.append(dialog)
    dialog.showModal()
  })
}

const REASONS: Readonly<Record<string, string>> = { 'deal:too_little': 'The account does not hold that much.' }

async function send(plan: IntentPlan, what: string, currency = view?.money?.name ?? ''): Promise<boolean> {
  if (!ledger) throw says('This page is not ready yet.')
  const result = await ledger.send(plan, ask(what, currency))
  if (!result) return false
  if (result.outcome !== 'accepted') throw says(REASONS[result.outcome] ?? `The ledger refused this: ${result.outcome}`)
  await render()
  return true
}

const attempt = (runAction: () => Promise<void>): (() => Promise<void>) => async () => {
  try { await runAction() } catch (error) { toast(error instanceof Error ? error.message : String(error), { tone: 'danger' }) }
}

// ── forms
const typedAmount = (value: unknown): bigint => {
  const n = parseAmount(String(value ?? ''), DECIMALS)
  if (n === null) throw says(`Enter an amount such as 12.50, with at most ${DECIMALS} decimals.`)
  return n
}

const others = (): Array<{ readonly value: string; readonly label: string }> =>
  view ? [...view.people].filter(([who]) => who !== view?.me).map(([value, label]) => ({ value, label })) : []

const termsProgram = (): Uint8Array => {
  const program = view?.status.termsProgram
  if (!program) throw says('This page can\'t set money aside.')
  return program
}

const paySheet = mountSheet({
  path: '/pay', title: 'Pay', render(_id, body) {
    if (!view?.money) return
    if (!others().length) return void body.append(el('p.ds-muted', 'Nobody else has an account yet. People appear here once they open the page and enter their name.'))
    const editor = mountFieldEditor<PayFormValues>(body, {
      submitLabel: 'Continue', value: { until: '' }, fields: [
        { name: 'to', label: 'To', type: 'choice', required: true, options: others() },
        { name: 'amount', label: 'Amount', required: true, placeholder: '12.50' },
        { name: 'until', label: 'Only set aside until', type: 'date', hint: 'Before that day the other person decides what to keep of it. From then on it is yours again.' },
      ], async onSubmit(values) {
        if (!view?.money) return
        const amount = typedAmount(values.amount)
        const until = values.until ? Date.parse(values.until) : null
        if (until !== null && !(until > Date.now())) throw says('Choose a day that is still to come.')
        const from = fromHex(view.me), to = fromHex(values.to), sum = { resourceId: fromHex(view.money.resourceId), amount }
        const done = await send(until === null ? pay({ from, to, ...sum }) : terms.setAside(terms.aside(termsProgram(), terms.hold({ owner: from, to, sum, until: terms.untilMs(BigInt(until)) })), from),
          until === null ? `Pay ${nameOf(values.to)} ${amountOf(amount)}.` : `Set ${amountOf(amount)} aside for ${nameOf(values.to)}.`)
        if (done) { paySheet.close(); toast(until === null ? 'Paid' : 'Set aside') }
      },
    })
    return () => editor.destroy()
  },
})

const devicesSheet = mountSheet({
  path: '/system', title: 'Devices & access', render(_id, body) {
    if (!session) return
    const handle = mountDevices({ root: body, session, pageUrl: location.href, configuration })
    return () => handle.close?.()
  },
})

// ── the page
function nameForm(): HTMLElement {
  const box = el('section', el('h2', 'Your name'), el('p.ds-muted', 'Others need it to pay you.'))
  mountFieldEditor<NameFormValues>(box, {
    submitLabel: 'Save', fields: [{ name: 'name', label: 'Name', required: true, maxlength: 60 }],
    async onSubmit({ name }) { await write('introduce', { name: String(name).trim() }); await render() },
  })
  return box
}

/** A program of the ledger, which its log names from then on. Only whoever sets it up loads them from here. */
const program = async (name: 'rules' | 'book' | 'terms'): Promise<Uint8Array> => {
  const file = await fetch(new URL(`./${name}.wasm`, import.meta.url))
  if (!file.ok) throw says('The ledger\'s program could not be loaded. Try again.')
  return new Uint8Array(await file.arrayBuffer())
}

function setUpForm(): HTMLElement {
  const box = el('section', el('h2', 'Set up the group\'s money'), el('p.ds-muted', 'You issue it: the first amount goes into your account. You can keep the right to issue more, and everyone can see whether you did.'))
  mountFieldEditor<SetUpFormValues>(box, {
    submitLabel: 'Continue', value: { more: true }, fields: [
      { name: 'name', label: 'What it is called', required: true, placeholder: 'points', maxlength: 40 },
      { name: 'amount', label: 'First amount', required: true, placeholder: '1000' },
      { name: 'more', label: 'Keep the right to issue more', type: 'toggle' },
    ], async onSubmit(values) {
      if (!ledger || !view) throw says('This page is not ready yet.')
      const amount = typedAmount(values.amount), name = String(values.name).trim()
      const status = view.status.ref ? view.status : await ledger.setUp({ rules: await program('rules'), book: await program('book'), contracts: [await program('terms')] })
      if (!status.ref) throw says('The ledger could not be set up.')
      const me = status.me.principalId
      const money = asset(status.ref, me, { name, decimals: DECIMALS, ...(values.more ? {} : { supply: 'fixed' as const }) })
      const known = (await ledger.assets()).some(a => toHex(assetOf(a.definition).resourceId) === toHex(money.resourceId))
      if (!known && !(await send(defineAsset(money, me, [{ to: me, amount }]),
        `Issue ${formatAmount(amount, DECIMALS)} ${name}.`, name))) return
      await write('money', { resourceId: toHex(money.resourceId), name })
      await render()
    },
  })
  return box
}

function holdRow({ lot, payer, payee, endsMs }: HoldEntry): HTMLElement {
  const currentMe = view?.me ?? ''
  const { has, aside } = lot, mine = payer === currentMe, me = fromHex(currentMe), ended = endsMs <= Date.now(), by = terms.speaking(me)
  const act = (label: string, plan: () => IntentPlan, what: string): HTMLElement =>
    el('button.ds-btn.secondary.sm', { type: 'button', onclick: attempt(async () => { if (await send(plan(), what)) toast('Done') }) }, label)
  return el('li', el('span', mine ? `For ${nameOf(payee)}` : `From ${nameOf(payer)}`, el('br'), el('small.ds-muted', `until ${formatDay(endsMs)}`)),
    el('b', amountOf(has)), ended ? badge('Ended', 'warn') : null,
    mine ? (ended ? act('Take it back', () => terms.takeAside(aside, has, { taker: me, by }), `Take ${amountOf(has)} back into your account.`) : null)
      : ended ? null : el('span.actions', act('Keep it', () => terms.capture(lot, has, me), `Keep the ${amountOf(has)} set aside for you.`),
        act('Give it back', () => terms.handBack(aside, has, me, by), `Give back the ${amountOf(has)} set aside for you.`)))
}

let drawing: Promise<void> | null = null
async function render(): Promise<void> {
  // One at a time: a change that arrives meanwhile is drawn after
  const next = (drawing ?? Promise.resolve()).catch(() => {}).then(draw)
  drawing = next
  await next
}

const joined = (): boolean => session?.status?.extensions?.history !== 'awaiting-admission'
let joining: DevicesViewHandle | undefined
let expiry: ReturnType<typeof setTimeout> | undefined

function joinView(): HTMLElement {
  const root = el('div')
  if (session) joining = mountDevices({ root, session, pageUrl: location.href, configuration })
  return el('section', el('h2', 'Join this page'), el('p.ds-muted', 'You need to be let in before you can have an account here.'), root)
}

async function draw(): Promise<void> {
  if (!joined()) {
    if (main.dataset.step !== 'join') { main.dataset.step = 'join'; main.replaceChildren(joinView()) }
    return
  }
  joining?.close?.()
  joining = undefined
  try { view = await load() } catch (error) {
    main.dataset.step = 'error'
    return void main.replaceChildren(emptyState({ icon: 'alert', tone: 'error', title: 'The ledger could not be read', body: error instanceof Error ? error.message : String(error), action: { label: 'Try again', run: () => void render() } }))
  }
  // Leave a form someone is filling in alone
  const current = view
  const step = !current.people.has(current.me) ? 'name' : !current.money ? (current.admin ? 'set-up' : 'wait') : 'money'
  if (step !== 'money' && main.dataset.step === step) return
  main.dataset.step = step
  if (step === 'name') return void main.replaceChildren(nameForm())
  if (step === 'set-up') return void main.replaceChildren(setUpForm())
  if (step === 'wait' || !current.money) return void main.replaceChildren(el('p.ds-muted', 'The page\'s owner has not set up the money yet.'))
  // Nothing is written when time runs out, so the page has to look again by itself
  clearTimeout(expiry)
  const next = Math.min(...current.holds.map(h => h.endsMs - Date.now()).filter(ms => ms > 0))
  if (next < 2 ** 31) expiry = setTimeout(() => void render(), next + 50)
  const sections: Array<HTMLElement | null> = [
    el('section.balance', el('small', 'Your balance'), el('strong', { dataset: { balance: 'me' } }, amountOf(current.balances.get(current.me) ?? 0n))),
    el('div.actions', el('button.ds-btn', { type: 'button', onclick: () => paySheet.open('new') }, 'Pay someone')),
    current.holds.length ? el('section', el('h2', 'Set aside'), el('ul.rows', current.holds.map(holdRow))) : null,
    el('section', el('h2', 'Everyone'), el('ul.rows', [...current.balances].map(([who, n]) =>
      el('li', el('span', who === current.me ? `${current.people.get(who) ?? 'You'} (you)` : nameOf(who)), el('b', amountOf(n)))))),
  ]
  main.replaceChildren(...sections.filter((node): node is HTMLElement => node !== null))
}

configuration = await loadPublicConfiguration({ url: new URL('./configuration.json', import.meta.url) })
const profileId = browserProfileId(configuration.applicationId), { viewId } = openPageStorage({ profileId })
const attachment = await openBrowserOwner({ workerUrl: new URL('./worker.mjs', import.meta.url), profileId, applicationId: configuration.applicationId, configuration, context: { viewId }, timeoutMs: 30_000 })
session = attachment.session
ledger = ledgerClient(session)
shell.setSubtitle('Payments show at once and settle by themselves')
shell.bindSession(session)
session.onChange?.(() => void render())
let member = joined()
session.onStatus?.(() => { if (joined() !== member) { member = joined(); void render() } })
await render()
