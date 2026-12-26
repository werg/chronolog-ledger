/** A page with money of its own (`formal/pay/Money.lean`): its owner begins a currency and can remove people, everybody says which passkey is theirs, and people pay one another. */
import type { LogApplicationSession } from '@chronolog/peer-session/log-service'
import { fromHex, GenesisName, principalId, sha256, toHex, utf8 } from '@chronolog-ledger/core'
import { asset } from '@chronolog-ledger/kit'
import { LEDGER_DOMAIN, LedgerSession } from '@chronolog-ledger/runtime/page'
import { isBound } from '@chronolog-ledger/ui/bind'
import { ofTopic, together, type MakeWorld } from '@chronolog-ledger/ui/device'
import { ofPocket, type Passkey } from './app.js'
import type { WorkerContext } from './worker.js'

/** Who is on the page, as whoever runs the page keeps them (`formal/ui/Members.lean`). */
export interface Members {
  /** Those that this device's person can remove for good, by their account. `name`: what they call themselves on the log. */
  removable(): readonly { readonly who: string; readonly name: string }[]
  /** They are out with all of their devices, until somebody lets them back in. */
  remove(who: string): Promise<unknown>
}
export interface MoneyAbout {
  /** What the currency is called. Its name is in its id, so under another name than its owner gave it nothing is found. */
  readonly currency: string
  /** The topic that says who is paid at which key (`formal/ui/People.lean`). */
  readonly topic: string
  /** The ledger's program, which only the device that begins it needs. */
  readonly program: (app: LogApplicationSession) => Promise<Uint8Array>
  /** The program of the accounts out of which a device pays up to so much a day (`account.wasm`), by its id, and for the device that begins the ledger. */
  readonly accounts: { readonly id: Uint8Array; readonly program: (app: LogApplicationSession) => Promise<Uint8Array> }
  readonly members: Members
}

/** The page's one currency. Its issuer is the log's creator, so that nobody else can have one with this id. */
export const currencyOf = (app: LogApplicationSession, name: string): Uint8Array =>
  asset({ logId: fromHex(app.session.logId), domainId: LEDGER_DOMAIN }, fromHex(app.genesis.creator), { name, decimals: 2, supply: 'fixed' }).resourceId
interface Person { readonly who: string; readonly key: string; readonly name: string }
const peopleOf = async (app: LogApplicationSession, topic: string): Promise<readonly Person[]> => (await app.query<{ readonly people: readonly Person[] }>(topic, null)).people

export const ofMoney = ({ currency, topic, program, accounts, members }: MoneyAbout, passkey?: Passkey): MakeWorld<WorkerContext> => {
  const mine = ({ identity }: WorkerContext): string => { const key = passkey ? passkey.key : identity.publicKey; return key ? toHex(principalId(key)) : '' }
  const ledger = ofPocket(async app => isBound(app, topic) ? { currency: { name: currency, asset: currencyOf(app, currency) }, people: (await peopleOf(app, topic)).map(({ key, name }) => ({ key: fromHex(key), name })) } : null, accounts.id, passkey, { early: true })
  const people: MakeWorld<WorkerContext> = async (context, later) => {
    const world = await ofTopic(topic)(context, later)
    return { ...world, async known() { const is = await world.known(); return is && { ...is, state: { ...is.state as object, mine: mine(context) } } } }
  }
  const owner: MakeWorld<WorkerContext> = context => {
    const { app } = context, ledger = LedgerSession.on(app)
    return {
      async known() {
        const admin = app.can('admin'), called = new Map(isBound(app, topic) ? (await peopleOf(app, topic)).map(p => [p.who, p.name]) : [])
        return { me: app.identity.id, state: {
          money: { owner: admin, begun: ledger.binding !== null, mine: mine(context), currency },
          // Here they are known by the name that they are paid under
          people: { admin, people: admin ? members.removable().map(({ who, name }) => ({ who, name: called.get(who) ?? name })) : [] },
        } }
      },
      concerns: () => true,
      async send(_, command) {
        const [what, it] = command as readonly ['money', { readonly to: string; readonly much: number | string; readonly currency: string }] | readonly ['people', { readonly who: string }]
        if (what === 'people') {
          try { await members.remove(it.who) } catch (error) { return error instanceof Error ? error.message : String(error) }
          return null
        }
        const { to, much, currency: name } = it
        if (ledger.binding) return 'This page has its money already'
        const digest = sha256(utf8(name))
        await ledger.bind(await program(app), {
          programs: [await accounts.program(app)],
          resources: [{ kind: 'fungible', displayDecimals: 2, maxSupply: null, mintedBy: 'nobody', issuer: GenesisName.creator, salt: digest, metadataDigest: digest }],
          accounts: [{ owner: fromHex(to), resourceId: GenesisName.resource(0), amount: BigInt(much) }],
        })
        return null
      },
      close() {},
    }
  }
  return together(ledger, people, owner)
}
