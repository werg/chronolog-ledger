/** A page with money of its own (`formal/pay/Money.lean`): its owner begins a currency and says who is here, who may join and which version of the app it is, everybody says which passkey is theirs, and people pay one another. */
import type { LogApplicationSession } from '@chronolog/peer-session/log-service'
import { fromHex, GenesisName, principalId, sha256, toHex, utf8 } from '@chronolog-ledger/core'
import { asset, personOf } from '@chronolog-ledger/kit'
import { LEDGER_DOMAIN, LedgerSession, type LedgerPrograms } from '@chronolog-ledger/runtime/page'
import { isBound } from '@chronolog/ui/bind'
import { ofTopic, together, type MakeWorld } from '@chronolog/ui/device'
import { ownerOf, type Members, type OwnedPage } from '@chronolog/ui/owner'
import { ofPocket, type Passkey } from './app.js'
import type { KeeperCommand } from './schemas.js'
import type { WorkerContext } from './worker.js'

export type { Members }
export interface MoneyAbout {
  /** What the currency is called. Its name is in its id, so under another name than its owner gave it nothing is found. */
  readonly currency: string
  /** How many places after the point its amounts have, which its id says too. By default 2. */
  readonly decimals?: number
  /** The topic that says who is paid at which key (`formal/pay/People.lean`). */
  readonly topic: string
  /** The ledger's rules and its money book, which only the device that begins it needs. */
  readonly programs: (app: LogApplicationSession) => Promise<LedgerPrograms>
  /** The program of the accounts out of which a device pays up to so much a day (`account.wasm`), by its id, and for the device that begins the ledger. */
  readonly accounts: { readonly id: Uint8Array; readonly program: (app: LogApplicationSession) => Promise<Uint8Array> }
  readonly members: Members
  /** Where new versions of the app wait for its owner. Without it the page has its app built in. */
  readonly page?: OwnedPage
}

/** The page's one currency. Its issuer is the log's creator, so that nobody else can have one with this id. */
export const currencyOf = (app: LogApplicationSession, name: string, decimals = 2): Uint8Array =>
  asset({ logId: fromHex(app.session.logId), domainId: LEDGER_DOMAIN }, fromHex(app.genesis.creator), { name, decimals, supply: 'fixed' }).resourceId
interface Person { readonly who: string; readonly key: string; readonly name: string }
const peopleOf = async (app: LogApplicationSession, topic: string): Promise<readonly Person[]> => (await app.query<{ readonly people: readonly Person[] }>(topic, null)).people

export const ofMoney = ({ currency, decimals = 2, topic, programs, accounts, members, page }: MoneyAbout, passkey?: Passkey): MakeWorld<WorkerContext> => {
  const mine = ({ identity }: WorkerContext): string => { const key = passkey ? passkey.key : identity.publicKey; return key ? toHex(principalId(key)) : '' }
  const ledger = ofPocket(async app => isBound(app, topic) ? { accountProgram: accounts.id, currency: { name: currency, asset: currencyOf(app, currency, decimals) }, people: (await peopleOf(app, topic)).map(({ key, name }) => ({ key: fromHex(key), name })) } : null, passkey, { early: { decimals } })
  const people: MakeWorld<WorkerContext> = async (context, later) => {
    const world = await ofTopic(topic)(context, later)
    return { ...world, async known() { const is = await world.known(); return is && { ...is, state: { ...is.state as object, mine: mine(context) } } } }
  }
  const owner: MakeWorld<WorkerContext> = context => {
    // Here they are known by the name that they are paid under
    const { app } = context, ledger = LedgerSession.on(app), itself = ownerOf(app, members, page ?? null, async () => new Map(isBound(app, topic) ? (await peopleOf(app, topic)).map(p => [p.who, p.name]) : []))
    return {
      async known() {
        // What there is goes into the account of the passkey in use here
        const key = mine(context), account = key === '' ? '' : toHex(personOf(accounts.id, fromHex(key)).at)
        return { me: app.identity.id, state: { money: { owner: app.can('admin'), begun: ledger.binding !== null, mine: account, currency, decimals }, page: await itself.known() } }
      },
      concerns: () => true,
      async send(_, command) {
        const [what, it] = command as KeeperCommand
        if (what === 'page') return await itself.send(it)
        const { to, much, currency: name } = it
        if (ledger.binding) return 'This page has its money already'
        const digest = sha256(utf8(name))
        await ledger.bind({ ...await programs(app), contracts: [await accounts.program(app)] }, {
          resources: [{ kind: 'fungible', displayDecimals: decimals, maxSupply: null, mintedBy: 'nobody', issuer: GenesisName.creator, salt: digest, metadataDigest: digest }],
          accounts: [{ owner: fromHex(to), resourceId: GenesisName.resource(0), amount: BigInt(much) }],
        })
        return null
      },
      close() {},
    }
  }
  return together(ledger, people, owner)
}
