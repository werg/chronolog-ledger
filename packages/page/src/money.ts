/** A page with money of its own (`formal/pay/Money.lean`): its owner begins a currency, everybody says which passkey is theirs, and people pay one another. */
import type { LogApplicationSession } from '@chronolog/peer-session/log-service'
import { fromHex, GenesisName, principalId, sha256, toHex, utf8 } from '@chronolog-ledger/core'
import { asset } from '@chronolog-ledger/kit'
import { LEDGER_DOMAIN, LedgerSession } from '@chronolog-ledger/runtime/page'
import { isBound } from '@chronolog-ledger/ui/bind'
import { ofTopic, together, type MakeWorld } from '@chronolog-ledger/ui/device'
import { ofPocket, type Passkey } from './app.js'
import type { WorkerContext } from './worker.js'

export interface MoneyAbout {
  /** What the currency is called. Its name is in its id, so under another name than its owner gave it nothing is found. */
  readonly currency: string
  /** The topic that says who is paid at which key (`formal/ui/People.lean`). */
  readonly topic: string
  /** The ledger's program, which only the device that begins it needs. */
  readonly program: (app: LogApplicationSession) => Promise<Uint8Array>
}

/** The page's one currency. Its issuer is the log's creator, so that nobody else can have one with this id. */
export const currencyOf = (app: LogApplicationSession, name: string): Uint8Array =>
  asset({ logId: fromHex(app.session.logId), domainId: LEDGER_DOMAIN }, fromHex(app.genesis.creator), { name, decimals: 2, supply: 'fixed' }).resourceId
interface Person { readonly who: string; readonly key: string; readonly name: string }
const peopleOf = async (app: LogApplicationSession, topic: string): Promise<readonly Person[]> => (await app.query<{ readonly people: readonly Person[] }>(topic, null)).people

export const ofMoney = ({ currency, topic, program }: MoneyAbout, passkey?: Passkey): MakeWorld<WorkerContext> => {
  const mine = ({ identity }: WorkerContext): string => { const key = passkey ? passkey.key : identity.publicKey; return key ? toHex(principalId(key)) : '' }
  const ledger = ofPocket(async app => isBound(app, topic) ? { currency: { name: currency, asset: currencyOf(app, currency) }, people: (await peopleOf(app, topic)).map(({ key, name }) => ({ key: fromHex(key), name })) } : null, passkey, { early: true })
  const people: MakeWorld<WorkerContext> = async (context, later) => {
    const world = await ofTopic(topic)(context, later)
    return { ...world, async known() { const is = await world.known(); return is && { ...is, state: { ...is.state as object, mine: mine(context) } } } }
  }
  const owner: MakeWorld<WorkerContext> = context => {
    const { app } = context, ledger = LedgerSession.on(app)
    return {
      known: async () => ({ me: app.identity.id, state: { owner: app.can('admin'), begun: ledger.binding !== null, mine: mine(context), currency } }),
      concerns: () => true,
      async send(_, command) {
        const { to, much, currency: name } = command as { readonly to: string; readonly much: number | string; readonly currency: string }
        if (ledger.binding) return 'This page has its money already'
        const digest = sha256(utf8(name))
        await ledger.bind(await program(app), {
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
