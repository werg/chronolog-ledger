/** The ledger's own apps (`formal/pay`): what each is tried over. For the script beside this, and the tests. */
import { readFile } from 'node:fs/promises'
import { fileURLToPath } from 'node:url'
import { loadContract, loadLedgerPrograms } from '@chronolog-ledger/runtime'
import { buildTry, type Over } from '@chronolog/ui/build'

/** An app, and with `+` the laws that a person may ask beside the log's: an agent's owner wants to be able to stop it, whatever app they use. */
export const APPS = ['Pay', 'Account', 'Wallet', 'Pool', 'People', 'Money', 'AgentControl+always_can_stop', 'Shared', 'CrossLedger+always_can_reclaim']
/** What an app needs on the ledger that it is tried on. */
const CONTRACTS: Readonly<Record<string, Parameters<typeof loadContract>[0]>> = { Account: 'terms', Wallet: 'terms', Pool: 'market', AgentControl: 'agent', CrossLedger: 'terms' }

export const at = (path: string): string => fileURLToPath(new URL(path, import.meta.url))
/** What an app in `formal/pay/out` is, by the name of a file there. */
export const made = async (name: string): Promise<Uint8Array> => new Uint8Array(await readFile(at(`../../../formal/pay/out/${name}`)))

/** The ledger of `src/try.ts`. `passkey`: the first person's money is their passkey's. */
export async function overLedger(module: string, passkey = false): Promise<Over> {
  const contract = CONTRACTS[module], { rules, book } = await loadLedgerPrograms()
  return { module: at('../src/try.ts'), files: { rules, book, accounts: loadContract('account').bytes, ...(contract ? { contract: loadContract(contract).bytes } : {}), ...(passkey ? { passkey: new Uint8Array([1]) } : {}) } }
}

/** The files of a page that tries an app (`@chronolog/ui` 0.22+ includes `wasm/quickjs.wasm`). */
export const tried = async (asked: Parameters<typeof buildTry>[0]): Promise<Readonly<Record<string, string | Buffer>>> =>
  await buildTry(asked)

/** What Lean made of each of them, by the name of its module. */
export const programs = async (): Promise<Readonly<Record<string, string>>> => Object.fromEntries(await Promise.all(APPS.map(async app => {
  const module = app.split('+')[0]!
  return [module, await readFile(at(`../../../formal/pay/out/${module}.program`), 'utf8')] as const
})))
