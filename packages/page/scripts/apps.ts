/** The ledger's own apps (`formal/pay`): what each is tried over, and what Tendriller has of the ledger. For the script beside this, and the tests. */
import { readFile } from 'node:fs/promises'
import { createRequire } from 'node:module'
import { fileURLToPath } from 'node:url'
import { toHex } from '@chronolog-ledger/core'
import { loadContract, loadLedgerPrograms } from '@chronolog-ledger/runtime'
import { casRef, ContentAddressedStore, MemoryBytesStore, putBlobDag } from '@chronolog/peer-session/kernel'
import { type Beside, buildTry, type Over } from '@chronolog/ui/build'

/** An app, and with `+` the laws that a person may ask beside the log's: an agent's owner wants to be able to stop it, whatever app they use. */
export const APPS = ['Pay', 'Account', 'Wallet', 'Pool', 'People', 'Money', 'AgentControl+always_can_stop', 'Shared']
/** What an app needs on the ledger that it is tried on. */
const CONTRACTS: Readonly<Record<string, Parameters<typeof loadContract>[0]>> = { Pool: 'market', AgentControl: 'agent', Shared: 'account' }

export const at = (path: string): string => fileURLToPath(new URL(path, import.meta.url))
/** What an app in `formal/pay/out` is, by the name of a file there. */
export const made = async (name: string): Promise<Uint8Array> => new Uint8Array(await readFile(at(`../../../formal/pay/out/${name}`)))

/** The ledger of `src/try.ts`. `passkey`: the first person's money is their passkey's. */
export async function overLedger(module: string, passkey = false): Promise<Over> {
  const contract = CONTRACTS[module], { rules, book } = await loadLedgerPrograms()
  return { module: at('../src/try.ts'), files: { rules, book, ...(contract ? { contract: loadContract(contract).bytes } : {}), ...(passkey ? { passkey: new Uint8Array([1]) } : {}) } }
}

/** The files of a page that tries an app, all that a server has to have. A new log carries its JavaScript engine, which the page fetches: `buildTry` of 0.11.0 leaves that file out. */
export const tried = async (asked: Parameters<typeof buildTry>[0]): Promise<Readonly<Record<string, string | Buffer>>> =>
  ({ ...await buildTry(asked), 'wasm/quickjs.wasm': await readFile(createRequire(import.meta.url).resolve('@chronolog/peer-session/quickjs.wasm')) })

/** What Tendriller has beside the package: money for the Worker, the approval window, and the programs that a page's ledger needs. */
export async function beside(): Promise<Beside> {
  const { rules, book } = await loadLedgerPrograms(), account = loadContract('account')
  // Where it is stored is a hash over its blocks, and a ledger knows it by the hash of its bytes
  const ref = async (bytes: Uint8Array): Promise<string> => JSON.stringify(casRef((await putBlobDag(new ContentAddressedStore({ store: new MemoryBytesStore() }), bytes, 'public')).hash))
  const types = await Promise.all(['owner', 'money', 'approve'].map(async name => [`${name}.d.ts`, await readFile(at(`../src/tendriller/types/${name}.d.ts`), 'utf8')] as const))
  return {
    entries: Object.fromEntries(['owner', 'money', 'approve'].map(name => [name, at(`../src/tendriller/${name}.ts`)])),
    define: { RULES_PROGRAM: await ref(rules), BOOK_PROGRAM: await ref(book), ACCOUNT_PROGRAM: await ref(account.bytes), ACCOUNT_ID: JSON.stringify(toHex(account.id)) },
    files: { ...Object.fromEntries(types), 'rules.wasm': rules, 'book.wasm': book, 'account.wasm': account.bytes },
  }
}
