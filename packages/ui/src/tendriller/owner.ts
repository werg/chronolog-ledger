/** For whoever publishes a verified page (Tendriller): what its log has to be told, from the files that `ui page` makes. */
import { casRef, ContentAddressedStore, MemoryBytesStore, parseCasRef, putBlobDag } from '@chronolog/peer-session/kernel'
import { putChecker, RELEASE_REDUCER } from '../release.js'
import { themeIssues, type UiTheme } from '../web/theme.js'
import type { Verified } from './worker.js'

export interface Files { readonly rules: string; readonly spec: Uint8Array; readonly release: Uint8Array; /** lean-program.wasm */ readonly checker: Uint8Array; /** For an app with money: ledger.wasm, and account.wasm for paying up to so much a day without a passkey. */ readonly ledger?: { readonly program: Uint8Array; readonly accounts: Uint8Array } }
interface Content { readonly specifier: string; readonly ref: string; readonly nodes: readonly { readonly hash: string; readonly bytes: Uint8Array }[] }
export interface Told {
  /** For `log.bind`: the topic's rules, and the topic that holds releases to the spec. */
  readonly bind: { readonly sources: Readonly<Record<string, string>>; readonly packages: readonly Content[]; readonly topics: Readonly<Record<string, { readonly module: string; readonly config: unknown }>> }
  /** The command that hands the release in, once these are bound. */
  readonly release: { readonly topic: string; readonly command: 'release'; readonly input: { readonly release: string } }
}
export async function tell({ topic, releases, currency, theme }: Verified & { readonly theme?: UiTheme }, { rules, spec, release, checker, ledger }: Files): Promise<Told> {
  if (currency !== undefined && !ledger) throw new Error('A page with money needs the ledger\'s programs')
  const issues = theme ? themeIssues(theme) : []
  if (issues.length > 0) throw new Error(`The theme of this page can't be used: ${issues.join('; ')}`)
  const cas = new ContentAddressedStore({ store: new MemoryBytesStore() }), descriptor = await putChecker(cas, checker, spec), app = casRef((await putBlobDag(cas, release, 'public')).hash)
  const store = async (bytes: Uint8Array): Promise<string> => casRef((await putBlobDag(cas, bytes, 'public')).hash)
  const content = async (specifier: string, ref: string): Promise<Content> => ({ specifier, ref, nodes: await Promise.all([...await cas.reachable([parseCasRef(ref)])].map(async hash => ({ hash, bytes: (await cas.getRaw(hash, 'any'))! }))) })
  return {
    bind: {
      sources: { 'verified/rules': rules, 'verified/releases': RELEASE_REDUCER },
      // The owner begins the ledger in the page, on a sheet of the Guard's. Until then its programs only lie there
      packages: [await content('verified/checker', descriptor), await content('verified/app', app), ...currency !== undefined && ledger ? [await content('verified/ledger', await store(ledger.program)), await content('verified/accounts', await store(ledger.accounts))] : []],
      topics: { [topic]: { module: 'verified/rules', config: { approves: true } }, [releases]: { module: 'verified/releases', config: { derive: { descriptors: [descriptor] } } } },
    },
    release: { topic: releases, command: 'release', input: { release: app } },
  }
}
