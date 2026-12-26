/** For whoever publishes a verified page (Tendriller): what its log has to be told, from the files that `ui page` makes. */
import { casRef, ContentAddressedStore, MemoryBytesStore, parseCasRef, putBlobDag } from '@chronolog/peer-session/kernel'
import { putChecker, RELEASE_REDUCER } from '../release.js'
import type { Verified } from './worker.js'

export interface Files { readonly rules?: string; readonly spec: Uint8Array; readonly release: Uint8Array; /** lean-program.wasm */ readonly checker: Uint8Array }
interface Content { readonly specifier: string; readonly ref: string; readonly nodes: readonly { readonly hash: string; readonly bytes: Uint8Array }[] }
export interface Told {
  /** For `log.bind`: the topic's rules (if any), and the topic that holds releases to the spec. */
  readonly bind: { readonly sources: Readonly<Record<string, string>>; readonly packages: readonly Content[]; readonly topics: Readonly<Record<string, { readonly module: string; readonly config: unknown }>> }
  /** The command that hands the release in, once these are bound. */
  readonly release: { readonly topic: string; readonly command: 'release'; readonly input: { readonly release: string } }
}
export async function tell({ topic, ledger, releases }: Verified, { rules, spec, release, checker }: Files): Promise<Told> {
  const cas = new ContentAddressedStore({ store: new MemoryBytesStore() }), descriptor = await putChecker(cas, checker, spec), app = casRef((await putBlobDag(cas, release, 'public')).hash)
  const content = async (specifier: string, ref: string): Promise<Content> => ({ specifier, ref, nodes: await Promise.all([...await cas.reachable([parseCasRef(ref)])].map(async hash => ({ hash, bytes: (await cas.getRaw(hash, 'any'))! }))) })
  const sources: Record<string, string> = { 'verified/releases': RELEASE_REDUCER }
  const topics: Record<string, { readonly module: string; readonly config: unknown }> = {
    [releases]: { module: 'verified/releases', config: { derive: { descriptors: [descriptor] } } },
  }
  if (!ledger && topic && rules !== undefined) {
    sources['verified/rules'] = rules
    topics[topic] = { module: 'verified/rules', config: { approves: true } }
  }
  return {
    bind: {
      sources,
      packages: [await content('verified/checker', descriptor), await content('verified/app', app)],
      topics,
    },
    release: { topic: releases, command: 'release', input: { release: app } },
  }
}
