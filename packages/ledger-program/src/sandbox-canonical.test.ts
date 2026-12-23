import { createHash } from 'node:crypto'
import { afterEach, describe, expect, it } from 'vitest'
import * as chronolog from '@chronolog/peer-session/canonical'
import { createBuiltinRuntime, DEFAULT_RUNTIME_MANIFEST, sqliteProvider } from '@chronolog/peer-session'
import { ContentAddressedStore, MemoryBytesStore, QuickJsSandbox } from '@chronolog/peer-session/kernel'
import { bundleLedgerReducer } from './bundle.js'
import { isHex } from './reducer.js'
import { guardCodec } from './rules.js'
import { bytesToHex, hexToBytes, sha256Sync } from './sandbox-canonical.js'
import { Utf8Decoder } from './sandbox-globals.js'

/** What the reducer's bundle uses in place of Chronolog's helpers does what they do, on bad input too. */
const bytes = (n: number, seed = 1) => Uint8Array.from({ length: n }, (_, i) => (i * 167 + seed * 91 + (i >> 3)) & 255)
/** What `f` gives, or how it fails. */
const of = (f: () => unknown) => { try { return { is: f() } } catch (error) { const e = error as Error & { code?: string }; return { name: e.constructor.name, code: e.code, message: e.message } } }
const GOOD = ['', '00', 'ff', 'AB', 'aBcD', '0123456789abcdefABCDEF', '1e', 'ab'.repeat(33)]
const BAD = ['0', 'abc', 'g0', '0g', 'zz', '0x', '0x12', '+1', '-1', ' 1', '1 ', '1_', '.1', 'ab\n', '\nab', 'ab\n\n', 'ab ', 'ab\0\0', '٣٣', 'éé', '😀', 'ＡＢ', 'ab'.repeat(40) + 'g0', 'abcdefg0', '0000000 ', '-0000001',
  'ab'.repeat(5000) + 'G0']

describe('hex in the reducer', () => {
  it('writes and reads what Chronolog does, for every length and offset', () => {
    const all = Uint8Array.from({ length: 256 }, (_, i) => i)
    for (const b of [all, ...Array.from({ length: 70 }, (_, n) => bytes(n)), bytes(1952), bytes(3309), all.subarray(3), all.subarray(1, 10), all.subarray(255)]) {
      const hex = chronolog.bytesToHex(b)
      expect(bytesToHex(b)).toBe(hex)
      expect(hexToBytes(hex)).toEqual(new Uint8Array(b))
      expect(hexToBytes(hex.toUpperCase())).toEqual(chronolog.hexToBytes(hex.toUpperCase()))
    }
  })
  it('takes and refuses the same texts, in the same words', () => {
    for (const s of [...GOOD, ...BAD]) expect([s, of(() => hexToBytes(s))]).toEqual([s, of(() => chronolog.hexToBytes(s))])
    for (const s of BAD) expect(of(() => hexToBytes(s))).toHaveProperty('message')
  })
  it('recognises the payload\'s hex as before: lowercase, whole bytes, nothing after it', () => {
    const before = /^(?:[0-9a-f]{2})*$/
    for (const s of [...GOOD, ...BAD]) expect([s, isHex(s)]).toEqual([s, before.test(s)])
    expect([isHex('AB'), isHex('abc'), isHex('ab\n'), isHex(12), isHex(null), isHex(['ab']), isHex('abab', 2), isHex('ab', 2)]).toEqual([false, false, false, false, false, false, true, false])
  })
})

it('reads UTF-8 as the platform does, malformed too', () => {
  const texts = [[], [0x61], [0x7f], [0x80], [0x61, 0x80], [0xc3, 0xa9], [0xc3], [0xc0, 0x80], [0xe2, 0x82, 0xac], [0xed, 0xa0, 0x80], [0xf0, 0x9f, 0x98, 0x80], [0xf5, 0x80, 0x80, 0x80], [0xff], [0]]
    .map(x => Uint8Array.from(x))
  for (const b of [...texts, ...['a'.repeat(9000), 'a'.repeat(4095) + 'é' + 'b'.repeat(4096)].map(x => chronolog.utf8(x))]) {
    const [mine, theirs] = [Utf8Decoder, TextDecoder].map(D => { try { return new D('utf-8', { fatal: true }).decode(b) } catch (e) { return (e as Error).constructor.name } })
    expect(mine).toBe(theirs)
  }
})

describe('SHA-256 in the reducer', () => {
  const host = globalThis as { hostSha256?: (data: Uint8Array) => unknown }
  afterEach(() => { delete host.hostSha256 })
  // Around a block, two blocks and the length from which Chronolog asks Node's own instead of its JavaScript
  const SIZES = [0, 1, 31, 32, 55, 56, 57, 63, 64, 65, 119, 120, 127, 128, 767, 768, 769, 1952, 1974, 3309, 70_000]
  const sha = (b: Uint8Array) => createHash('sha256').update(b).digest('hex')

  it('is the host\'s in Chronolog\'s sandbox, and the same bytes as Node\'s and Chronolog\'s own', async () => {
    const cas = new ContentAddressedStore({ store: new MemoryBytesStore() }), sandbox = new QuickJsSandbox({ builtins: createBuiltinRuntime({ providers: [sqliteProvider()] }) })
    const source = `import { sha256 } from 'chronolog:crypto'
export default { reduce(state, tx) { return tx.payload.map(n => sha256(Uint8Array.from({ length: n }, (_, i) => (i * 167 + 91 + (i >> 3)) & 255))) } }`
    const run = async (text: string, builtins: Record<string, string>, payload: unknown) => await sandbox.invoke({
      imports: {}, builtins, moduleSpecifier: 'cas:sha256-' + await cas.put(chronolog.utf8(text), [], 'public'), exportName: 'default',
      method: 'reduce', logId: null, state: null, payload, tx: { opId: 'probe', author: 'probe', authorTimestampMs: 1, operationId: 'probe' },
      executionState: null, publicOnly: false, topics: {}, cas, casPartition: 'public', readOnly: false, maxMemoryBytes: 64 << 20, maxFuel: 1e9,
    } as Parameters<QuickJsSandbox['invoke']>[0])
    const pinned = DEFAULT_RUNTIME_MANIFEST.builtins as Readonly<Record<string, string>>, builtin = (...names: string[]) => Object.fromEntries(names.map(n => [n, pinned[n]!]))
    try {
      expect(await run(source, builtin('chronolog:crypto'), SIZES)).toMatchObject({ ok: true, value: SIZES.map(n => sha(bytes(n))) })
      expect(SIZES.map(n => chronolog.bytesToHex(chronolog.sha256Sync(bytes(n))))).toEqual(SIZES.map(n => sha(bytes(n))))
      // Without it the ledger's own program does not start: no outcome, accepted or refused
      const without = await run(await bundleLedgerReducer(), builtin('chronolog:wasm', 'chronolog:prolly', 'chronolog:cas'), {}).then(r => r.ok ? 'an outcome' : r.code + ' ' + r.detail, (e: Error) => e.message)
      expect(without).toContain('BUILTIN_NOT_ENABLED:chronolog:crypto')
    } finally { sandbox.dispose() }
  }, 60_000)

  it('gives the host\'s digest, and takes no failure or odd answer for malformed input', () => {
    host.hostSha256 = sha
    for (const n of SIZES) expect(sha256Sync(bytes(n))).toEqual(chronolog.sha256Sync(bytes(n)))
    const fails = (answer: () => unknown, message: string) => {
      host.hostSha256 = answer
      // `guardCodec` turns a TypeError or RangeError into a refusal, which would be this replica's alone
      expect(of(() => guardCodec(() => sha256Sync(bytes(1))))).toEqual({ name: 'Error', code: undefined, message })
    }
    fails(() => { throw new TypeError('x') }, 'host sha256 failed')
    fails(() => { throw new RangeError('x') }, 'host sha256 failed')
    fails(() => { throw new Error('vm:fuel_exhausted') }, 'vm:fuel_exhausted')
    for (const odd of [undefined, null, '', 'ab', sha(bytes(1)).toUpperCase(), sha(bytes(1)) + '\n', bytes(32)]) fails(() => odd, 'host sha256 failed')
    delete host.hostSha256
    expect(of(() => sha256Sync(bytes(1)))).toMatchObject({ name: 'ReferenceError' })
  })
})
