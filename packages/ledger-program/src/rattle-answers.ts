/// <reference lib="dom" />
/**
 * Deterministic Rattle `answers`-ABI contract host adapter (`Wasm.Promise.asked` /
 * `chronolog-rattle/wasm/answers/host.mjs`), matching `crates/ledger/oracle/src/things.rs` bit-for-bit.
 *
 * A verified Rattle `answers` module imports:
 * - `"host"."m"`: linear memory (initial 1..=1024 pages, capped at 64 MiB)
 * - `"host"."0"`: overflow abort `() -> ()`
 * - `"host"."1"`: panic abort `() -> ()`
 * - `"host"."2"`: system `(i64 x 7) -> i64` (`read(0)` stdin, `write(1)` stdout, `exit_group(231)`, else `-38` ENOSYS)
 * - `"host"."3"`: maps `(i64) -> i64` (grows zeroed pages up to 64 MiB, returns old byte length or 0)
 * - `"host"."4"`: unmaps `(i64, i64) -> i64` (returns 0)
 * - `"host"."5"`: moves `(i64, i64, i64) -> i64` (maps new size, copies clamped min(size, newSize) bytes, returns new start or 0)
 * and exports `f<N>` (`() -> ()`), where the highest-numbered `f<N>` is the entry.
 */

const PAGE_BYTES = 65_536
const MOST_PAGES = 1024
const MOST_MEMORY_BYTES = BigInt(MOST_PAGES * PAGE_BYTES) // 64 MiB
const MOST_IO_BYTES = 1n << 30n
const MAX_ANSWER_BYTES = 128 * 1024
const ENOSYS = -38n

const u64 = (n: bigint): bigint => BigInt.asUintN(64, n)

class HostEnd extends Error {
  constructor(readonly status: number | null) {
    super('rattle-host-end')
  }
}

export interface RattleAnswersModule {
  readonly module: WebAssembly.Module
  readonly initialPages: number
  readonly entry: string
}

const ALLOWED_FUNC_IMPORTS = new Set(['0', '1', '2', '3', '4', '5'])

/**
 * Inspect a compiled WebAssembly module and return its Rattle `answers`-ABI descriptor,
 * or `null` if it does not conform to `Wasm.Promise.asked`.
 */
export function inspectRattleAnswersModule(module: WebAssembly.Module): RattleAnswersModule | null {
  const imports = WebAssembly.Module.imports(module)
  let hasMemory = false
  for (const imp of imports) {
    if (imp.module !== 'host') return null
    if (imp.name === 'm' && imp.kind === 'memory') {
      if (hasMemory) return null
      hasMemory = true
    } else if (imp.kind === 'function' && ALLOWED_FUNC_IMPORTS.has(imp.name)) {
      // validated at instantiation by WebAssembly engine
    } else {
      return null
    }
  }
  if (!hasMemory) return null
  const fnExports = WebAssembly.Module.exports(module)
    .filter(e => e.kind === 'function' && /^f\d+$/.test(e.name))
    .map(e => ({ name: e.name, index: Number(e.name.slice(1)) }))
  if (fnExports.length === 0) return null
  fnExports.sort((a, b) => b.index - a.index)
  const entry = fnExports[0]!.name
  const initialPages = detectInitialPages(module, imports)
  if (initialPages === null) return null
  return { module, initialPages, entry }
}

/** Probe the minimum initial page count declared by `"host"."m"` (1..=1024). */
function detectInitialPages(module: WebAssembly.Module, imports: readonly WebAssembly.ModuleImportDescriptor[]): number | null {
  const stubs: Record<string, (...args: unknown[]) => unknown> = {}
  for (const imp of imports) {
    if (imp.kind !== 'function') continue
    stubs[imp.name] = imp.name === '0' || imp.name === '1' ? () => {} : () => 0n
  }
  for (let pages = 1; pages <= MOST_PAGES; pages++) {
    try {
      new WebAssembly.Instance(module, { host: { ...stubs, m: new WebAssembly.Memory({ initial: pages, maximum: MOST_PAGES }) } })
      return pages
    } catch (error) {
      if (!(error instanceof WebAssembly.LinkError)) return null
    }
  }
  return null
}

/**
 * Run a verified Rattle `answers`-ABI module on `input` in a fresh isolated instance.
 * Returns the single answer bytes iff `exit_group(0)` was called and stdout received one answer <= `maxAnswerBytes`,
 * or `null` otherwise (non-zero exit, panic, overflow, trap, OOB, multiple/zero writes, oversized).
 */
export function runRattleAnswers(
  compiled: RattleAnswersModule,
  input: Uint8Array,
  options: { readonly maxAnswerBytes?: number } = {},
): Uint8Array | null {
  const maxAnswerBytes = options.maxAnswerBytes ?? MAX_ANSWER_BYTES
  const memory = new WebAssembly.Memory({ initial: compiled.initialPages, maximum: MOST_PAGES })
  const answers: Uint8Array[] = []
  let taken = 0
  let status: number | null = null
  let oversized = false

  const abort = (): never => {
    throw new HostEnd(null)
  }

  const mapPages = (rawSize: bigint): number => {
    const size = u64(rawSize)
    if (size > MOST_MEMORY_BYTES) return 0
    const old = memory.buffer.byteLength / PAGE_BYTES
    const more = Math.ceil(Number(size) / PAGE_BYTES)
    if (old === 0 || old + more > MOST_PAGES) return 0
    if (more > 0) memory.grow(more)
    return old * PAGE_BYTES
  }

  const host: WebAssembly.ModuleImports = {
    m: memory,
    0: abort,
    1: abort,
    2: (rawNum: bigint, rawFile: bigint, rawAddr: bigint, rawSize: bigint): bigint => {
      const number = u64(rawNum)
      const file = u64(rawFile)
      const address = u64(rawAddr)
      const size = u64(rawSize)
      if (number === 231n) {
        status = Number(file & 255n)
        throw new HostEnd(status)
      }
      if (size > MOST_IO_BYTES) return ENOSYS
      if (number === 0n && file === 0n) {
        const avail = Math.max(0, input.length - taken)
        const n = Math.min(avail, Number(size))
        const addr = Number(address)
        if (addr < 0 || addr + n > memory.buffer.byteLength) abort()
        new Uint8Array(memory.buffer).set(input.subarray(taken, taken + n), addr)
        taken += n
        return BigInt(n)
      }
      if (number === 1n && file === 1n) {
        const addr = Number(address)
        const len = Number(size)
        if (addr < 0 || addr + len > memory.buffer.byteLength) abort()
        if (len > maxAnswerBytes || answers.length >= 2) {
          oversized = true
        } else {
          answers.push(new Uint8Array(memory.buffer, addr, len).slice())
        }
        return size
      }
      return ENOSYS
    },
    3: (rawSize: bigint): bigint => BigInt(mapPages(rawSize)),
    4: (): bigint => 0n,
    5: (rawAddr: bigint, rawSize: bigint, rawNewSize: bigint): bigint => {
      const address = u64(rawAddr)
      const size = u64(rawSize)
      const newSize = u64(rawNewSize)
      const start = mapPages(newSize)
      if (start !== 0) {
        const kept = Math.min(Number(size), Number(newSize))
        const from = address >= BigInt(start) ? start : Number(address)
        const end = Math.min(from + kept, start)
        if (end > from) new Uint8Array(memory.buffer).copyWithin(start, from, end)
      }
      return BigInt(start)
    },
  }

  const instance = new WebAssembly.Instance(compiled.module, { host })
  try {
    ;(instance.exports[compiled.entry] as () => void)()
  } catch (error) {
    if (error instanceof HostEnd) {
      // handled below via `status`
    } else if (error instanceof WebAssembly.RuntimeError || error instanceof RangeError) {
      return null
    } else {
      throw error
    }
  }
  if (oversized || status !== 0 || answers.length !== 1) return null
  const answer = answers[0]!
  return answer.length <= maxAnswerBytes ? answer : null
}
