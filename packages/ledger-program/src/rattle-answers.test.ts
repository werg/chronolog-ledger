import { describe, expect, it } from 'vitest'
import { inspectRattleAnswersModule, runRattleAnswers } from './rattle-answers.js'

function lebU32(n: number): number[] {
  const out: number[] = []
  let v = n >>> 0
  do {
    let b = v & 0x7f
    v >>>= 7
    if (v !== 0) b |= 0x80
    out.push(b)
  } while (v !== 0)
  return out
}

function lebI64(n: bigint): number[] {
  const out: number[] = []
  let v = n
  for (;;) {
    const b = Number(v & 0x7fn)
    v >>= 7n
    const done = (v === 0n && (b & 0x40) === 0) || (v === -1n && (b & 0x40) !== 0)
    out.push(done ? b : b | 0x80)
    if (done) break
  }
  return out
}

const section = (id: number, body: number[]): number[] => [id, ...lebU32(body.length), ...body]
const strEnc = (s: string): number[] => {
  const b = new TextEncoder().encode(s)
  return [...lebU32(b.length), ...b]
}
const vecEnc = (items: number[][]): number[] => [...lebU32(items.length), ...items.flat()]
const i64Const = (v: bigint): number[] => [0x42, ...lebI64(v)]
const callSys = (num: bigint, a0: bigint, a1: bigint, a2: bigint): number[] => [
  ...[num, a0, a1, a2, 0n, 0n, 0n].flatMap(i64Const),
  0x10, 0x02,
]

function buildRattleModule(initialPages: number, i64Locals: number, entryBody: number[], dataAt64: number[] = []): Uint8Array<ArrayBuffer> {
  const types = [
    [0x60, 0x00, 0x00],
    [0x60, 0x07, 0x7e, 0x7e, 0x7e, 0x7e, 0x7e, 0x7e, 0x7e, 0x01, 0x7e],
    [0x60, 0x01, 0x7e, 0x01, 0x7e],
    [0x60, 0x02, 0x7e, 0x7e, 0x01, 0x7e],
    [0x60, 0x03, 0x7e, 0x7e, 0x7e, 0x01, 0x7e],
  ]
  const impFn = (name: string, ty: number) => [...strEnc('host'), ...strEnc(name), 0x00, ...lebU32(ty)]
  const impMem = [...strEnc('host'), ...strEnc('m'), 0x02, 0x00, ...lebU32(initialPages)]
  const imports = [impFn('0', 0), impFn('1', 0), impFn('2', 1), impFn('3', 2), impFn('4', 3), impFn('5', 4), impMem]
  const exp = (name: string, idx: number) => [...strEnc(name), 0x00, ...lebU32(idx)]
  const f0Code = [0x02, 0x00, 0x0b]
  const f1Body = [...(i64Locals > 0 ? [0x01, ...lebU32(i64Locals), 0x7e] : [0x00]), ...entryBody, 0x0b]
  const f1Code = [...lebU32(f1Body.length), ...f1Body]
  const bytes = [
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    ...section(1, vecEnc(types)),
    ...section(2, vecEnc(imports)),
    ...section(3, vecEnc([[0], [0]])),
    ...section(7, vecEnc([exp('f0', 6), exp('f1', 7)])),
    ...section(10, vecEnc([f0Code, f1Code])),
  ]
  if (dataAt64.length > 0) {
    const seg = [0x00, 0x41, ...lebI64(64n), 0x0b, ...lebU32(dataAt64.length), ...dataAt64]
    bytes.push(...section(11, vecEnc([seg])))
  }
  return Uint8Array.from(bytes)
}

describe('Rattle answers-ABI TypeScript host adapter', () => {
  it('runs a heap-using echo module (maps, read, moves, write, unmaps, exit 0)', () => {
    const body = [
      ...i64Const(100n), 0x10, 0x03, 0x21, 0x00,
      ...i64Const(0n), ...i64Const(0n), 0x20, 0x00, ...i64Const(100n), ...i64Const(0n), ...i64Const(0n), ...i64Const(0n), 0x10, 0x02, 0x21, 0x01,
      0x20, 0x00, 0x20, 0x01, ...i64Const(200n), 0x10, 0x05, 0x21, 0x02,
      ...i64Const(1n), ...i64Const(1n), 0x20, 0x02, 0x20, 0x01, ...i64Const(0n), ...i64Const(0n), ...i64Const(0n), 0x10, 0x02, 0x1a,
      0x20, 0x00, ...i64Const(100n), 0x10, 0x04, 0x1a,
      ...callSys(231n, 0n, 0n, 0n), 0x1a,
    ]
    const mod = new WebAssembly.Module(buildRattleModule(1, 3, body))
    const info = inspectRattleAnswersModule(mod)
    expect(info).not.toBeNull()
    expect(info!.entry).toBe('f1')
    expect(info!.initialPages).toBe(1)
    const out = runRattleAnswers(info!, new TextEncoder().encode('hello rattle'))
    expect(new TextDecoder().decode(out!)).toBe('hello rattle')
  })

  it('normalizes negative i64 args as unsigned u64 and refuses panics/overflow/non-zero exit/multiple writes', () => {
    const unsignedBody = [
      ...i64Const(-1n), 0x10, 0x03, ...i64Const(0n), 0x52, 0x04, 0x40, 0x10, 0x01, 0x0b,
      ...callSys(0n, 0n, 64n, -1n), ...i64Const(-38n), 0x52, 0x04, 0x40, 0x10, 0x01, 0x0b,
      ...callSys(1n, 1n, 64n, 1n), 0x1a,
      ...callSys(231n, 0n, 0n, 0n), 0x1a,
    ]
    const unsignedInfo = inspectRattleAnswersModule(new WebAssembly.Module(buildRattleModule(1, 0, unsignedBody, [42])))!
    expect(runRattleAnswers(unsignedInfo, new Uint8Array())).toEqual(Uint8Array.of(42))

    const panicInfo = inspectRattleAnswersModule(new WebAssembly.Module(buildRattleModule(1, 0, [0x10, 0x01])))!
    expect(runRattleAnswers(panicInfo, new Uint8Array())).toBeNull()

    const exit1Info = inspectRattleAnswersModule(
      new WebAssembly.Module(buildRattleModule(1, 0, [...callSys(1n, 1n, 64n, 1n), 0x1a, ...callSys(231n, 1n, 0n, 0n), 0x1a], [9])),
    )!
    expect(runRattleAnswers(exit1Info, new Uint8Array())).toBeNull()

    const twoWritesInfo = inspectRattleAnswersModule(
      new WebAssembly.Module(
        buildRattleModule(1, 0, [...callSys(1n, 1n, 64n, 1n), 0x1a, ...callSys(1n, 1n, 64n, 1n), 0x1a, ...callSys(231n, 0n, 0n, 0n), 0x1a], [7]),
      ),
    )!
    expect(runRattleAnswers(twoWritesInfo, new Uint8Array())).toBeNull()
  })
})
