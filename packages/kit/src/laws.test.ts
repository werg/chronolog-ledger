import { describe, expect, it } from 'vitest'
import { AdmittedRecord, compareBytes, contentRef, onceId, ProgramAnswer, sha256, utf8 } from '@chronolog-ledger/core'
import { admitLawModule, checkAndPrepareLawClaim, convictLawModule, lawsSpecHash, signLawRefutation } from './laws.js'
import { TestLedger, testSigner } from './testing.js'

const lebU32 = (n: number): number[] => {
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
const lebI64 = (n: bigint): number[] => {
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

function rattleStaticAnswer(answerBytes: Uint8Array): Uint8Array {
  const types = [
    [0x60, 0x00, 0x00],
    [0x60, 0x07, 0x7e, 0x7e, 0x7e, 0x7e, 0x7e, 0x7e, 0x7e, 0x01, 0x7e],
    [0x60, 0x01, 0x7e, 0x01, 0x7e],
    [0x60, 0x02, 0x7e, 0x7e, 0x01, 0x7e],
    [0x60, 0x03, 0x7e, 0x7e, 0x7e, 0x01, 0x7e],
  ]
  const impFn = (name: string, ty: number) => [...strEnc('host'), ...strEnc(name), 0x00, ...lebU32(ty)]
  const impMem = [...strEnc('host'), ...strEnc('m'), 0x02, 0x00, ...lebU32(1)]
  const exp = (name: string, idx: number) => [...strEnc(name), 0x00, ...lebU32(idx)]
  const body = [...callSys(1n, 1n, 64n, BigInt(answerBytes.length)), 0x1a, ...callSys(231n, 0n, 0n, 0n), 0x1a]
  const f1Body = [0x00, ...body, 0x0b]
  const seg = [0x00, 0x41, ...lebI64(64n), 0x0b, ...lebU32(answerBytes.length), ...answerBytes]
  return Uint8Array.from([
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    ...section(1, vecEnc(types)),
    ...section(2, vecEnc([impFn('0', 0), impFn('1', 0), impFn('2', 1), impFn('3', 2), impFn('4', 3), impFn('5', 4), impMem])),
    ...section(3, vecEnc([[0]])),
    ...section(7, vecEnc([exp('f0', 6)])),
    ...section(10, vecEnc([[...lebU32(f1Body.length), ...f1Body]])),
    ...section(11, vecEnc([seg])),
  ])
}

describe('on-log law-governed Rattle contract admission (Spec 17 §5-6)', () => {
  it('commits, admits by L + 1 checker claims, executes Rattle contract, and stops on conviction', async () => {
    const alice = testSigner('alice')
    const checkers = [testSigner('c1'), testSigner('c2'), testSigner('c3')].sort((a, b) => compareBytes(a.principalId, b.principalId))
    const yes = ProgramAnswer.encode({ kind: 'yes', once: false, over: false, state: [{ at: 0, value: utf8('ok') }], takes: [], wants: [], becomes: null })
    const rattleWasm = rattleStaticAnswer(yes)
    const moduleHash = contentRef(rattleWasm)
    const laws = lawsSpecHash({
      laws: sha256(utf8('pool-law-v1')),
      checker: sha256(utf8('antt-image-v1')),
      statement: 'Wasm.Promise.FileKeeps',
      maxFuel: 400_000_000_000n,
      maxMemoryBytes: 128n * 1024n * 1024n,
    })
    const proof = sha256(utf8('kept-proof-archive'))
    const ledger = new TestLedger([alice, ...checkers], { programs: [rattleWasm] })
    ledger.programs = 'open'
    ledger.admission = { liars: 1, checkers: checkers.map(c => c.principalId) }

    // 1. Before admission: refused with program:not_admitted.
    const askPlan = {
      signers: [alice.principalId],
      asks: [{ thing: null, program: moduleHash, laws, input: new Uint8Array(), reads: [utf8('book')], units: 1_000 }],
      once: { id: onceId(null, new Uint8Array(28).fill(1)) },
    }
    expect(ledger.outcome(askPlan)).toBe('program:not_admitted')

    // 2. Two enrolled checkers (L + 1 = 2) run pinned checker off-path and commit.
    const prepared = await Promise.all(
      checkers.slice(0, 2).map((c, i) =>
        checkAndPrepareLawClaim(ledger.ref, c, { laws, module: moduleHash, proof }, () => ({
          status: 0,
          marks: sha256(utf8(`antt-run-marks-${i}`)),
        })),
      ),
    )
    for (const res of prepared) {
      expect(res.passed).toBe(true)
      if (!res.passed) throw new Error('expected pass')
      ledger.apply(res.commitPlan)
    }

    // 3. Reveal L + 1 claims to permanently write admitted/<hash>.
    const claims = prepared.map(r => {
      if (!r.passed) throw new Error('expected pass')
      return r.claim
    })
    ledger.apply(admitLawModule({ laws, module: moduleHash, proof }, claims, { submitter: alice.principalId }))

    const [admitted] = ledger.state.ask(ledger.rules, [{ kind: 'admitted', laws, module: moduleHash }])
    expect(admitted).not.toBeNull()
    expect(AdmittedRecord.encode(admitted!).length).toBeGreaterThan(0)
    expect(admitted!.convicted).toBeNull()

    // 4. Now the law-governed Rattle answers-ABI contract executes and writes state!
    const created = ledger.apply({ ...askPlan, once: { id: onceId(null, new Uint8Array(28).fill(2)) } })
    expect(created).toHaveLength(1)

    // 5. Fraud conviction by L + 1 checkers permanently stops the module.
    const refutation = signLawRefutation(ledger.ref, checkers.slice(1, 3), { laws, module: moduleHash, proof, reason: 'antt-image status 1' })
    ledger.apply(convictLawModule({ laws, module: moduleHash }, refutation, { submitter: alice.principalId }))

    const [stopped] = ledger.state.ask(ledger.rules, [{ kind: 'admitted', laws, module: moduleHash }])
    expect(stopped!.convicted).not.toBeNull()
    expect(ledger.outcome({ ...askPlan, once: { id: onceId(null, new Uint8Array(28).fill(3)) } })).toBe('program:convicted')
  })
})
