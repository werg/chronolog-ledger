/**
 * Rust Wasm kernel benchmark harness refreshing `docs/specs/COSTS.md`:
 *
 *   pnpm exec tsx bench/rust-kernel.ts [--count 100] [--warm 10]
 *
 * Measures real Rust Wasm kernel execution CPU time (fastest, p10, median), `boundOf` fuel ceiling,
 * kernel-metered fuel units, and canonical payload size across four core ledger workloads:
 *   1. plain transfer (`pay`)
 *   2. multi-row take (taking atomically from 4 laid sale rows in one transaction)
 *   3. account contract payment (2-of-3 `account.wasm` multisig payment)
 *   4. pool swap (`market.wasm` constant-product swap)
 */
import { availableParallelism, cpus, loadavg } from 'node:os'
import { parseArgs } from 'node:util'
import { Payload, rowId, sha256, Transaction, txId, utf8 } from '@chronolog-ledger/core'
import {
  acting,
  BOOK_KEY,
  forDays,
  group,
  newAccount,
  newPool,
  openPool,
  pay,
  PoolBook,
  rules,
  sell,
  trade,
  type IntentPlan,
  type Thing,
} from '@chronolog-ledger/kit'
import { program, TestLedger, testSigner } from '@chronolog-ledger/kit/testing'
import { boundOf } from '@chronolog-ledger/ledger-program/world'

const { values: args } = parseArgs({
  options: {
    count: { type: 'string', default: '100' },
    warm: { type: 'string', default: '10' },
  },
})

const count = Math.max(1, Number(args.count))
const warm = Math.max(0, Number(args.warm))

interface BenchRow {
  readonly workload: string
  readonly fastestMs: number
  readonly p10Ms: number
  readonly medianMs: number
  readonly boundFuel: bigint
  readonly runFuel: bigint
  readonly payloadBytes: number
  readonly load: string
}

function measureWorkload(
  workload: string,
  ledger: TestLedger,
  nextPlan: (iteration: number) => IntentPlan,
  commitState = false,
): BenchRow {
  const cpuMs: number[] = []
  let boundFuel = 0n
  let runFuel = 0n
  let payloadBytes = 0
  const loadStart = loadavg()[0] ?? 0

  for (let i = 0; i < warm + count; i++) {
    const plan = nextPlan(i)
    const { transaction, evidence, shown } = ledger.sign(plan)
    const encodedTx = Transaction.encode(transaction)
    const payload = Payload.encode({ pays: null, transaction: encodedTx, evidence })
    const b = boundOf(ledger.rules, payload)

    const t0 = process.cpuUsage()
    const result = ledger.run(transaction, evidence, false, shown)
    const { user, system } = process.cpuUsage(t0)

    if (!result.ok) {
      throw new Error(`${workload} iteration ${i} failed: ${result.code} (${result.stage})`)
    }
    if (commitState) {
      ledger.state = result.state
    }
    if (i >= warm) {
      cpuMs.push((user + system) / 1000)
      boundFuel = b.fuel
      runFuel = result.fuel
      payloadBytes = payload.length
    }
  }

  cpuMs.sort((a, b) => a - b)
  const at = (q: number) => cpuMs[Math.min(cpuMs.length - 1, Math.floor(q * cpuMs.length))]!
  const loadEnd = loadavg()[0] ?? 0

  return {
    workload,
    fastestMs: at(0),
    p10Ms: at(0.1),
    medianMs: at(0.5),
    boundFuel,
    runFuel,
    payloadBytes,
    load: `${loadStart.toFixed(1)}–${loadEnd.toFixed(1)}`,
  }
}

const alice = testSigner('bench-alice')
const bob = testSigner('bench-bob')
const carol = testSigner('bench-carol')
const dan = testSigner('bench-dan')
const A = alice.principalId
const B = bob.principalId
const C = carol.principalId
const D = dan.principalId

const accountProgram = program('account')
const marketProgram = program('market')

const seedLedger = new TestLedger([alice, bob, carol, dan])
const usd = seedLedger.asset(alice, 'usd')
const art = seedLedger.asset(alice, 'art')

const baseLedger = new TestLedger([alice, bob, carol, dan], {
  programs: [accountProgram.bytes, marketProgram.bytes],
  assets: [usd, art],
  accounts: [A, B, C, D].flatMap(owner => [
    { owner, resourceId: usd.resourceId, amount: 100_000_000n },
    { owner, resourceId: art.resourceId, amount: 100_000_000n },
  ]),
})

// 1. Plain transfer
const plainRow = measureWorkload('plain transfer', baseLedger, i =>
  pay({ from: A, to: sha256(utf8(`recipient-${i}`)), resourceId: usd.resourceId, amount: BigInt(i + 1) }),
)

// 2. Multi-row take (4 laid rows taken atomically in a single transaction)
const rowLedger = new TestLedger([alice, bob, carol, dan], {
  assets: [usd, art],
  accounts: [A, B].flatMap(owner => [
    { owner, resourceId: usd.resourceId, amount: 100_000_000n },
    { owner, resourceId: art.resourceId, amount: 100_000_000n },
  ]),
})
const laidRows: Uint8Array[] = []
for (let r = 0; r < 4; r++) {
  const offer = rowLedger.transaction(
    sell({
      from: A,
      sum: { resourceId: art.resourceId, amount: 1_000_000n },
      price: { resourceId: usd.resourceId, amount: 5n },
      per: 1n,
      until: forDays(30),
    }),
  )
  rowLedger.submit(offer)
  laidRows.push(rowId(txId(offer.intent.body), 0))
}
const multiRow = measureWorkload('multi-row take (4 rows)', rowLedger, () => ({
  takes: [
    ...laidRows.map(id => ({ from: { rowId: id, resourceId: art.resourceId }, amount: 2n, to: B, by: B })),
    { from: { owner: B, resourceId: usd.resourceId }, amount: 40n, to: A, by: B },
  ],
}))

// 3. Account contract payment (2-of-3 multisig via account.wasm)
const accountLedger = new TestLedger([alice, bob, carol, dan], {
  programs: [accountProgram.bytes],
  assets: [usd],
  accounts: [{ owner: A, resourceId: usd.resourceId, amount: 100_000_000n }],
})
const [accountThingId] = accountLedger.apply(
  pay({
    from: A,
    to: newAccount(accountProgram.id, rules(group(2, A, B, C))),
    resourceId: usd.resourceId,
    amount: 50_000_000n,
  }),
)
const accountThing: Thing = { thing: accountThingId!, program: accountProgram.id }
const accountRow = measureWorkload('account contract payment', accountLedger, i =>
  pay({
    from: acting(accountThing, { signers: [A, B] }),
    to: D,
    resourceId: usd.resourceId,
    amount: BigInt(i + 1),
  }),
)

// 4. Pool swap (market.wasm constant-product swap, alternating sides to keep reserves balanced)
const poolLedger = new TestLedger([alice, bob, carol, dan], {
  programs: [marketProgram.bytes],
  assets: [usd, art],
  accounts: [A, B].flatMap(owner => [
    { owner, resourceId: usd.resourceId, amount: 100_000_000n },
    { owner, resourceId: art.resourceId, amount: 100_000_000n },
  ]),
})
const [poolThingId] = poolLedger.apply(newPool(marketProgram.id, A))
const poolThing: Thing = { thing: poolThingId!, program: marketProgram.id }
const poolShare = poolLedger.asset(poolThing.thing, 'lp-share')
poolLedger.apply(
  openPool(poolThing, poolShare, A, [
    { resourceId: usd.resourceId, amount: 10_000_000n },
    { resourceId: art.resourceId, amount: 10_000_000n },
  ]),
)
const poolRow = measureWorkload(
  'pool swap',
  poolLedger,
  i => {
    const book = PoolBook.decode(poolLedger.state.said(poolThing.thing, BOOK_KEY)!)
    const side: 0 | 1 = i % 2 === 0 ? 0 : 1
    return trade(poolThing, book, B, side, 10_000n, 1n)
  },
  true,
)

const rows: readonly BenchRow[] = [plainRow, multiRow, accountRow, poolRow]
const cpuModel = cpus()[0]?.model ?? 'unknown CPU'
const fmt = (n: bigint | number) => n.toLocaleString('en-US')

console.log(`## Rust Wasm kernel (${new Date().toISOString().slice(0, 10)})`)
console.log('')
console.log(
  `**Machine:** ${cpuModel} (${availableParallelism()} threads), Node ${process.version}. ${count} runs per row (${warm} warm-up), CPU ms via \`TestLedger\` + \`boundOf\`.`,
)
console.log('')
console.log('| Workload | Fastest | 10th percentile | Median | Bound fuel | Run fuel | Payload | Load |')
console.log('| :-- | --: | --: | --: | --: | --: | --: | --: |')
for (const r of rows) {
  console.log(
    `| ${r.workload} | ${r.fastestMs.toFixed(2)} ms | ${r.p10Ms.toFixed(2)} ms | ${r.medianMs.toFixed(2)} ms | ${fmt(r.boundFuel)} | ${fmt(r.runFuel)} | ${fmt(r.payloadBytes)} B | ${r.load} |`,
  )
}
process.exit(0)
