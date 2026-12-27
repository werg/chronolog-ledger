/**
 * What one transaction costs a replica:
 *
 *   pnpm bench:fold [--accounts 500,20000] [--count 200]
 *
 * `rules` is the ledger's program by itself, on a state in its own memory: what the rules cost, signatures included.
 * `replica` is all a device does for an entry it writes: signing it, running the program over the state it keeps, and storing
 * that. `pay` is a plain payment, each from another account, since how large the parts of the state are that an account lies in is
 * chance. `lock` puts money in escrow: an account begins, whose contract runs. Times are CPU milliseconds of this process; the
 * fastest says most about the code, the median about the machine as well.
 */
import { availableParallelism, cpus, loadavg } from 'node:os'
import { parseArgs } from 'node:util'
import { fromHex, sha256, utf8 } from '@chronolog-ledger/core'
import { asset, keySigner, newOnce, pay, signTransition, type IntentPlan, type LedgerTerms, type Signer } from '@chronolog-ledger/kit'
import { TestLedger } from '@chronolog-ledger/kit/testing'
import { known } from '@chronolog-ledger/ledger-program/world'
import { createLedgerLog, LEDGER_DOMAIN, loadLedgerProgram, openLedger, members } from '@chronolog-ledger/runtime'
import { genesisOf, give, purchase } from '@chronolog-ledger/runtime/testing'
import { createLogIdentity } from '@chronolog/peer-session'

const { values: args } = parseArgs({ options: { accounts: { type: 'string', default: '500,20000' }, count: { type: 'string', default: '200' } } })
const count = Number(args.count), WARM = 10, program = await loadLedgerProgram()
const row = (cells: readonly unknown[]) => { console.log(cells.map((x, i) => i < 2 ? String(x).padEnd(8) : String(x).padStart(9)).join(' ')) }

/** `run` for each of `count` transactions, prepared by `next`. */
async function measure<T>(what: string, how: string, accounts: number, next: (i: number) => T, run: (x: T) => Promise<string> | string) {
  const all = Array.from({ length: count + WARM }, (_, i) => next(i)), ms: number[] = [], load = loadavg()[0]!
  for (const [i, x] of all.entries()) {
    const start = process.cpuUsage(), outcome = await run(x), { user, system } = process.cpuUsage(start)
    if (outcome !== 'accepted') throw new Error(`${what}: ${outcome}`)
    if (i >= WARM) ms.push((user + system) / 1000)
  }
  ms.sort((a, b) => a - b)
  row([what, how, accounts, ...[0, 0.1, 0.5].map(q => ms[Math.floor(q * count)]!.toFixed(1)), `${load.toFixed(0)}-${loadavg()[0]!.toFixed(0)}`])
}

console.log(`${new Date().toISOString().slice(0, 16)}, ${cpus()[0]!.model}, ${availableParallelism()} threads, node ${process.version}. ${count} transactions a row, CPU ms`)
row(['', '', 'accounts', 'fastest', 'p10', 'median', 'load'])
for (const accounts of args.accounts.split(',').map(Number)) {
  const payers = Array.from({ length: Math.min(64, accounts) }, () => keySigner(createLogIdentity())), stranger = (i: number) => sha256(utf8('stranger ' + i))
  const creator = createLogIdentity(), { genesis, entries } = createLedgerLog({ creator, createdAtMs: Date.now() - 10_000, ...members({ one: creator.publicKeyHex }) })
  const ref: LedgerTerms = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN, maxFuel: 800_000n }
  const coin = asset(ref, payers[0]!.principalId, { name: 'bench', supply: 'fixed' }), { resourceId } = coin
  const [buyer, seller] = payers as [Signer, Signer], p = purchase(ref, buyer, seller, { purchases: 2 * (count + WARM), deadlineMs: BigInt(Date.now() + 86_400_000) })
  const start = { programs: p.start.programs, assets: [coin, p.usd], accounts: [...p.start.accounts, ...[...payers.map(s => s.principalId), ...Array.from({ length: accounts - payers.length }, (_, i) => stranger(i))]
    .map(owner => ({ owner, resourceId, amount: 1_000_000n }))] }
  const paid = (i: number): [IntentPlan, Signer[]] => { const by = payers[i % payers.length]!; return [pay({ from: by.principalId, to: stranger(i), resourceId, amount: BigInt(i + 1) }), [by]] }
  const locked = (i: number): [IntentPlan, Signer[]] => [p.lock(sha256(utf8('deal ' + i))), [buyer]]
  // In a log everybody's key comes with them
  for (const { publicKey } of payers) known.add(publicKey)
  const rules = new TestLedger(payers, start, ref), replica = await openLedger({ genesis, identity: creator, content: [program] })
  rules.now = BigInt(Date.now())
  await give(replica, entries)
  await replica.bind(program, genesisOf(start))
  const keys = payers.map(p => p.publicKey)
  let written = 0
  for (const [what, next] of [['pay', paid], ['lock', locked]] as const) {
    await measure(what, 'rules', accounts, i => rules.sign(next(i)[0]), ({ transaction, evidence }) => rules.run(transaction, evidence).code)
    await measure(what, 'replica', accounts, i => { const [plan, by] = next(i); return signTransition(ref, { ...plan, once: { id: newOnce(), ...plan.once } }, by) },
      async t => (await replica.submit(t, { commandId: `t-${written++}`, keys })).outcome)
  }
  await replica.session.close()
}
process.exit(0)
