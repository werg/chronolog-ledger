/** What `scripts/package.ts` runs against the packed archive alone: a payment, a contract, the program a log takes and every entry. */
import { encodeBalance, fromHex, LEDGER_DOMAIN, ledgerConfig, LedgerSession, Payload, toHex, Transaction } from '@chronolog/ledger'
import { computeWorkFee, ESCROW_RIGHTS, estimateFeeWithAllowance, rightKey, byRight, escrow, pay, setAside, spendAllowance } from '@chronolog/ledger/kit'
import { admitAs, checkProcessResult, createLedgerLog, createLogIdentity, LedgerState as NodeLedgerState, loadContract, loadLedgerProgram, openLedger, personal, ResultChecker } from '@chronolog/ledger/node'
import {
  balanceKey, boundOf, enter, entered, firstFalseStep, History, inspectRattleAnswersModule, isSo, LedgerState, markKey, rowKey, rulesOf, runRattleAnswers, stateKey, stepEntered, stepLeaf, topic,
  type Entered, type HeldStep, type Outcome, type RattleAnswersModule, type Row, type RowKey, type ShownFinding,
} from '@chronolog/ledger/program'
import { ledgerClient } from '@chronolog/ledger/page'
import { ledgerExtension } from '@chronolog/ledger/worker'
import { TEST_LEDGER, TestLedger, testSigner } from '@chronolog/ledger/testing'

const need = (ok: unknown, what: string) => { if (!ok) throw new Error('consumer: ' + what) }
const [alice, bob] = [testSigner('alice'), testSigner('bob')], { id: account, bytes } = loadContract('account')
const usd = new TestLedger([alice, bob]).asset(alice, 'usd'), ledger = new TestLedger([alice, bob], { programs: [bytes], assets: [usd], accounts: [{ owner: alice.principalId, resourceId: usd.resourceId, amount: 10n }] }, TEST_LEDGER), send = (amount: bigint) => pay({ from: alice.principalId, to: bob.principalId, resourceId: usd.resourceId, amount })
ledger.apply(send(3n))
need(ledger.outcome(send(8n)) === 'row:too_little', 'an account pays what it does not have')
need(ledger.balance(bob, usd) === 3n, 'a payment changed nothing')
// A contract
const price = { resourceId: usd.resourceId, amount: 5n }, [locked] = ledger.apply(escrow(account, alice.principalId, { buyer: alice.principalId, seller: bob.principalId, ...price, deadlineMs: 1_000_000n, document: fromHex('ab'.repeat(32)) })) as [Uint8Array]
ledger.apply(pay({ from: byRight({ thing: locked, program: account }, { signers: [alice.principalId] }, usd.resourceId, [ESCROW_RIGHTS.release]), to: bob.principalId, ...price }))
need(ledger.state.said(locked, rightKey(ESCROW_RIGHTS.release)), 'the escrow says nothing')
need(ledger.balance(bob, usd) === 8n, 'the escrow did not pay the seller')
// @ts-expect-error the types must be the real ones and not `any`
const wrong: number = locked
void wrong

// Public `@chronolog/ledger/program` (and `/node` re-export): LedgerState, boundOf, rulesOf, Rattle answers ABI
const key: RowKey = balanceKey(alice.principalId, usd.resourceId)
const initialRow: Row = [...key, encodeBalance(42n)]
const directState = LedgerState.from([initialRow])
need(directState.balance(alice.principalId, usd.resourceId) === 42n, 'LedgerState.from did not hold balance')
need(NodeLedgerState === LedgerState, '/node must re-export LedgerState')
const directRules = rulesOf(TEST_LEDGER, ledgerConfig({ maxFuel: 10_000_000n, programs: 'open', checkable: null }))
const sampleTx = ledger.transaction(send(1n))
const directBound = boundOf(directRules, Payload.encode({ transaction: Transaction.encode(sampleTx), evidence: [] }))
need(directBound.fuel > 0n && directBound.room > 0n, 'boundOf did not return positive fuel and room')
// Minimal empty WASM module is rejected by inspectRattleAnswersModule (lacks host.m + f<N>)
const emptyWasm = new WebAssembly.Module(Uint8Array.of(0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00))
need(inspectRattleAnswersModule(emptyWasm) === null, 'empty wasm should not pass Rattle inspection')
// Kit allowance / fee preview helpers
const preview = estimateFeeWithAllowance({ row: null, atMs: 1_000_000n, units: 10_000n, windowMs: 60_000n, most: 4_000n, pricePerMillion: 1_000n })
need(preview !== null && preview.spent.free === 4_000n && preview.chargeableUnits === 6_000n && preview.fee === 6n, 'allowance preview mismatch')
type _CheckProgramTypes = [Entered, HeldStep, Outcome, RattleAnswersModule, ShownFinding]
const _checkTypes: _CheckProgramTypes | null = null
void _checkTypes

// The same rules on a log, as the program that its members run
const owner = createLogIdentity(), { genesis, entries } = createLedgerLog({ creator: owner, createdAtMs: Date.now(), ...personal(owner.publicKeyHex), initialAuthority: admitAs(createLogIdentity().id, 'writer') })
const replica = await openLedger({ genesis, identity: owner })
await replica.session.ingestPeerEntries('authority', entries.map(e => e.entry), { keys: entries.flatMap(e => e.keys) })
need(await replica.refusal() === 'LEDGER_UNBOUND', 'a log has a ledger that nobody made')
await replica.bind(await loadLedgerProgram())
need(await replica.refusal() === null && toHex((await replica.terms()).logId) === genesis.logId, 'the shipped program does not answer')
need([
  LedgerSession, ledgerClient, ledgerExtension, setAside, LEDGER_DOMAIN,
  checkProcessResult, ResultChecker, spendAllowance, computeWorkFee,
  rowKey, markKey, stateKey, topic, isSo, History, firstFalseStep, enter, entered, stepEntered, stepLeaf, runRattleAnswers,
].every(Boolean), 'an entry is empty')
console.log('consumer: a payment, a refused one, an escrow, /program exports, allowance preview and a ledger on a log ran from the archive')
