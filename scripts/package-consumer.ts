/** What `scripts/package.ts` runs against the packed archive alone: a payment, a contract, the programs a log takes and every entry. */
import { readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { checkers } from '@chronolog/ui/lean'
import { contentRef, encodeBalance, fromHex, LEDGER_DOMAIN, LedgerSession, rulesConfig, toHex } from '@chronolog/ledger'
import { ESCROW_RIGHTS, accountHasLaw, byRight, escrow, pay, provedRunStatement, rattleLawToSpec, rightKey, terms, zkRunPlace } from '@chronolog/ledger/kit'
import { LawCheckerRunner, lawFromRattle } from '@chronolog/ledger/laws'
import { PROVED_RUN_OPEN, proveWasiRun, proveWasmNative, provedRun, verifyProvedRuns } from '@chronolog/ledger/proofs'
import { admitAs, checkProcessResult, checkProvedRun, createLedgerLog, createLogIdentity, LedgerState as NodeLedgerState, loadContract, loadLedgerPrograms, openLedger, members, ResultChecker, ZkProofChecker } from '@chronolog/ledger/node'
import {
  balanceKey, boundOf, firstFalseStep, History, isSo, LedgerState, markKey, rulesOf, stateKey, stepLeaf, topic,
  type Entered, type HeldStep, type Outcome, type Row, type RowKey,
} from '@chronolog/ledger/program'
import { ledgerClient } from '@chronolog/ledger/page'
import { ledgerExtension } from '@chronolog/ledger/worker'
import { TEST_LEDGER, TestLedger, testSigner } from '@chronolog/ledger/testing'
import { showVerified, type Session, type UiTheme } from '@chronolog/ledger/tendriller/tab'
import { ownedWorld, verifiedApp, type Members, type Role, type Verified } from '@chronolog/ledger/tendriller/worker'
import { moneyWorld } from '@chronolog/ledger/tendriller/money'
import { moneySettings, tell, type UiTheme as Theme } from '@chronolog/ledger/tendriller/owner'
// It runs in the document that loads it, so here it is only looked at
import type {} from '@chronolog/ledger/tendriller/approve'

const need = (ok: unknown, what: string) => { if (!ok) throw new Error('consumer: ' + what) }
const [alice, bob] = [testSigner('alice'), testSigner('bob')], { id: account } = loadContract('account')
const usd = new TestLedger([alice, bob]).asset(alice, 'usd'), ledger = new TestLedger([alice, bob], { assets: [usd], accounts: [{ owner: alice.principalId, resourceId: usd.resourceId, amount: 10n }] }, TEST_LEDGER), send = (amount: bigint) => pay({ from: alice.principalId, to: bob.principalId, resourceId: usd.resourceId, amount })
ledger.apply(send(3n))
need(ledger.outcome(send(8n)) === 'deal:too_little', 'an account pays what it does not have')
need(ledger.balance(bob, usd) === 3n, 'a payment changed nothing')
// A contract
const price = { resourceId: usd.resourceId, amount: 5n }, [locked] = ledger.apply(escrow(account, alice.principalId, { buyer: alice.principalId, seller: bob.principalId, ...price, deadlineMs: 1_000_000n, document: fromHex('ab'.repeat(32)) })) as [Uint8Array]
ledger.apply(pay({ from: byRight({ at: locked, program: account }, { signers: [alice.principalId] }, usd.resourceId, ESCROW_RIGHTS.release), to: bob.principalId, ...price }))
need(ledger.state.said(locked, rightKey(ESCROW_RIGHTS.release)), 'the escrow says nothing')
need(ledger.balance(bob, usd) === 8n, 'the escrow did not pay the seller')
// @ts-expect-error the types must be the real ones and not `any`
const wrong: number = locked
void wrong

// Public `@chronolog/ledger/program` (and `/node` re-export): LedgerState, boundOf, rulesOf
const key: RowKey = balanceKey(alice.principalId, usd.resourceId)
const initialRow: Row = [...key, encodeBalance(42n)]
const programs = await loadLedgerPrograms(), directRules = rulesOf(TEST_LEDGER, rulesConfig({ book: contentRef(programs.book), maxFuel: 800_000n }))
const directState = LedgerState.from(directRules, [initialRow])
need(directState.balance(alice.principalId, usd.resourceId) === 42n, 'LedgerState.from did not hold balance')
need(NodeLedgerState === LedgerState, '/node must re-export LedgerState')
const directBound = boundOf(directRules, ledger.sign(send(1n)).payload)
need(directBound.fuel > 0n, 'boundOf did not return positive fuel')
type _CheckProgramTypes = [Entered, HeldStep, Outcome]
const _checkTypes: _CheckProgramTypes | null = null
void _checkTypes

// The same rules on a log, as the programs that its members run
const owner = createLogIdentity(), { genesis, entries } = createLedgerLog({ creator: owner, createdAtMs: Date.now(), ...members({ one: owner.publicKeyHex }), initialAuthority: admitAs(createLogIdentity().id, 'writer') })
const replica = await openLedger({ genesis, identity: owner })
await replica.session.ingestPeerEntries('authority', entries.map(e => e.entry), { keys: entries.flatMap(e => e.keys) })
need(await replica.refusal() === 'LEDGER_UNBOUND', 'a log has a ledger that nobody made')
await replica.bind(programs)
need(await replica.refusal() === null && toHex((await replica.terms()).logId) === genesis.logId, 'the shipped programs do not answer')
need([
  LedgerSession, ledgerClient, ledgerExtension, terms.setAside, LEDGER_DOMAIN,
  checkProcessResult, ResultChecker, checkProvedRun, ZkProofChecker,
  provedRun, proveWasiRun, proveWasmNative, verifyProvedRuns, PROVED_RUN_OPEN, zkRunPlace, provedRunStatement,
  LawCheckerRunner, lawFromRattle, rattleLawToSpec, accountHasLaw,
  markKey, stateKey, topic, isSo, History, firstFalseStep, stepLeaf,
].every(Boolean), 'an entry is empty')
// A verified page: what its publisher puts on the log, of the files that are shipped, is what its Worker asks for
const role: Role = 'writer', verified: Verified = { module: 'Money', topic: 'money', releases: 'app', currency: 'points' }
const nobody: Members = { people: () => [{ who: 'bea', name: 'Bea', role }], remove: async () => undefined, setRole: async () => undefined, invitations: () => [], invite: async () => ({ id: '1', link: '' }), withdraw: async () => undefined }
const fileOf = (specifier: string) => new Uint8Array(readFileSync(fileURLToPath(import.meta.resolve(specifier))))
const told = await tell(verified, {
  rules: 'export default {}', spec: new Uint8Array([1]), release: new Uint8Array([2]), ...await checkers(),
  ledger: { rules: fileOf('@chronolog/ledger/rules.wasm'), book: fileOf('@chronolog/ledger/book.wasm'), accounts: fileOf('@chronolog/ledger/contracts/account.wasm') },
})
const asked = new TextDecoder().decode(fileOf('@chronolog/ledger/tendriller/money'))
for (const specifier of ['verified/ledger', 'verified/book', 'verified/accounts']) need(asked.includes(told.bind.packages.find(p => p.specifier === specifier)!.ref), `moneyWorld does not ask for ${specifier} as tell puts it on the log`)
need(moneySettings(members({ one: owner.publicKeyHex }).finality)[LEDGER_DOMAIN], 'a log with money sets nothing for its ledger')
need([showVerified, ownedWorld(verified, nobody), verifiedApp, moneyWorld({ ...verified, currency: 'points' }, nobody)].every(Boolean), 'an entry for a page is empty')
type _CheckPageTypes = [Session, UiTheme, Theme]
const _checkPageTypes: _CheckPageTypes | null = null
void _checkPageTypes

console.log('consumer: a payment, a refused one, an escrow, /program exports and a ledger on a log ran from the archive')
