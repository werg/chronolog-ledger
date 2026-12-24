/** What `scripts/package.ts` runs against the packed archive alone: a payment, a contract, the program a log takes and every entry. */
import { fromHex, LEDGER_DOMAIN, LedgerSession, toHex } from '@chronolog/ledger'
import { ESCROW_RIGHTS, rightKey, byRight, escrow, pay, setAside } from '@chronolog/ledger/kit'
import { admitAs, createLedgerLog, createLogIdentity, loadContract, loadLedgerProgram, openLedger, personal } from '@chronolog/ledger/node'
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

// The same rules on a log, as the program that its members run
const owner = createLogIdentity(), { genesis, entries } = createLedgerLog({ creator: owner, createdAtMs: Date.now(), ...personal(owner.publicKeyHex), initialAuthority: admitAs(createLogIdentity().id, 'writer') })
const replica = await openLedger({ genesis, identity: owner })
await replica.session.ingestPeerEntries('authority', entries.map(e => e.entry), { keys: entries.flatMap(e => e.keys) })
need(await replica.refusal() === 'LEDGER_UNBOUND', 'a log has a ledger that nobody made')
await replica.bind(await loadLedgerProgram())
need(await replica.refusal() === null && toHex((await replica.terms()).logId) === genesis.logId, 'the shipped program does not answer')
need([LedgerSession, ledgerClient, ledgerExtension, setAside, LEDGER_DOMAIN].every(Boolean), 'an entry is empty')
console.log('consumer: a payment, a refused one, an escrow and a ledger on a log ran from the archive')
process.exit(0)
