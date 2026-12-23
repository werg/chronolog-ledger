/** What `scripts/package.ts` runs against the packed archive alone: a payment, a contract, the program a log takes and every entry. */
import { fromHex, LEDGER_DOMAIN, LedgerSession, toHex, type VersionedObject } from '@chronolog/ledger'
import { hold, pay } from '@chronolog/ledger/kit'
import { admitAs, createLedgerLog, createLogIdentity, loadLedgerProgram, openLedger, personal } from '@chronolog/ledger/node'
import { ledgerClient } from '@chronolog/ledger/page'
import { KIT_PROGRAMS, ledgerExtension } from '@chronolog/ledger/worker'
import { purchase, TEST_LEDGER, TestLedger, testSigner } from '@chronolog/ledger/testing'

const need = (ok: unknown, what: string) => { if (!ok) throw new Error('consumer: ' + what) }
const [alice, bob] = [testSigner('alice'), testSigner('bob')], trade = purchase(TEST_LEDGER, alice, bob, { amount: 5n, purchases: 2, deadlineMs: 1_000_000n }), { usd } = trade
const ledger = new TestLedger([alice, bob], trade.start), send = (amount: bigint) => pay({ from: alice.principalId, to: bob.principalId, resourceId: usd.resourceId, amount })
ledger.apply(send(3n))
need(ledger.outcome(send(8n)) === 'row:too_little', 'an account pays what it does not have')
need(ledger.balance(bob, usd) === 3n, 'a payment changed nothing')
// A contract
const deal = trade.agree(fromHex('ab'.repeat(32))), [locked] = ledger.apply(trade.lock(deal)) as [VersionedObject]
ledger.apply(trade.settle(locked, deal, 'Release'))
need(ledger.balance(bob, usd) === 8n, 'the escrow did not pay the seller')
// @ts-expect-error the types must be the real ones and not `any`
const wrong: number = locked.objectId
void wrong

// The same rules on a log, as the program that its members run
const owner = createLogIdentity(), { genesis, facts } = createLedgerLog({ creator: owner, createdAtMs: Date.now(), ...personal(owner.publicKeyHex), initialAuthority: admitAs(createLogIdentity().publicKeyHex, 'writer') })
const replica = await openLedger({ genesis, identity: owner })
await replica.session.ingestPeerFacts('authority', facts)
need(await replica.refusal() === 'LEDGER_UNBOUND', 'a log has a ledger that nobody made')
await replica.bind(await loadLedgerProgram())
need(await replica.refusal() === null && toHex((await replica.terms()).logId) === genesis.logId, 'the shipped program does not answer')
need([LedgerSession, ledgerClient, ledgerExtension, KIT_PROGRAMS.length, hold, LEDGER_DOMAIN].every(Boolean), 'an entry is empty')
console.log('consumer: a payment, a refused one, an escrow and a ledger on a log ran from the archive')
process.exit(0)
