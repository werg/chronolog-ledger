/** What `scripts/package.ts` runs against the packed archive alone: a payment, a contract, the shipped content and every entry. */
import { fromHex, LEDGER_DOMAIN, LedgerSession, toHex, type VersionedObject } from '@chronolog/ledger'
import { credit, hold, pay } from '@chronolog/ledger/kit'
import { loadLedgerContent } from '@chronolog/ledger/node'
import { ledgerClient } from '@chronolog/ledger/page'
import { ledgerStateRoot } from '@chronolog/ledger/program'
import { KIT_PROGRAMS, ledgerExtension } from '@chronolog/ledger/worker'
import { purchase, TEST_LEDGER, TestLedger, testSigner } from '@chronolog/ledger/testing'

const need = (ok: unknown, what: string) => { if (!ok) throw new Error('consumer: ' + what) }
const [alice, bob] = [testSigner('alice'), testSigner('bob')], trade = purchase(TEST_LEDGER, alice, bob, { coins: 1, deadlineMs: 1_000_000n }), usd = trade.usd.resourceId
const ledger = new TestLedger([alice, bob], { ...trade.genesis, accounts: [{ principalId: alice.principalId, resourceId: usd, amount: 10n }] })
const before = toHex(ledgerStateRoot(ledger.state))
ledger.apply(pay({ from: alice.principalId, to: bob.principalId, resourceId: usd, amount: 3n }))
need(ledger.outcome(pay({ from: alice.principalId, to: bob.principalId, resourceId: usd, amount: 8n })) === 'account:insufficient', 'an account pays what it does not have')
need(toHex(ledgerStateRoot(ledger.state)) !== before, 'a payment changed nothing')
// A contract, which the reference evaluator runs
const deal = trade.agree(fromHex('ab'.repeat(32))), [locked] = ledger.apply(trade.lock(trade.coins[0]!, deal)) as [VersionedObject]
const [paid] = ledger.apply(trade.settle(locked, deal, 'Release')) as [VersionedObject]
need(paid.ownership.kind === 'ownedByPrincipal' && toHex(paid.ownership.principalId) === toHex(bob.principalId), 'the escrow did not pay the seller')
// @ts-expect-error the types must be the real ones and not `any`
const wrong: number = paid.objectId
void wrong

const content = await loadLedgerContent()
need(content.interpreter.length > 0 && new TextDecoder().decode(content.program).includes('chronolog:wasm'), 'the program or the interpreter is missing')
need([LedgerSession, ledgerClient, ledgerExtension, KIT_PROGRAMS.length, credit, hold, LEDGER_DOMAIN].every(Boolean), 'an entry is empty')
console.log('consumer: a payment, a refused one and an escrow ran from the archive')
