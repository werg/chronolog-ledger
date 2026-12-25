# @chronolog/ledger

A resource ledger that runs as a program on a [Chronolog](https://www.npmjs.com/package/@chronolog/peer-session) log. It holds money, unique items, permissions and contracts. Every member of the log checks every transaction, and the log decides in which order they count and when they are final.

**Not for real money yet.** Until an outside review, use it for tests and for points among people who trust each other.

| Import | For |
|---|---|
| `@chronolog/ledger` | the ledger of a log (`LedgerSession`), types, ids and encodings |
| `@chronolog/ledger/kit` | payments, holds, escrow, treasuries, offers, vaults, and the review of what somebody signs |
| `@chronolog/ledger/page` | the client for a page's own code |
| `@chronolog/ledger/worker` | the ledger in a page's Worker |
| `@chronolog/ledger/approval` | transactions in the approval window (`transactionKind`), for whoever serves one |
| `@chronolog/ledger/node` | replicas without a host, committees, process-result checkers, and the program as bytes (`loadLedgerProgram`) |
| `@chronolog/ledger/program` | in-memory `LedgerState`, step `History`/`firstFalseStep` and `boundOf`/`rulesOf` |
| `@chronolog/ledger/ledger.wasm` | the ledger's program, as the log binds it |
| `@chronolog/ledger/contracts/*.wasm` | the contracts that the kit has words for. `fund.wasm` is only the fund's own part: it runs once a proved strategy is joined with it |
| `@chronolog/ledger/testing` | ledgers in memory, for tests |

`/node`, `/program` and `/testing` need Node. The others run in a browser too.

## On a page

The ledger is a domain of the page's own log. `@chronolog/ledger/worker` answers for it in the page's Worker, where the device's key stays, and `@chronolog/ledger/page` is what the page's code calls. The page's code proposes, the person sees the review, and only then the Worker signs.

```js
import { ledgerClient, pay } from '@chronolog/ledger/page'
const ledger = ledgerClient(session)            // the page's connection to its Worker
const { ref, me } = await ledger.status()
await ledger.send(pay({ from: me.principalId, to, resourceId, amount: 30n }), review => askThePerson(review))
```

**What this review is worth.** It protects a person from mistakes, not from the page. Worker and page have one origin, so a page whose author means harm can approve what it proposed. So let the page's key own nothing. The money lies in an account that a passkey of the person decides about, and the page's key gets a right there with a limit. The ledger counts every use against it, on whichever device.

**What is above that limit** the person signs in the approval window, on another origin that no page can reach:

```js
import { openApproval } from '@chronolog/peer-session/approval'

button.onclick = async () => {
  const window = openApproval({ url: 'https://approve.example/' })   // in the click itself
  const { id } = await ledger.propose(plan)
  await ledger.approveIn(window, id, passkey)                        // the principal of the key that `window.key(creator)` gave
}
```

The window shows the transaction from its own bytes: amounts by the asset's definition, whose hash is its id, and rows by the word of the ledger's signers. What the page calls something stands there as the page's words. It asks nobody about what it can't explain. Whoever serves the window adds it with one line:

```js
import { transactionKind } from '@chronolog/ledger/approval'
serveApprovals({ root, passkey, kinds: [transactionKind([accountProgram])] })   // the id of `account.wasm`
```

What none of this covers: money that people pay to the page's own key is the page's to spend. A new device of the page can spend only what somebody passes on to it. And the window says who gets something by their id: compare it with the one they gave you.

## In a test

```js
import { pay } from '@chronolog/ledger/kit'
import { purchase, TEST_LEDGER, TestLedger, testSigner } from '@chronolog/ledger/testing'
```

`scripts/package-consumer.ts` in the repository is a whole example; every build of this package runs it.

The ledger uses post-quantum signatures (ML-DSA-65) only. MIT license.
