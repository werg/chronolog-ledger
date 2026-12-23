# @chronolog/ledger

A resource ledger that runs as a program on a [Chronolog](https://www.npmjs.com/package/@chronolog/peer-session) log. It holds money, unique items, permissions and contracts. Every member of the log checks every transaction, and the log decides in which order they count and when they are final.

**Not for real money yet.** Until an outside review, use it for tests and for points among people who trust each other.

| Import | For |
|---|---|
| `@chronolog/ledger` | the ledger of a log (`LedgerSession`), types, ids and encodings |
| `@chronolog/ledger/kit` | payments, holds, escrow, treasuries, offers, vaults, and the review of what somebody signs |
| `@chronolog/ledger/page` | the client for a page's own code |
| `@chronolog/ledger/worker` | the ledger in a page's Worker |
| `@chronolog/ledger/node` | replicas without a host, committees, and the program and interpreter this package ships |
| `@chronolog/ledger/program` | the rules and the tables, for whoever reads or proves a state |
| `@chronolog/ledger/testing` | ledgers in memory, for tests |

All but `/node` run in a browser.

## On a page

The ledger is a domain of the page's own log. `@chronolog/ledger/worker` answers for it in the page's Worker, where the device's key stays, and `@chronolog/ledger/page` is what the page's code calls. The page never holds the key: it proposes, the person sees the review, and only then the Worker signs.

```js
import { ledgerClient, pay } from '@chronolog/ledger/page'
const ledger = ledgerClient(session)            // the page's connection to its Worker
const { ref, me } = await ledger.status()
await ledger.send(pay({ from: me.principalId, to, resourceId, amount: 30n }), review => askThePerson(review))
```

## In a test

```js
import { pay } from '@chronolog/ledger/kit'
import { purchase, TEST_LEDGER, TestLedger, testSigner } from '@chronolog/ledger/testing'
```

`scripts/package-consumer.ts` in the repository is a whole example; every build of this package runs it.

The ledger uses post-quantum signatures (ML-DSA-65) only. MIT license.
