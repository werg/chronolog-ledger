# @chronolog/ledger

A resource ledger that runs as programs on a [Chronolog](https://www.npmjs.com/package/@chronolog/peer-session) log. It holds money, unique items, permissions and contracts. Every member of the log checks every entry, and the log decides in which order they count and when they are final.

**Not for real money yet.** Until an outside review, use it for tests and for points among people who trust each other.

| Import | For |
|---|---|
| `@chronolog/ledger` | the ledger of a log (`LedgerSession`), types, ids and encodings |
| `@chronolog/ledger/kit` | payments, holds, escrow, treasuries, offers, vaults, and the review of what somebody signs |
| `@chronolog/ledger/page` | the client for a page's own code |
| `@chronolog/ledger/worker` | the ledger in a page's Worker |
| `@chronolog/ledger/approval` | transactions in the approval window (`transactionKind`), for whoever serves one |
| `@chronolog/ledger/node` | replicas without a host, committees, process-result checkers, and the programs as bytes (`loadLedgerPrograms`) |
| `@chronolog/ledger/program` | in-memory `LedgerState`, step `History`/`firstFalseStep` and `boundOf`/`rulesOf` |
| `@chronolog/ledger/rules.wasm`, `book.wasm` | the ledger's rules, as the log binds them, and its money book, which the rules ask |
| `@chronolog/ledger/contracts/*.wasm` | the contracts that the kit has words for. |
| `@chronolog/ledger/tendriller/*` | the browser's part of a verified page on Tendriller (below) |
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

The window shows the transaction from its own bytes, and amounts by the asset's definition, whose hash is its id. It reads nothing from the ledger. What the page calls something stands there as the page's words. Any contract can be asked: the window shows what could leave it, and every value that it is told, with the names that its module gives them, marked as its maker's words. It asks nobody about what it can't show. Whoever serves the window adds it with one line:

```js
import { transactionKind } from '@chronolog/ledger/approval'
serveApprovals({ root, passkey, kinds: [transactionKind({ accounts: [account], terms: [terms] })] })   // the ids of `account.wasm` and `terms.wasm`
```

What none of this covers: money that people pay to the page's own key is the page's to spend. A new device of the page can spend only what somebody passes on to it. And the window says who gets something by their id: compare it with the one they gave you.

## On a verified page

A verified page runs an app that its log took with its proof ([`@chronolog/ui`](https://www.npmjs.com/package/@chronolog/ui)), with money if it has a `currency`. These entries are what Tendriller builds its scripts for such a page from. They import `@chronolog/ui`, an optional peer dependency: install it beside this package, in the version that `package.json` names.

| Import | Runs in | Gives |
|---|---|---|
| `@chronolog/ledger/tendriller/tab` | the page | `showVerified`; `Session`, `UiTheme` |
| `@chronolog/ledger/tendriller/worker` | the page's Worker | `ownedWorld`, `verifiedApp`; `Verified`, `Members`, `Role` |
| `@chronolog/ledger/tendriller/money` | the page's Worker, for a page with a `currency` | `moneyWorld` |
| `@chronolog/ledger/tendriller/owner` | whoever publishes the page | `tell`, `moneySettings`; `UiTheme`, `Told` |
| `@chronolog/ledger/tendriller/approve` | the approval window | nothing: importing it runs the window in the document's `<main>` |

**Serving them.** Each is a module to bundle into your own script; no file of this package is loaded by its address. The page's Worker is your script that imports `worker`, and the window is your document with your script that imports `approve`. Bundle for the browser with `module` and `binaryen` left external. The Worker starts the app in a `data:` Worker and loads it from `blob:` modules of its own, which its content security policy has to allow. The `.wasm` files that Chronolog itself loads are served as for any use of `@chronolog/peer-session`.

**Publishing.** `tell` takes bytes, which whoever publishes reads from the installed packages: `rules.wasm`, `book.wasm` and `contracts/account.wasm` of this one, and the two proof checkers by `checkers()` of `@chronolog/ui/lean`. `moneyWorld` and the window know their programs by their hashes, the window also `contracts/terms.wasm`, so publisher, Worker and window have to be of one version of this package.

## In a test

```js
import { pay } from '@chronolog/ledger/kit'
import { TEST_LEDGER, TestLedger, testSigner } from '@chronolog/ledger/testing'
```

`scripts/package-consumer.ts` in the repository is a whole example; every build of this package runs it.

The ledger uses post-quantum signatures (ML-DSA-65) only. MIT license.
