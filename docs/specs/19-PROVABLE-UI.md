# 19 · Provable interfaces over the ledger

Status: built, but for §7. The apps are in [`formal/pay`](../../formal/pay/README.md).

How an app is written in Lean, how the page looks at what somebody saw, how a log or a device takes an app only with its proof, and what all that trusts, is Chronolog's: the package `@chronolog/ui`, with its guide [`PROVABLE_APPS.md`](https://github.com/werg/chronolog/blob/main/docs/PROVABLE_APPS.md). This spec has what is the ledger's.

## 1. What it is for

Whoever pays reads a sentence and presses a button. What reaches the ledger is a signature over the bytes of an intent. In between lie the app, the page, the Guard and the kit. This spec closes that way: **what somebody pressed is what their money does,** whoever wrote the app.

| Step | What holds it |
|---|---|
| The words on the button are the ledger's, not the app's | `means` of `Pay`, `Account`, `Wallet`, `Pool`, `Shared`, `AgentControl`, filled in by the page |
| The same words are the same bytes | `same_effect`, proved for each. No spec is made without it |
| Just these words stood where somebody acted | the Guard of `@chronolog/ui` |
| The key signs just those bytes | `Signed`: the Guard signs nothing else |
| Those bytes do on the ledger what the words said | `from_press_to_ledger` (`OnLedger.lean`), over the model of the ledger, for any app and any history |
| The approval window and the wallet say the same of them | one `reviewIntent` (`packages/kit/src/review.ts`), held to the Lean review by `review-parity` |

## 2. The owner's words over a ledger

- **What a command relied on is in it.** A payment names the program and the resource, a pool action the state that somebody saw, a task its terms. If that has changed by the time the entry counts, the ledger refuses it.
- **Everything that binds somebody for longer, or gives a program room, stands on the Guard's own sheet** with all its terms: money set aside with how it may leave, limits, pools, votes. An everyday payment is one button with the amount and the name on it.
- **A name says who gave it**: the page's directory, the asset's issuer, or the person themselves. Two assets of one name are told apart by their issuer.
- **Two commands with the same words differ only in `once`**, which nobody has to read.
- **A person's proposal is written anew by whoever agrees** (`Shared`): their own app makes the sheet from the payment, never from the proposer's text.

## 3. Money on a page

- **The money is a passkey's.** Each transaction is shown and signed in the approval window, which has an origin of its own that no page can reach.
- **Up to so much a day, a device pays alone** (`Pocket`), out of an account of the passkey's (`account.wasm`) by a right in it. `device_reaches`: its key signs nothing else. `never_more_in_a_period`: the account's program lets no more go in a day, whatever is signed.
- **Where that account lies follows from the passkey and the log** (`purseOf` in `packages/page/src/app.ts`, `purseId` in `Pocket.lean`). It is an `account` whose only member is the passkey, begun with salt = SHA-256("chronolog-ledger/purse" ‖ logId ‖ key) and nothing else in it. So nothing is searched for, and nobody else can have written into it. Money can wait there before it begins ([03 §1.2](03-RESOURCES-AND-AUTHORITY.md)).
- **The owner begins the ledger on a sheet** (`Begin`), and people say at which key they are paid (`People`). What the owner does to the page itself is in `Keeper`.

## 4. One meaning everywhere

- **What a signature speaks for** ([Spec 18 §6](18-END-TO-END.md)): an ask can name the signers who speak to it (`forSigners`) and the most that it may give (`maxGives`). The kernel holds the program to both.
- **One review.** `reviewIntent` is called by the approval window, the wallet and the page on the very intent that is signed. It alone also reads what accounts are asked.
- **From the press to the ledger, proved,** for payments with bare keys, accounts, rows that are offered or set aside, pools, shared accounts and an agent's purse. What leaves somebody's balance over any history is what they pressed, and no more.

## 5. What these apps prove over whole histories

| Law | Where |
|---|---|
| Nothing goes out by itself, and links and pictures give nothing away | every app (`keeps`) |
| A balance or payment that isn't final says so (`TruthfulFinality`) | `Finality.lean`, for each app over a ledger |
| A dispute is seen on every screen (`LoudDispute`), nothing goes out while it lasts (`HaltedOnDispute`), and what takes money back or stops somebody stays open | the same |
| Rules of the ledger that wait to take effect are seen (`LoudChange`, [Spec 12 §4](12-CHANGING-THE-PROGRAM.md)) | the same |
| Whoever has a share in a pool can always leave (`always_can_leave`), also on the display without any library | `Pool.lean`, `packages/page/test/fallback.ts` |
| Whoever agreed to a payment can take that back while it waits (`word_comes_back`) | `Shared.lean` |

What is provisional is shown at once and quietly. Only a dispute, a payment that came back and a change of the rules are loud.

## 6. The purse of an agent: `AgentControl.lean`

What an agent has, what it may pay and what it spent, for whoever owns its purse ([Spec 22](22-AGENT-ECONOMY.md)). Its commands are the exact bytes of `packages/kit/src/agent.ts`, held against the kit in `packages/page/src/app.test.ts` on a real ledger.

| Command | On the ledger | In a dispute |
|---|---|---|
| Put money in | `fund`. Everybody can | halted |
| Set limits: for each payment, and for each period | `amend`. The owner; the other limits stay | halted |
| Let agent go on | `setFrozen { false }`. The owner | halted |
| Pause agent | `setFrozen { true }`. The owner | open |
| Stop agent | `killSwitch`, to the owner; `setFrozen { true }` where nothing can come back | open |

Proved, beside what §5 lists:

- `no_hidden_terms`: whatever gives the agent money or room stands on a sheet with every limit that then holds.
- `always_can_stop`: on every screen the owner can stop it, also in a dispute, with an empty purse and while another command is on its way. `anti_dark_pattern`: so also on every screen that offers to give it more room.
- `from_press_to_ledger`: what leaves the owner's own balance is at most what they put in, over any history.

An owner can hold any app for this purse to `always_can_stop`, whoever or whatever wrote it: `pnpm ui spec AgentControl always_can_stop` makes the spec, and their device asks for it beside the log's.

## 7. What comes next

1. **A deal over two ledgers as one act on the screen** ([Spec 21 §5](21-ON-LOG-PLATFORM.md)). An app over any number of ledgers there is (`Wallet`).
2. **The rest of `reviewIntent` proved over its own TypeScript.** What an approval adds up is (`packages/kit/src/sums.ts`): for each asset what comes less what leaves over all lines of it (`net`), and that no asset is left out or there twice (`assetsOf`). Which lines an intent has, and whose they are, is held to Lean's by tests.

## 8. What no page can promise

What another person's device signs without any page. For their entries the ledger's kernel holds, not an app's laws. What is trusted for the words is in Chronolog's guide, and beside that: `reviewIntent`, and the model of the ledger in Lean, which the kernel in Rust is compared with ([Spec 11](11-BATCH-PROGRAMS.md)).
