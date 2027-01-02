# 19 · Provable interfaces over the ledger

Status: built (including §7). The apps are in [`formal/pay`](../../formal/pay/README.md).

How an app is written in Lean, how the page looks at what somebody saw, how a log or a device takes an app only with its proof, and what all that trusts, is Chronolog's: the package `@chronolog/ui`, with its guide [`PROVABLE_APPS.md`](https://github.com/werg/chronolog/blob/main/docs/PROVABLE_APPS.md). This spec has what is the ledger's.

## 1. What it is for

Whoever pays reads a sentence and presses a button. What reaches the ledger is a signature over the bytes of an intent. In between lie the app, the page, the Guard and the kit. This spec closes that way: **what somebody pressed is what their money does,** whoever wrote the app.

| Step | What holds it |
|---|---|
| The words on the button are the ledger's, not the app's | `means` of `Pay`, `Account`, `Wallet`, `Pool`, `Shared`, `AgentControl`, `CrossLedger`, filled in by the page |
| The same words are the same bytes | `same_effect`, proved for each. No spec is made without it |
| Just these words stood where somebody acted | the Guard of `@chronolog/ui`, whose decision is `guard.wasm`, proved over its bytes. It can work out each command a second time without the shortcuts for texts and lists, which no page asks for yet ([18 §4](18-END-TO-END.md)) |
| The key signs just those bytes | `Signed`: the Guard signs nothing else |
| Those bytes do on the ledger what the words said | `from_press_to_ledger` and `from_press_to_ledger_capped` (`OnLedger.lean`, removing `Obeys` via `Window.took_bounded_by_maxGives`), over the model of the ledger, for any app and any history |
| The approval window and the wallet say the same of them | one `reviewIntent` (`packages/kit/src/review.ts`), with `sums.ts` and `review-core.ts` proved over their TypeScript (LemmaScript and Dafny) and `review-parity` holding it to the Lean review. Before the window asks, `review-gate.ts` goes over the deal once more by itself and holds it against what stands on the screen; `review-guard.wasm`, proved over its bytes, decides |
| What is proved and what is left to trust is worked out from what runs | `packages/page/src/attestation.ts`, shown in the approval window and below each app over a ledger (`World.proofs`). Its test holds each theorem named there against its proof |

## 2. The owner's words over a ledger

- **What a command relied on is in it.** A payment names the program and the resource, a pool action the state that somebody saw, a task its terms. If that has changed by the time the entry counts, the ledger refuses it.
- **Everything that binds somebody for longer, or gives a program room, stands on the Guard's own sheet** with all its terms: money set aside with how it may leave, limits, pools, votes. An everyday payment is one button with the amount and the name on it.
- **A name says who gave it**: the page's directory, the asset's issuer, or the person themselves. Two assets of one name are told apart by their issuer.
- **Two commands with the same words differ only in `once`**, which nobody has to read.
- **Nobody has to guess why something can't be sent.** Beside each button that `means` refuses stands the owner's reason (`World.why`): "You have 50.00 points", "You agreed to it already", "You can have it back after 2027-02-01". `explained`, proved for every app here, says that there always is one. An app leaves the button there and says no more of it itself.
- **An amount is never read as another one than was meant.** One or two digits after a single comma are what stands after the point. Whatever could be the mark between thousands ("1,500", "1.500,00") is refused, and the field says so (`typed_comma`, `unread_said` in `UiKit.lean`).
- **A person's proposal is written anew by whoever agrees** (`Shared`): their own app makes the sheet from the payment, never from the proposer's text.

## 3. Money on a page

- **What somebody has lies in their account** (`Person.lean`, `personOf` in the kit): an `account` whose only member is their key, begun with nothing else in it, under a salt of zeros. So its id follows from the key and the program. Nothing is searched for, nobody else can have written into it, and money goes there before it has begun ([03 §1.2](03-RESOURCES-AND-AUTHORITY.md)). The first entry that asks it brings what begins it. A second one that was signed before and still brings it is refused (`program:begun`), since nothing begins twice.
- **The money is a passkey's.** Each transaction is shown and signed in the approval window, which has an origin of its own that no page can reach, and which is told the program of people's accounts by its id.
- **An allowance is a right in the account.** The money stays where it is. Whoever may take it does so until the right is over or ended, and ending it moves nothing. What is offered for a price is put away, in an account under `terms`.
- **Up to so much a day, a device pays alone** (`Pocket`), by a right in the account: so much a day, so much in all, for some days, and nothing it takes counts as a price. `device_reaches`: its key signs nothing else. `never_more_in_a_period`: the account's program lets no more go in a day, whatever is signed.
- **The owner begins the ledger on a sheet** (`Begin`), and people say at which key they are paid (`People`). What the owner does to the page itself is in `Keeper`.

## 4. One meaning everywhere

- **What a signature speaks for** ([Spec 18 §6](18-END-TO-END.md)): an ask can name the signers who speak to it (`forSigners`) and the most that it may give (`maxGives`). The kernel holds the program to both.
- **One review.** `reviewIntent` is called by the approval window, the wallet and the page on the very intent that is signed. It alone also reads what accounts are asked.
- **From the press to the ledger, proved,** for payments, offers, allowances, pools, shared accounts, an agent's purse, and cross-ledger deals (`from_press_to_ledger` and `from_press_to_ledger_capped`). `from_press_to_ledger_capped` drops the `Obeys` assumption about `account.wasm` altogether by relying on the book's kernel-enforced `maxGives` cap (`Window.took_bounded_by_maxGives`, populated by `Person.ask` and `kit`); independently, `crates/contracts/rights` proves `account`'s wish-dispatch core over the Aeneas-translated Rust (`act_obeys_wish`, `only_act_or_take_emits_gives`, `helpers_cannot_spend_or_agree_deal`, `change_respects_timelock`). Only `OnlyMade` (their key signs what the Guard hands it and nothing else) remains as an external signing condition.

## 5. What these apps prove over whole histories

| Law | Where |
|---|---|
| Nothing goes out by itself, and links and pictures give nothing away | every app (`keeps`) |
| A balance or payment that isn't final says so (`TruthfulFinality`) | `Finality.lean`, for each app over a ledger |
| A dispute is seen on every screen (`LoudDispute`), nothing goes out while it lasts (`HaltedOnDispute`), and what takes money back or stops somebody stays open | the same |
| Rules of the ledger that wait to take effect are seen (`LoudChange`, [Spec 12 §4](12-CHANGING-THE-PROGRAM.md)) | the same |
| Whoever has a share in a pool can always leave (`always_can_leave`), also on the display without any library | `Pool.lean`, `packages/page/test/fallback.ts` |
| Whoever agreed to a payment can take that back while it waits (`word_comes_back`) | `Shared.lean` |
| In a two-ledger deal, each command targets the exact ledger it names (`targets_correct_ledger`) and an expired lock can always be reclaimed (`always_can_reclaim`), even under dispute | `CrossLedger.lean`, `packages/page/src/app.ts` (`ofCrossLedger`) |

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

## 7. Built follow-ups (formerly "What comes next")

1. **A deal over two ledgers as one act on the screen** ([Spec 21 §5](21-ON-LOG-PLATFORM.md)) — *built:* `formal/pay/CrossLedger.lean` + `ofCrossLedger` (`packages/page/src/app.ts`, `try.ts`) coordinate two ledgers (`giveSide`, `getSide`) as one proved UI with timelocked `terms` escape hatches (`always_can_reclaim`, `targets_correct_ledger`, `halted_on_dispute`, `keeps`). Each side has its own currency, with as many decimals as its asset says. What the apps share is in `UiKit.lean` (amounts with any number of decimals, how they are typed, and that two that look alike are alike; reasons; words that can be read; parts of a screen that cover nothing) and `Finality.lean` (what is said of money that isn't final yet, and that nobody takes it for final). The types of what an app is told and may ask for are generated from its Lean (`packages/page/scripts/wire.ts` writes `src/schemas.ts` in `pnpm ui all`).
2. **Core of `reviewIntent` proved over its own TypeScript** — *built:* alongside `packages/kit/src/sums.ts` (`net`, `assetsOf`), `packages/kit/src/review-core.ts` proves line extraction (`extractGiveLines`), outgoing-pay filtering (`filterOutgoingPays` — `nothing_hidden`), fail-closed checks that an input was read or shown (`isUnreadConcern`), and unambiguous terms matching (`isTermsAmbiguous`) directly over TypeScript via LemmaScript+Dafny. Future work (Spec 28 §4.2 part 4): migrate these verified TypeScript modules from the Dafny backend to LemmaScript's Lean backend.

## 8. What no page can promise

What another person's device signs without any page. For their entries the ledger's kernel holds, not an app's laws. What is trusted for the words is in Chronolog's guide, and beside that: `reviewIntent`, and the model of the ledger in Lean, which the kernel in Rust is compared with ([Spec 11](11-BATCH-PROGRAMS.md)).
