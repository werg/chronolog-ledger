# From what somebody sees to what the ledger does

Status: built across `chronolog-ledger`, `chronolog`, `tendriller`, `namlu`, and `chronolog-os` (updated 1 January 2027). `Review.lean`, `Window.lean` (including `took_bounded_by_maxGives`), `OnLedger.lean` (`from_press_to_ledger_capped`), `rights` Aeneas wish-dispatch proofs, `packages/kit/src/review-core.ts` + `sums.ts` (Dafny), `packages/page/src/attestation.ts`, and `formal/pay/CrossLedger.lean` are built here; `DeriveKeyMemo` context hashing is built in Chronolog, and so is the list of what is proved of a page, which each app over a ledger adds its programs to (`World.proofs`); `platform-manifest.json`, `/verify/`, `tendril verify`, and worker key isolation are built in Tendriller; Namlu's money window runs `reviewIntent` directly on the bytes; and Chronolog-OS `run-record.ts` produces replayable run bundles (`confirmed` / `refuted` / `incomplete`). What is said about other people's projects in §5 was read in their pages and sources, and what was not checked says so.

## 1. What it is for

A proof about a contract doesn't help somebody whose page shows one thing and signs another. The sentences worth having go over all parts at once:

| | A sentence over the whole system |
|---|---|
| S1 | Nothing ever leaves me but what I was shown and said yes to, once each |
| S2 | The balance I am shown is the ledger's, at the state it is said to be of, and "final" is only said of what is final |
| S3 | If I say yes, then just what I was shown happens, or nothing, and I learn which |
| S4 | The page I run is built from the source that its log names, by the build that it names |
| S5 | This file is what that program makes of those inputs, whoever ran it |

**One idea carries all of them: small parts, joined by the hash of the exact bytes, and at each joint a sentence that one side guarantees and the other relies on.** Nobody verifies a browser, a bundler and a kernel in one proof. Whatever is not proved stands as a condition in the sentence, where anybody can read it.

**Few parts have to be trusted if few parts matter.** S1 holds for *any* page, host and program, since none of them is among its conditions. So the first question for each new sentence is not how to prove the page, but how to make the page not matter. Only what is left needs a proof of a page (S2, S3).

## 2. What there is now, link by link

| Link | Today |
|---|---|
| Rules in Lean | proved (Spec 03 §6.3) |
| Rules in Rust are those in Lean | compared: both get every request of the suites and have to answer alike |
| The Wasm is that Rust | compared; the build is repeated and its hash is pinned. The compiler is trusted |
| Contracts | eleven contract bases (`rights` including account wish-dispatch, `conditions`, `pool`, `leaving`, `passage`, `dispute`, `runway`, `powers`, `compute_sla`, `auction`, `offers`) plus `book/strike` and the example `mandate` proved over their Rust source; thin CBOR/I/O shells around them are tested |
| The window's sum is what the kernel does | **proved about the sum**, whatever programs answer: `no_more_leaves`, `just_what_was_shown`, `nothing_hidden`, and `took_bounded_by_maxGives` (book enforces `maxGives` without trusting `account.wasm`) |
| The window's code makes that sum | net sums (`packages/kit/src/sums.ts`) and line extraction, outgoing-pay filtering, fail-closed checks that an input was read or shown (`isUnreadConcern`) & unambiguous terms matching (`packages/kit/src/review-core.ts`) **proved directly over TypeScript** (LemmaScript+Dafny); full `reviewIntent` also compared with Lean and the ledger over generated transactions (`review-parity`) |
| The window's words say what its lines say | proved per app (`same_effect`, `no_hidden_terms`, `from_press_to_ledger_capped`) and tested by examples |
| A contract that the window never heard of lets go only what the window says it could | **proved,** whatever the contract answers: `Review.lets_go_only_shown`, `Review.nothing_named_nothing_goes`, and `ask_gives_bounded_step` for how much. That the window works out the same is tested against such a contract that answers at random (`review-parity`) |
| All that such a contract is told stands on the screen | **by construction:** `review-gate.ts` makes the bytes out of the lines on the screen and compares them with the signed ones, and `review-guard.wasm`, proved over its bytes, allows nothing unless that is so. The gate itself, and the text that is made of each line, are tested (§4.1) |
| The page runs what its log's release names | **built in Tendriller:** releases bind every served file to signed `platform-manifest.json` and page derivations; `/verify/` and `tendril verify` check live hosts and local builds against the quorum-signed release log; strict CSP and non-HTML host config |
| Page code can't use the person's key | true of the approval window's passkey (separate origin) and of Tendriller verified pages (keys isolated inside the verified worker, non-exportable) |
| Namlu's money window | **built:** `packages/money/src/window.ts` and `window-page.ts` derive the shown summary directly from the signed `Deal` bytes via `reviewIntent` and refuse to approve on any concern (fail-closed) |
| A program ran in the OS as its receipt says | **built in Chronolog-OS:** `run-record.ts` (`recordsOf`, `exportRun`, `checkRun`) commits to full `{ fn, inputs, context, answers }` and replays bundles to `confirmed` / `refuted` / `incomplete`; `os-topic.ts` reports `readsOver` explicitly instead of truncating |
| What is proved, and what is left to trust | **built for the approval window:** `packages/page/src/attestation.ts` works out from the parts that run there which of them another one proves, and what nobody proves. `attestation.test.ts` holds each theorem that it names against the proofs in this repository, and the program ids against the built modules. The window shows it folded, below the transaction (`attestation-view.ts`). That a host serves the files of its release is always among what is trusted, since nothing it sends can show that. **Built for a page with a proved app too:** each app over a ledger says which of the ledger's programs its commands go to and what is proved of them (`World.proofs`, by `ledgerParts`), and the page of `@chronolog/ui` lists that below the app, with the app itself and the Guard |
| Decisions proved over the module's bytes | **built and running:** `guard.wasm` (a command goes out only for a fresh press) in `@chronolog/ui`, and `review-guard.wasm` in the approval window, by way of `packages/kit/src/review-gate.ts`. Each proof is about the numbers that the module is given. That those are right is tested: the gate works them out from the deal by itself, apart from the review, and `review-parity` runs it over every generated deal. What decides in an account on a ledger is `account.wasm`, proved over its Rust (`crates/contracts/rights`), so there the Rust compiler is trusted. The same decision in Rattle, proved over its bytes, is in the Rattle fork (`chronolog/account_dispatch`) and no part of the ledger: what it is told would still be worked out by the Rust |
| The guard without shortcuts, and one schema for Lean and TypeScript | **schema built:** `schemas.ts` is generated from the exports in `formal/pay/out`, whole and not by hand, and `schemas.test.ts` fails where the two differ. **Guard half built:** `CommandGuard` can work out each command a second time without the shortcuts (`quick: false`) and refuses where the two differ, and no page asks it to yet |
| Pausing and metering code put into programs | tested |

**Looking for the first joint found a hole.** The window summed what leaves and reaches a person together with every account that the transaction asks. Such an account can be a stranger's. So a payment to it was gone from the sum: the window asked "Change the account?", gave no amount and no warning, and the ledger moved everything. All tests passed, and every theorem about the kernel was true. No sentence said what the two had to do with each other. Two smaller ones were next to it: admissions weren't mentioned at all, and money that its giver may take back counted as received.

## 3. S1, and how such a sentence is made

`Window.never_more_than_shown`: over any history, whoever wrote its transactions and whatever programs answered, a key's balance of an asset falls by at most the sum of what the window showed as leaving it, over all its person said yes to, *each once*. Its conditions are all that has to be trusted for it (`OnlyWindow`):

| Condition | Who has to see to it |
|---|---|
| The window shows the lines of the bytes that it signs | the window's code: compared today, to be the same code as the rules' (§6) |
| The key signs nothing else, and nobody signs without it | the passkey, the window's origin, ML-DSA |
| None of these transactions has the name of another | SHA-256 |
| The key's name is no account's with a program | SHA-256; the window refuses it as well |

And, as for every run: the state it begins with is sound, ids don't collide (`NoCollision`), and time doesn't run back.

*What it doesn't say.* `Window.never_more_than_shown` speaks of what a key has free. What lies in an **account** is now covered in two independent ways: (1) `Window.took_bounded_by_maxGives` and `Pay.from_press_to_ledger_capped` prove the spending ceiling directly from the book's enforcement of `maxGives` (attached by `kit` and `Person.ask`) without trusting `account.wasm` at all; and (2) `crates/contracts/rights` proves `account`'s wish-dispatch and authorization core (`act_obeys_wish`, `only_act_or_take_emits_gives`, `helpers_cannot_spend_or_agree_deal`, `change_respects_timelock`) directly over the Aeneas-translated Rust. It says nothing of money set aside earlier under `terms`, which leaves by its own terms (Spec 17 §2). That the lines are drawn as text without a mistake, and that a person reads them, stays outside.

## 4. How the other sentences come about

**A page as a program that is asked and answers.** Contracts are functions from question to answer, and that is why one can prove things about them. The part of a page that matters gets the same form, and the same call (`alloc`, `call`, no imports):

```text
view    (rows, with what shows them; what the person has open)  →  a tree of a few kinds of parts
update  (what the person has open; what they did)               →  the same, changed, and what the page wants to ask of the ledger
```

A small renderer draws the tree and nothing else. `chronolog-view/v1` in Tendriller, a tree of declared parts, is the beginning of it. Then a law of a page is a sentence about a function, is proved with the same tools as one about a contract, and can be asked for by a ledger just as a contract's laws are (Spec 17). Free JavaScript stays possible beside it, in a frame of its own that can't draw over these parts.

**What is shown carries what it rests on.** In `view`, an amount isn't a number but a number with its state's root, its place and one of *final*, *settling*, *only here*. The renderer draws that. So "shown as final though it isn't" (S2) can't be written, and nothing has to wait for finality.

**The page's files are named by its log.** A release names the derivation that made it, so its source and build too, and every file with its hash; what the host adds goes into a file of its own rather than into the HTML. The one who checks can't be the page: whatever the host sends could leave the check out. So it is somebody whom the host can't change: the approval window, which is told by the log what the page should be; an extension or the browser itself, once browsers check such lists; or anybody who from time to time fetches a page as a stranger and compares (`tendril verify`). The last one prevents nothing but lets nobody cheat for long, and can be built at once.

**Runs that others can check.** An OS receipt gets all that went in and all that came out by hash. Then it is a derivation's record, and S5 can be checked by running again, or by a process proof where somebody wants one. A build is such a run, so S4 rests on S5.

**The list of what is proved.** Each artifact, by its hash, with its sentences, and for each what it rests on: a theorem that Chronolog's Lean checker accepted, a comparison, or trust, with the reason. The conditions that are left when all are joined are *worked out* from that list and not written by hand. This is what a person is shown who asks what a page's word is worth.

### 4.1 A contract that the window has never heard of

The window reads the words of `account.wasm` and `terms.wasm` and says them in its own. Any other contract that a transaction asks is shown as follows, and nobody needs to register it. The page hands over its module, and the window finds that by its hash. The screen keeps three things apart:

| What | Where on the screen | Who answers for it |
|---|---|---|
| **What moves:** what the signers give and get, and for each such contract what it could let go: of which asset, how much at most (`maxGives`, or "anything that it holds"), and to whom | the facts | the money book, whatever the contract answers (`Review.lets_go_only_shown`) |
| **What is proved:** a law of that program | a fact, "Law (proved)" or "Law (tested)" | whoever serves the window, who pinned it (`laws`). A page can't add one |
| **What its maker says:** the names of fields, labels, and what a number stands for | blocks of their own, whose heading says so | nobody. The values beside them are read by the window |

- **The title is always the same:** "Let a contract act on your word?". It names no payment, even where one goes with it.
- **A line of the screen always says** that what somebody has inside the contract can change by its rules, which the window doesn't check.
- **It is no matter whether the contract hears the signature.** With `forSigners: []` a pool could still give what somebody pays in to a stranger, and nothing of it would happen without that signature. So each ask is shown and refused alike, an account's too. For each the window says whose signatures count there, and which accounts asked before it do if they agree: only an ask with `forSigners: null` may rest on those. Money that can only go to the person needs no warning that it has no limit.
- **Each contract is told all asks** (`Question`), so all of it is there: what other contracts and accounts are asked, the latter as their bytes stand beside the window's own words for them; whose rows it reads and under which key; the number in its id; the program of each account; every give of a signer's, with who gives it; every want; and what the deal names as a source that nothing comes out of.
- **Labels can't pass for the window's lines.** They stand in « », which none can hold, after the value and not before it. Each line begins with its whole path, so it reads the same where line breaks are lost. A label can still look like a number ([04 §5.1](04-PROGRAMS.md)), and what it says in words nobody checks, and the heading says so. Texts stand in quotes. A long one, or one that runs from right to left, gets a block of its own.
- **An amount is first the bare number,** then what its maker says it is an amount of. They can name another asset than the one that moves, so what moves is said only in the facts. A number too big for any sum is shown as the id that it probably is.
- **What an input is about is shown too.** "Accept order 5" names a row. The page can hand over that row under a state that the log's signers signed (`checkedRows`), and the window shows it with its time and says that it can have changed since. The same goes for a row from which an amount has its asset. If the page doesn't hand it over, or the words don't say how to find it, the window says that it hasn't seen it.
- **The same goes for all else that the signature reaches:** what the contract alone is shown (`brings`) and each signed statement, found by their hashes, a statement once by the words of each contract that goes by its kind, with that contract's id, so that none says for another what it means; how many bytes of other ledgers' rows somebody can still add (`shows`), which the signature doesn't fix; what the contract reads elsewhere; and until when all of it holds, or that it has no end. In a plan that waits for others, whoever enters it can add statements and rows, and the window says that.
- **With a warning:** a contract without words, or whose words don't fit or could mislead (then the bare names stand there); one without a limit on what it gives; bytes too long to show, of which only the length and the hash stand there.
- **Refused:** a module that is missing or has another hash; an input that isn't in the ledger's one encoding, since then nobody can say what it is; more than 300 lines or 20,000 characters; a statement or `brings` that isn't handed over; a field name that runs from right to left.
- *Lockable:* `others: false` in `transactionKind` asks about no contract but those two.

*What it doesn't say:* what the contract will do with what it is told. A page can also choose an order that the person didn't mean. Its row stands there to be read.

## 5. What others have made

| Take | For what | Licence, and what to know |
|---|---|---|
| Lean's own second look at proofs: `con-ron`, which its toolchain has (we run it as Wasm beside `nanoda`) | the checker shouldn't be one program. Kernel bugs were found in 2026, and `nanoda` refused those proofs | free licences |
| Charon and Aeneas | more of our Rust in Lean: first the account's program, then the review and the kernel's stages | Apache-2.0; in use here |
| The format of WAICT lists, and WEBCAT | a list of a page's files, scripts and Wasm, that a browser or an extension checks | only a trial in Firefox when read, and not looked at since May 2026. Its signatures aren't post-quantum, so our list is signed in the log |
| Veil 2 | proofs about the log's protocols in Lean, in place of some of the TLA models | Apache-2.0 |
| Bombadil | tries the built page at random against sentences about time ("once a yes, never two payments") | MIT |
| LemmaScript | TypeScript that stays TypeScript | MIT, an early version |
| ERC-7730, dafny-replay | read, not used: how others describe what is signed, and a small proved core under a thin page | |

**To decide:** *Talos*, a semantics of Wasm in Lean with rules for reasoning, is what would take the compiler out of the trusted parts. It is AGPL-3.0, for Lean 4.36, and whether it covers all our modules use wasn't checked. As a tool that only checks, beside our code, it may be fine; that is for a lawyer. The other way is our own fork of Rattle, whose backend is proved down to the module's bytes. It is ours, and its modules run on a real replica as contracts, joined with a part of their owner's that isn't proved ([RATTLE.md](../RATTLE.md)).

**Leave:** anything that ends in a Groth16 proof, since that isn't post-quantum; Quickstrom, which nobody maintains; proofs of a browser's layout.

**Rust's compiler and LLVM stay trusted** wherever a proof is about the source. A comparison of the built module narrows that, and doesn't close it.

## 6. What changes in our parts, and what is new

| Where | Change |
|---|---|
| Ledger | **One review.** Built: window, wallet and page call the kit's `reviewIntent`. Net sums (`sums.ts`) and line extraction, outgoing-pay filtering, fail-closed checks that an input was read or shown (`isUnreadConcern`), and unambiguous terms matching (`review-core.ts`) are proved over that very TypeScript via LemmaScript+Dafny, and the whole `reviewIntent` is also cross-checked against Lean by `review-parity` |
| Ledger | **A signature says for whom it speaks.** Built: an ask names the signers it is told of (`forSigners`), and its program hears of no other, nor may it rest on an account's word |
| Ledger | **An ask says the most that it may give.** Built (`maxGives`): `kit` and `Person.ask` populate `maxGives`, the kernel holds every program to it, and `Window.took_bounded_by_maxGives` + `Pay.from_press_to_ledger_capped` prove S1 for accounts without trusting `account.wasm` |
| Ledger | **The account's program keeps to its wish.** Built: `crates/contracts/rights` proves authorization, group thresholds, timelocks, and wish-dispatch (`dispatch_wish`, including open-word drop on `Act`/`Change` and clearing all open words on `Change`/`Finish`) over the Aeneas-translated Rust, and `account/src/lib.rs` delegates its dispatch directly to it |
| Tendriller | **Built:** signed `platform-manifest.json` + page derivations, `/verify/`, `tendril verify`, strict CSP, and verified-worker key isolation |
| Namlu | **Built:** the money window derives its summary from the signed bytes via `reviewIntent` and fails closed on every concern |
| Chronolog | **Built:** `DeriveKeyMemo` hashes `fn`, `inputs`, and `context`; `@chronolog/ui` supports `String.toNat?`/`String.contains`/etc. in `QUICK`, and expands Radix primitives. **Built:** the list of what is proved, which each page shows below its app (`@chronolog/ui/proofs`). **Built, and used by no page yet:** the cache of what both checkers passed, and the guard without shortcuts |
| OS | **Built:** `run-record.ts` produces self-contained replayable run bundles (`chronolog-run-bundle/v1`) covering full `{ fn, inputs, context, answers }` with explicit `readsOver` |

**New:** the form of `view` and `update` with its renderer; amounts that carry their evidence; `tendril verify`; the list of what is proved and what joins it; the joined model in Lean, of which `Window.lean` is the first piece.

**Apps** ([19](19-PROVABLE-UI.md)): an app is written in Lean, of components that a catalogue describes, and comes with a proof that each command means what the log's owner promised. The log
takes a release only with that proof, and devices run the terms that its checker read. `formal/pay` is one over a ledger: `from_press_to_ledger` joins the promise to `Window.lean`, for any app
that keeps it. This takes the place of whole frontends in a proof language for exact Wasm, which Rattle is and which stays right for contracts.

## 7. In which order

1. *Done:* the window's hole; S1 for keys.
2. *Done:* `forSigners` and `maxGives` enforced by the kernel (`Window.signature_scope_isolated`, `Window.ask_gives_bounded_run`, `Window.took_bounded_by_maxGives`, `Pay.from_press_to_ledger_capped`), populated by `kit` and `Person.ask`, plus `account`'s wish-dispatch core proved in `crates/contracts/rights` via Aeneas.
3. *Done:* Namlu's window from the bytes, with the kit's review and fail-closed concern handling.
4. *Done:* Tendriller signed platform manifests, page derivations, `/verify/`, `tendril verify`; Chronolog-OS `run-record.ts` replayable bundles.
5. *Done:* apps with proofs, as releases that a log checks (19), including `CrossLedger` coordinated two-ledger deals.
6. *Done,* for the approval window and for a page with a proved app: what is proved and what is left to trust, worked out from what runs there (`packages/page/src/attestation.ts`).

Each is of use without those after it.

## 8. What stays trusted in the end

The browser and the device it runs on; the passkey's hardware; the hashes and ML-DSA; the compilers, unless §5's decision goes that way; the Lean checkers, of which there are several; and that a sentence says what somebody meant. Against the last one: each main theorem is applied to an example that meets all it asks for, and next to it stands one that should fail, and does.
