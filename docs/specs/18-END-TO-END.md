# From what somebody sees to what the ledger does

Status: §2 and the first sentence of §3 are built (`Review.lean`, `Window.lean`, `conformance/review-parity.test.ts`). Built since: a signature says for which asks it speaks (`forSigners`), an ask says the most that it may give (`maxGives`), and there is one review (§6). All else is design. What is said about Tendriller, Namlu, Chronolog and the OS was read in their code on 25 December 2026; what is said about other people's projects in §5 was read in their pages and sources, and what was not checked says so.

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
| Contracts | ten contract bases (`rights`, `conditions`, `pool`, `leaving`, `passage`, `dispute`, `runway`, `compute_sla`, `auction`, `offers`) plus `book/strike` and the example `mandate` proved over their Rust source; what stands around them is tested |
| The window's sum is what the kernel does | **proved about the sum**, whatever programs answer: `no_more_leaves`, `just_what_was_shown`, `nothing_hidden` |
| The window's code makes that sum | compared with Lean and with the ledger, over generated transactions (`review-parity`) |
| The window's words say what its lines say | tested by examples |
| The page runs what its log's release names | **nothing.** The service worker checks files against a list that the host sends, and nobody compares that list with the log. A release doesn't name its source or its build. The HTML is changed by the host on its way, so it has no fixed hash |
| Page code can't use the person's key | true of the window's key, which comes from a passkey on another origin. **Not true of a device's key,** which page code can read; so that key should own nothing (Spec 00) |
| Namlu's money window | **nothing.** The words come from the server, and what is signed is another piece that the server sends |
| A program ran in the OS as its receipt says | the receipt lacks some inputs (standard input, environment, the image, the hash of what came out; at most 64 paths read), so nobody else can check it |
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

*What it doesn't say.* It speaks of what a key has free. What lies in an **account** leaves by the word of the account's program, so for that the program has to keep to its wish. It does by reading (`crates/contracts/account`); the proof is the next step. It says nothing of money set aside earlier under `terms`, which leaves by its own terms (Spec 17 §2). That the lines are drawn as text without a mistake, and that a person reads them, stays outside.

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
| Ledger | **One review.** Built: window, wallet and page call the kit's `reviewIntent`. What it adds up is proved over that very TypeScript (`net` in `sums.ts`). Which lines there are is still a comparison with Lean's review, and so the first condition of S1 is one in part |
| Ledger | **A signature says for whom it speaks.** Built: an ask names the signers it is told of (`forSigners`), and its program hears of no other |
| Ledger | **An ask says the most that it may give.** Built (`maxGives`): the kernel holds the program to it. So the window can explain any program, not just the account's |
| Ledger | The account's program keeps to its wish, proved. Then S1 is about accounts, too |
| Tendriller | A release names its derivation; the host's additions leave the HTML; a policy that lets a page load only what the release names |
| Tendriller | Page code can't reach the device's key: it lies in the worker, can't be exported, and the worker loads no code that the release doesn't name |
| Namlu | The money window describes what it signs from the bytes, with the ledger's own review, and takes no words from the server |
| Chronolog | A derivation's key holds everything it was given; at present the `context`, such as a drive, is left out |
| OS | Receipts with all inputs and outputs |

**New:** the form of `view` and `update` with its renderer; amounts that carry their evidence; `tendril verify`; the list of what is proved and what joins it; the joined model in Lean, of which `Window.lean` is the first piece.

**Apps** ([19](19-PROVABLE-UI.md)): an app is written in Lean, of components that a catalogue describes, and comes with a proof that each command means what the log's owner promised. The log
takes a release only with that proof, and devices run the terms that its checker read. `formal/pay` is one over a ledger: `from_press_to_ledger` joins the promise to `Window.lean`, for any app
that keeps it. This takes the place of whole frontends in a proof language for exact Wasm, which Rattle is and which stays right for contracts.

## 7. In which order

1. *Done:* the window's hole; S1 for keys.
2. *Partly done:* signatures that say for whom they speak (`forSigners`) and the most an ask may give (`maxGives`) are built and proved in `Window.lean` (`signature_scope_isolated`, `ask_gives_bounded_run`). Remaining: proving `account`'s full wish-dispatch wrapper so S1 extends to arbitrary accounts without trusting the wrapper.
3. Namlu's window from the bytes, with the kit's review.
4. Releases with their derivation, and `tendril verify`. Receipts of the OS.
5. *Done:* apps with proofs, as releases that a log checks (19), and one that pays from a device's own key.
6. The list of what is proved, shown to people.

Each is of use without those after it.

## 8. What stays trusted in the end

The browser and the device it runs on; the passkey's hardware; the hashes and ML-DSA; the compilers, unless §5's decision goes that way; the Lean checkers, of which there are several; and that a sentence says what somebody meant. Against the last one: each main theorem is applied to an example that meets all it asks for, and next to it stands one that should fail, and does.
