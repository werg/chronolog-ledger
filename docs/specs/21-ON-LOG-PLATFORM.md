# 21 · What a log keeps of how things were made

Status: other apps for a page (§2) and one app over any number of ledgers (§5) are built. Builds on a log (§3) and the list of what is proved (§4) are not.

## 1. What this is about

Source, builds, proofs and apps can lie on a log like everything else, so that nobody has to take a private computer's word for what a page or a contract is. One rule holds for all of it:

**Evidence is what a device or a log worked out by itself.** A record in which somebody writes that a checker passed, how many cases were compared or who attested to it is worth as much as that person's word, whatever its form and its hash. A first version of this spec had such records: receipts, verdicts and manifests, whose checks compared fields that whoever submitted them had filled in. A made-up proof passed as well as a real one, and all of it was taken out on 2026-12-26. So nothing here has a field for a verdict. What stands on the log is the thing itself and what is asked of it, and whoever relies on it runs the check, or has the log's own derivation of it.

## 2. Other apps for a page

A log says which app is its page's own (Chronolog's `PROVABLE_APPS.md` §4). Whoever may write there can offer another one beside it, over the same rules.

**In the topic of the releases** (`@chronolog/ui/release`):

| Entry | Who | What it does |
| :-- | :-- | :-- |
| `{ offer, title }` | whoever may write | The release can be had here, under this title. Nobody has checked it, and the log does not try: it would cost every member's device the check of an app that perhaps nobody wants. |
| `{ takeBack }` | whoever offered it, or may release | It can't any more. |

A person has four of them at most, and a topic 64. A title is up to 60 letters, numbers and `.,&'()-`, so it can't turn the direction of writing or break a line. The same release is offered once, and a new release of the page's own leaves all offers there.

**On the device** (`chosen` of `@chronolog/ui/local-verify`): the page lists the offers under the app, in a part that is the page's and that no app draws. It shows titles in quotation marks with who offered them, because that is all they are. When somebody picks one, their device checks it with both kernels against the spec that the log asks of its own releases, and against that person's own laws, if they have any (below). Only then it runs, with the same Guard and the same words on what sends. It holds for that device alone and is kept there.

- An app that doesn't pass is not used, and the page stays as it was.
- If the log asks for something else later and the app that was picked has no proof of that, the tab says so and shows no app. It never goes back to the page's own in silence.
- If the offer is taken back, whoever runs the app keeps it until they pick another one. Taking back says nothing of its proofs.

**Laws of one's own.** In the same part of the page somebody can add a law from a file: a spec as `ui spec` makes it, which names a theorem and pins what it says. From then on it holds for every app that this device runs on this page, for the page's own as well, which the log has only checked against what the log asks. A law is taken only if the app that runs now has a proof of it, so that nobody shuts themselves out by adding one. If another version of the app has none one day, the tab says so and shows no app until the person takes the law back or picks another app. There can be eight, by the names of their theorems. They can only ask for more: whatever the log asks still has to hold, so a law from somebody else's hand is at worst one that nothing passes.

What this doesn't do: it finds apps of the log one is on, not of others. To write a law one needs Lean and `ui spec`; the page takes the file. Contracts, laws and libraries need no list of their own kind: a program is named by its hash wherever it is used, and which laws it is held to is said where it is let in (Spec 17).

## 3. Builds on a log

*Not built.* What there is: every module that may go on a log is built twice at two places and pinned (`scripts/check-module.sh`), and the program of a release is made by the log's own derivation from the export that has the proofs (Chronolog's `PROVABLE_APPS.md` §4). So for an app, S4 of Spec 18 holds from the export on. From the Lean source to the export, and from the Rust to a module, it is still a computer of ours.

What closes it is a build as a derivation of Chronolog (`wasi-proc-v3`): the source tree by its root, the tools by their hashes, a limit of work, and the result by its hash. Whoever doubts it runs it again. Nothing of the ledger's own is needed for it, neither a type for a job nor an identifier beside the derivation's. What is missing is `lean` and `rustc` as modules that run there, and that is work for Chronolog.

Somebody can already be paid for a search whose result is easy to check: that is a job with a program as its judge (Spec 23).

## 4. The list of what is proved

*Not built.* Spec 18 §4 asks for it: each artifact with its sentences, and for each what it rests on. By the rule of §1 it can only list what the reader's device worked out: the theorems of a spec that both kernels took, by the statement that is pinned, and the axioms they used. All else in it is trust and has to be called so, with the reason. It belongs in Chronolog, where the checkers are.

## 5. One app over several ledgers

*Built:* [`Wallet.lean`](../../formal/pay/Wallet.lean), which is `Account` over any number of ledgers, in one log or in several. How many there are and what they are called, the page says while it runs (`several` of `@chronolog/ui/device`). Three things hold there, proved:

- **What is said names its ledger.** Each command stands under the name of the ledger that it goes to, and so does each amount with how final it is. Two ledgers of one name aren't shown at all.
- **It is signed for that ledger alone** (`for_that_ledger`): the transaction has the log and the domain of the ledger under whose name it was pressed, and every other one refuses it.
- **What leaves somebody's balance on one of them is at most what they pressed under its name** (`from_press_to_ledger`), whatever they do on the others.

None of it is proved anew for a ledger: what goes out for one of them is what `Account` alone would send it (`App.many_part`), so all that is proved of `Account` holds. If one can't be read, it isn't shown and the others go on. A dispute halts only the ledger that it is about.

*Not built:* a deal over two ledgers as one act on the screen. It is two transactions, with a row on each side that lets its owner out after a time (Spec 06), since no signature makes two logs act as one.

## 6. Where the rest of the first version went

| It had | Now |
| :-- | :-- |
| Registry with five kinds of entries, verdicts and revocation | §2 for apps. Programs and laws are named by their hash where they are used |
| `ReleaseManifest`: the files of a page by their hashes | Spec 18 §4, "The page's files are named by its log"; Chronolog's and Tendriller's to build |
| `WorkbenchDerivation`, `WorkbenchOutputClaim` | Chronolog's derivations and their results (§3) |
| `TrustReceipt`, `ArtifactClaim`, `TrustPolicy` | §4, without fields for anybody's word |
| A second kernel | Built: con-ron beside nanoda (Chronolog's `PROVABLE_APPS.md` §4) |
| Paid proof search | Spec 23 |
| Workspaces | §5 |
