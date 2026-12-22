# 07 — A Modular, À-la-Carte Ledger

**Status:** Candidate sketch, 2026-12-22. [Spec 06 §4](../specs/06-COMPOSITION-AND-MINIMAL-CORE.md) stays the schedule; the last section maps this sketch onto its phases.

**Goal.** Anyone building a page or a service picks the ledger features they need, module by module and domain by domain, from a two-person escrow to a public settlement domain, without running a chain.

## 1. Two kinds of choice

**What a domain does** is a set of modules on the resource core. **How a domain is agreed, kept private and proved** is a set of slots in its Chronolog record. They are independent: the same token module works under one notary or a committee.

### Slots of a domain

| Slot | Works now | Needs work |
| :-- | :-- | :-- |
| Finality | none, one notary, owners, a weighted committee | `bft-qc`, `crash-quorum`, `sequencer`, `optimistic`, `zk-validity` (upstream lane, Spec 00 §5.1 ask 1) |
| Privacy | public or a key group | disclosure through imports of single objects; hiding proofs |
| Predicates | CRL in the pinned interpreter | further interpreters as registry entries |
| Computation evidence | replay, checkpoint, step witness | a real proof backend |
| Authority | roles by name, answered from Chronolog grants through `ctx.can` | capabilities a log declares, such as `escrow.arbiter` (ask 5) |

### Modules

Each module is a set of CRL predicates, intent builders, queries and Lean obligations over the same objects, conservation checker and transaction pipeline. A module never adds a second balance or signature system.

| Module (`@chronolog-ledger/kit/…`) | What it gives | Status |
| :-- | :-- | :-- |
| `assets` | define, issue, transfer, burn; amounts or units; supply that is fixed, capped, or decided by capabilities or by a predicate | built |
| `accounts` | balances, payments, holds with partial capture | built |
| `allowances` | spending limits in total, per transaction and per period, for named recipients, passed on and revoked; granted by a person, or in the name of a treasury, an office or a person's shared account | built; limits belong on accounts, since spending an object is charged all it holds |
| `escrow` | a sale under a signed agreement, with an optional arbiter | built |
| `vesting` | cliff, linear release, cancellation, time locks | built |
| `treasury` | joint accounts and boards by weight, which may hold capabilities; they act on signatures or on approvals of one exact transition signed apart; motions that hold money until enough members consent | built |
| `office` | a treasury held by a role on the log instead of by named people: whoever has the role when the transition is made | built |
| `person` | one account for a person with several devices: any device pays, grants, revokes and adds a device, and the address stays. Removing a device or changing who can help takes a wait, which any device can stop, or a device together with the people the owner chose, who also get back in someone who lost every device | built |
| `offers` | swaps, offers, orders filled in parts | built |
| `review`, `wallet` | what an intent gives, to whom, takes, locks and permits for one person; a key that signs only what its person approved after seeing it | built; `examples/page-demo` shows it |
| `bridge` | vaults: an asset of one ledger used on another, such as a private L2, and brought back; a vault names the committee it believes and a limit, and pays out from the last signed state when the other ledger goes silent | built; a new committee needs a new vault |
| Fees, stake, slashing | all of it | Phase 6 audit |

Who makes a ledger final is a preset of `@chronolog-ledger/runtime`: `personal` (a notary), `team` (owners), `market` (a weighted committee for the ledger, owners for the rest).

## 2. Shape

1. **The kernel stays one pinned program.** Splitting it would give each combination of features its own conservation argument.
2. **Modules are data plus thin code.** A predicate is content-addressed CRL, so a log pins exactly the modules it allows. The binding config gains one field, `modules`: the allowed predicate refs. A transition naming another predicate is refused. An empty log therefore ships without escrow, tokens or anything else.
3. **One npm subpath per module** (`@chronolog-ledger/kit/escrow`, …), each exporting its predicates, builders, queries and command schemas. Unused modules cost nothing.
4. **A domain that holds shared value defaults to a weighted committee.** The other profiles are chosen explicitly. The upstream `settled-sequence` lane, which adds consensus on the order itself, is the first upstream priority; author-time order stays available and unchanged.
5. **Profiles are named presets, not products:** `personal` (notary, private group), `team` (owners), `market` (weighted committee, public), `settlement` (batch lane, once it exists). A profile expands to plain settings that can be changed one at a time.

## 3. On Tendriller pages

A page's `domain.mjs` exports `imports` and `topics`. It adds `ledgerPageTopics()` to `topics`, which reserves a domain of the page's log for the ledger without binding it: a ledger's genesis names its log, so an owner binds it once the log exists. `LedgerSession.on(app)` runs the ledger on the page's own application session, on public and encrypted pages alike, and writes go through the page's outbox. Three points shaped it:

- **Consent.** Pages have no per-transaction signing prompt. Ledger intents carry their own signatures, and a `Wallet` signs one only after its person approved the review of that very intent.
- **Offline time.** Under a page's default notary, a write that reaches no signer within 5 minutes is refused as `late`. A page holding value must show that window, or choose `owners` before its log exists.
- **One domain per fact.** A write is atomic within one domain. Anything across domains or logs goes through imports, never through a hopeful pair of writes.

`@chronolog-ledger/page` builds the two files a page ships. `worker-extensions.mjs` runs in the page's Worker: session, reducer, pinned interpreter and wallet, complete in one file (Tendriller copies it as it is, and an encrypted page runs it from a blob). `ledger.mjs` is for the page's own code: a client and the kit. The key stays in the Worker. The page calls `propose` with a plan and gets back the review of the intent; `approve` with that intent's id signs that intent and no other. `examples/page-demo` is a whole page, a group's own money, and its `browser.mjs` runs it on a local Tendriller host with two browsers.

What a page must know:

- **A key is a device's; an account can be a person's.** Each device has a key of its own, so someone with a phone and a laptop has two principals. The `person` module gives them one account that either device acts for. Others pay `accountOf` of it. A page passes that address as `accounts` when it proposes something, so that the review counts the money as the person's own. A contract that asks for a signature still names one device's key, unless it takes a power to act (`empower`). The page should show a change under way (`readPerson(object).pending`) on every device: the wait only helps someone who sees it.
- **Ask for what you need.** `objects({ owner, guard, grantor })` finds someone's own objects, what a contract holds (`guard: HOLD_REF`) and capabilities over someone's belongings; `allowances(account)` adds what is left of each. The Worker keeps an index of the live objects outside the ledger's state and reads only what changed.
- **The review is the page's to show.** Page code and Worker come from the same publisher, so a page that shows one thing and approves another can. The review protects against mistakes and other people's intents, not against the page.
- **Size.** The Worker file is 1.2 MB (330 KB compressed), about half of it a second copy of Chronolog, because a Worker's file cannot share the page's modules (Spec 00 §5).
- **`factFuel`.** A page made by Tendriller gives the domain 1,000,000, which holds ordinary transitions (about 50,000) but not the largest the kernel allows.

## 4. Order of work

| Step | Result | Phase in Spec 06 |
| :-- | :-- | :-- |
| 1. `modules` in the binding config; escrow becomes the first kit module; fungible assets the second | À-la-carte in fact, with no new economics | 1–2 |
| 2. One API over page and hostless sessions; a contrib template with the review step | A ledger on a Tendriller page | 2 |
| 3. Capabilities from Chronolog grants | Approvals and treasuries | 2 |
| 4. Multi-escrow allocation; swaps | Trading between parties | 2 |
| 5. Exports accepted on finality certificates | Value and facts across logs | 4 |
| 6. Upstream `settled-sequence` lane, then `sequencer` and `bft-qc` | Public domains with chosen consensus | after ask 1 |
| 7. One proof backend for one bounded transition | Validity-proven domains | 5 |
| 8. Fees, stake, slashing; then rollups and shared sequencing | Open economic networks | 6–7 |

Steps 1 and 2 depend on nothing upstream. Step 6 is the one large upstream project; Chronolog already carries unwired Malachite and Raft cores for it.
