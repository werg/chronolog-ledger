# 20 — Foundation Completeness: Production Closure Blueprint

**Status:** what is missing before a ledger holds real value (26 December 2026, last gone through on 27 December). **Built:** the size of a checkable step (§4). How changes of the rules wait is [Spec 12 §4](12-CHANGING-THE-PROGRAM.md). The rest is the list in §5.

> **Owns** no schema.

---

## 1. Purpose

The core of the ledger is there: one kernel in Rust (`crates/ledger`) and its independent model in Lean, state trees of Chronolog, rows that say how they may leave, contracts on proved bases, disputes between ledgers, and interfaces with proofs (`formal/pay`, over `@chronolog/ui`). §5 lists what is still missing across the other specs, and what has to hold for each to count as done.

All schemas follow the Strict Ledger CBOR profile ([Spec 00 §2.3](00-CHRONOLOG-REFACTORS.md)).

---

## 2. Canonical Schemas Owned by Spec 20

*§2.1 to §2.4 described records for announcing a change of the rules, converting a state in pieces and bounding a step, which only a copy of the waiting time in the kit used. All three are done where they are enforced: a waiting change is a proposal of Chronolog's authority (Spec 12 §4), a conversion is its message `adopt` (Spec 12 §5), and the bound is counted by the kernel (§4).*

### 2.5 What work costs: nothing, within a limit

> The limit itself, worked out: [28 §5](28-WHAT-IS-LEFT-TO-BUILD.md).

*Decided by the owner on 2026-12-27: the ledger's fees and its free daily share go. What takes their place is Chronolog's to build and not built. The ledger has neither any more, in no kernel and no kit.*

**The ledger takes no fees and knows no members.** What an entry counts still follows from its bytes ([Spec 03 §2.2](03-RESOURCES-AND-AUTHORITY.md)), and `maxFuel` bounds each one.

**What stands against a flood is one limit on the right to write, for every app** (proposed to Chronolog's session, by reasoning alone). It counts work per person, follows the load, and rests on nothing but the log:

- While there is room, only a fixed highest cap holds. When it is busy, the room of a window is shared out by person, the heaviest users being held first.
- The cap of a window follows from the window before the last, so an entry that comes late doesn't shake it. Nobody's falls below a least amount: otherwise a crowd could keep somebody from taking their money out.
- Whoever has no person here shares one share with all others like them, since anybody can make keys.

Until that is there, nothing but the right to write keeps anybody from filling a ledger. No ledger may be opened to strangers before.

| What fees could do | Where it is now |
|---|---|
| Hold back who writes without end | Chronolog's limit, when it is built |
| Free work for members | the same limit: there is nothing else to pay |
| Pay for somebody else's entry | whoever writes the entry uses their own room, and the deal can pay them back |
| Let strangers in who pay | gone. If wanted, more room can be sold as an ordinary payment |
| Income for whoever is named | gone. A group that wants to reward those who take part fills a pot, and a contract draws a winner among those present (proposal, not built) |

---

## 3. How changes of the rules wait

[Spec 12 §4](12-CHANGING-THE-PROGRAM.md). Chronolog enforces it on every device. This ledger sets the time, carries changes out and shows them (`packages/runtime/src/notice.ts`). The model is `formal/tla/RulesWait.tla`.

## 4. How large a checkable step can be

[Spec 07 §7.2](07-DISPUTES.md) has the rule and the reason, and `crates/ledger/src/size.rs` counts it. A step of a checkable ledger takes at most 512 KiB (`BOUND`). Each topic counts 9,300 bytes (`TOPIC`) and each row 9,030 (`ROW`) with the most that a row of its table can say (`greatest`). That is counted from what the transaction names, at the deepest the tree can be, so nobody can push somebody else's step over the limit by what they keep beside it. The kernel reads rows only through what is counted, and `limits` says the numbers (`stepBytes`, `stepTopicBytes`, `stepRowBytes`).

**Not proved in Lean yet:** (a) what is shown is never more than what is counted; (b) the count depends on the transaction alone; (c) two states that agree on the counted rows give the same outcome; (d) no state makes an acceptable step too large.

---

## 5. Production Completeness Matrix (Prototype → Production P0 Closure)

### 5.1 `NATIVE.md` Integration Gaps (Rows 1, 2, 5, 6, 8)

Row 3, 4 (cross-ledger shown certificates), Row 7 (log-authority role revocation removed), and Row 9 (running any bound program) are complete. The remaining `NATIVE.md` rows close as follows:

| Row | Prototype gap | Production target | Owning layer | Acceptance criterion |
| :-- | :-- | :-- | :-- | :-- |
| **1** | Page sets `ledgerSettings` for the topic `ledger` and its owner calls `bind` | Declarative `ledgerTopic(...)` in `domain.mjs`; host supplies `logId`, `domainId`, `creator` at `start`/`run`; genesis supports `CREATOR` and `thing[i]` symbolic principals | Chronolog host + `crates/ledger` + `packages/runtime` | Creating a page instantiates its ledger in genesis with zero post-setup calls; `bind` by the page's owner removed |
| **2** | 14 bespoke page RPCs, no live queries, in-memory index | `ledger/read/1` batched queries + `ledger/rows/1` named change stream feeding local SQLite/IndexedDB materialized tables with live subscriptions and per-row finality tags | `crates/ledger` + `packages/page` + Tendriller SDK | Page queries join ledger balances/rows with app tables via SQL; live updates reflect provisional → final transitions; bespoke RPCs removed |
| **5** | Committee seats (`takeSeat`) work in Node only | Browser/Worker committee seat using `createCommitteeEngine`, origin-private `IndexedDB` (`durability: 'strict'`) co-locating seat key + journal, Web Lock single-tab exclusion, and committee frame relay over peer links | Chronolog 0.5+ + `packages/runtime` + `packages/page` | A browser tab holds a consensus seat without double-voting across tab reloads or cleared storage; warns if persistent storage denied |
| **6** | Orderers and voters maintained as two separate lists | Unified member directory ("one vote per account") in Chronolog authority ([Spec 10 §2](10-MEMBER-CONSENSUS.md)) with timed `present` rights | Chronolog authority + `packages/runtime` | Single authority step manages membership; separate `voters.ts` proposal shim deleted |
| **8** | Payments signed twice (intent + outer log entry) | Carrier-free entries: kernel declares valid signers directly from entry bytes via `bound` / `about` | Chronolog batch programs + `crates/ledger` | Single ML-DSA-65 signature per single-payer payment (cuts wire size from ~17.4 KB toward ~3.5 KB) |

### 5.2 Spec 09 Least-Work & Consensus Architecture Targets

| Target | Now ([COSTS.md](COSTS.md) has what is measured) | Production target | Notes & architectural scope |
| :-- | :-- | :-- | :-- |
| **Single sequence for authority + ledger** | Separate authority closings (`quietMs = 0.5 s` floor under every batch) | Authority facts ordered at head of batch; zero `quietMs` floor | Eliminates dual-finality race conditions and redundant closing signatures |
| **Single fold & single sig check** | A payment is run when it arrives and again in the order its batch settles | 1 parallel ML-DSA-65 verification + 1 execution fold in settled order | Pre-settlement checks signature and reserves balance only; parallel worker verification |
| **Wire size & throughput** | 3.9 KB payload for a payment; 30 payments/s among 4 members on one machine, 25–64 ms CPU per payment and member | <= 3.5 KB/tx (carrier-free, binary payload); <= 1–10 ms CPU/tx, 100+ tx/s | Tracked continuously by `bench/rust-kernel.ts` and `bench/transfers.ts` |
| **Step-based orderer recovery** | Manual step replacement; flat 7-day wall-clock reorg cap | Online-day automatic reorg bound (7 active online days, <= 1 day credited per contact gap); loud UI recovery banner | Never rolls back silently; re-submits dropped transactions with identical `once` |
| **Omission / censorship resistance** | Unbuilt | **Flat member consensus ([Spec 10](10-MEMBER-CONSENSUS.md)) prevents omission/censorship by design — forced inclusion (FOCIL / precommit inclusion lists) is NOT needed and NOT a P0 target for flat member consensus.** | Forced inclusion remains strictly legacy/optional for committee-ordered (`settled-sequence`) ledgers only |
| **Sealed entries (MEV / privacy before ordering)** | Committee-ordered draft only | **Open research/design item for flat member consensus.** | Existing committee-ordered threshold-sealed entry design does **not** carry over directly to flat member consensus; requires a dedicated flat-consensus sealing design before implementation |

### 5.3 Spec 18 S1–S5 End-to-End Trust Closure

| Sentence | Current state | P0 closure deliverables | Verification |
| :-- | :-- | :-- | :-- |
| **S1** (Nothing leaves without shown consent, once each) | Proved for bare keys (`Window.lean`, `Review.lean`) | (1) Compile canonical `review` inside `crates/ledger` Wasm (single source of truth for wallet, page, approval window, Namlu); (2) Enforce signer ask-scoping (`forSigners`) so signatures speak only for named asks; (3) Enforce kernel-checked ask spend ceilings (`maxGives`) so review bounds any unknown contract; (4) Prove `crates/contracts/account` keeps its wish via Charon + Aeneas in Lean (`account.wasm` S1 closure) | `scripts/contracts.sh prove`, `conformance/review-parity.test.ts`, Lean theorem extending `Window.never_more_than_shown` to `account.wasm` and arbitrary bounded asks |
| **S2** (Displayed balance & finality are truthful) | `Finality.lean` (`TruthfulFinality`) proved for built apps | Thread authenticated `StateTree` root + finality tag (`final` / `settling` / `only here`) into every UI amount value rendered by Tendriller / `@chronolog/ui` | Lean `TruthfulFinality` + browser renderer tests |
| **S3** (Consent yields exact shown effect or nothing, and reports which) | `LoudDispute` and `HaltedOnDispute` proved | Wire `LedgerSession.dispute()` and `LedgerSession.stopped` into every wallet/page shell; verify reorg/late-refusal convergence across all built apps | `Finality.lean` + end-to-end dispute simulation |
| **S4** (Running page matches log's signed source & build) | Host serves unverified asset list; HTML mutated in transit | Release entry in log names derivation hash + exact file manifest; remove host HTML mutation; enforce CSP + Worker code pinning; ship `tendril verify` independent auditor | `tendril verify` passing against live pages; Guard/Worker isolation tests |
| **S5** (Deterministic reproducible build/run receipt) | OS receipt omits stdin/env/image/output hashes and caps paths at 64 | Complete OS derivation receipts recording full input/output digests and context (drive/env); extend Chronolog derivation key to include full context | Re-execution parity check + reproducible Wasm hash check (`pnpm wasm:check`) |

### 5.4 Spec 17 Lanes & Standing Orders

| Feature | Design rule ([Spec 17 §2](17-LAWS.md)) | P0 closure deliverables | Proved invariants |
| :-- | :-- | :-- | :-- |
| **Multi-lane laid rows** | A laid row may split into `1..=64` independent lane topics (`row/<laneId>`), each holding its share and identical `RowTerms`; the mark of the transaction that laid it tells a lane that is used up from one that is still to come | **Built:** `lanes: 2..=64` in the kernel, a take over several is all or nothing, and the kit picks a lane at random (`takeAcross`). "Up to so much" is one entry for each lane (Spec 17 §2) | `lanes_are_rows` (taking across lanes never pays less than taking from one row), `price_covers`, `always_leave` without contention |
| **Standing orders** | `{ lays, everyMs, fromMs, untilMs, device, instead }` in owner's account topic; callable by anyone once per period; `instead = true` reclaims unspent remainder of prior row atomically (agent purse top-up); missed periods do not accumulate unless opted in | **Built in two other forms** (Spec 17 §2): a laid row with `standing`, and a right with a `period` in the account program | `once_each` (never fires twice in one period), `only_owner_binds`, no retroactive drain after offline gap |

### 5.5 Spec 07, 12, 13, 15, 19 & `CORE.md` Remaining Closure Items

| Spec | Remaining P0 items | Required before real-value launch? |
| :-- | :-- | :-- |
| **Spec 07 (§8)** | The money book as a program of its own below the ledger's rules and above its contracts; the five sentences of §8.2 proved about it for any rules at all; home judges the book and the contracts alone; outside review of the watch and the dispute | **Yes** (no vault that goes by a watch holds real money before that) |
| **Spec 12 (§4–§9)** | The waiting time, `adopts` and `adopt` are built. An intent can name the only rules it is good under (`rules`). Missing: Lean proofs that a conversion keeps the ledger and that vaults survive a change | **Yes** (required before first multi-user ledger upgrade) |
| **Spec 13 & Spec 15** | **Built or settled:** open jobs, messages between ledgers whose rows go, two presets for finality; running numbers are not needed ([Spec 15 §2](15-ONE-WAY-FOR-EACH-THING.md)). Missing: persons and their devices as rows of the kernel, which [`CORE.md`](../CORE.md) would rather have as a program | **Yes** for production multi-device personal ledgers |
| **Spec 19** | Route Tendriller's own device/people management window through the Guard | No |
| **`CORE.md`** | Convergence benchmark proving the stock account program has zero size/latency regression against bare key payments; act-by-act migration verification ensuring zero Spec 13 capabilities are lost; multi-topic TLA+ model with hostile writers and timed-out rounds | **Yes** before collapsing device tables into unified writer rows |

---

## 6. Verification & Release Gate

No production release may ship until:

1. `pnpm check:all` passes cleanly with zero skipped/todo/empty tests, zero Lean warnings/sorries, only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), Aeneas proofs re-checked over live Rust source, reproducible Wasm hashes pinned in `crates/modules.sha256`, and all TLC models matching expected verdicts.
2. The benchmarks of `bench/` were run on the pinned build and [`COSTS.md`](COSTS.md) says what they gave, and `conformance/work.test.ts` shows that no entry takes more of the runner than its bytes let one expect.
