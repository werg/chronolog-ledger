# 20 — Foundation Completeness: Production Closure Blueprint

**Status:** what is missing before a ledger holds real value (26 December 2026, last gone through on 27 December). **Built:** what work costs (§2.5) and the size of a checkable step (§4). How changes of the rules wait is [Spec 12 §4](12-CHANGING-THE-PROGRAM.md). The rest is the list in §5.

> **Owns** `Fees` and `EntryPays` (Strict Ledger CBOR).

---

## 1. Purpose

The core of the ledger is there: one kernel in Rust (`crates/ledger`) and its independent model in Lean, state trees of Chronolog, rows that say how they may leave, contracts on proved bases, disputes between ledgers, and interfaces with proofs (`formal/ui`, `formal/pay`). §5 lists what is still missing across the other specs, and what has to hold for each to count as done.

All schemas follow the Strict Ledger CBOR profile ([Spec 00 §2.3](00-CHRONOLOG-REFACTORS.md)).

---

## 2. Canonical Schemas Owned by Spec 20

*§2.1 to §2.4 described records for announcing a change of the rules, converting a state in pieces and bounding a step, which only a copy of the waiting time in the kit used. All three are done where they are enforced: a waiting change is a proposal of Chronolog's authority (Spec 12 §4), a conversion is its message `adopt` (Spec 12 §5), and the bound is counted by the kernel (§4).*

### 2.5 `Fees`: what work costs

Every device of a ledger does the work of every entry. Where strangers can reach a ledger, or members have reason to write without end, its config says what that costs (`Config.fees`; null, the default: nothing). The rule is `crates/ledger/src/fees.rs`, and its model `formal/lean/ChronologLedger/Fees.lean` and `Enter.lean`.

```ts
interface Fees {
  to: Bytes32              // the account that gets what is paid
  asset: Bytes32           // what is paid with
  price: U256              // for each unit of work that is not free (> 0, and price × maxFuel < 2^128)
  share: null | {          // what each member of the log may cause for nothing
    units: U64             // so much work
    windowMs: U64          // in each window of this length, such as a day
    audience: string       // which of the log's audiences are its members (Chronolog's AUTHORITY_MODEL §2.10)
    lastsMs: U64           // for how long the ledger goes by what the log said of a member (at least three days)
  }
}
interface EntryPays {      // beside the transaction, in the entry's payload
  by: Bytes32              // whoever writes the entry
  most: U256               // more than this it never costs
  seat: null | { number: U32, opens: null | { slots: bytes, until: U32, cohort: U32 } }
  agreed: null | { by: Bytes32, number: U64, signature: bytes }   // who pays instead of the author
}
```

**Whoever enters a transaction pays for its work, or somebody who signed for that.** `by` has to be the author of the entry. Those who sign the transaction beside them have nothing to do with it, and their signatures say nothing of it. So a shop can enter what its customer signed, and pay for it.

**Somebody else pays by a signature that counts once.** The money of a page is often a passkey's, and the device that writes for it has none. Then `agreed.by` signs, by itself, `prefixed("chronolog-ledger/fee/v1", log ‖ framed domain ‖ transaction id ‖ most, 32 bytes with the highest first ‖ number, 8 bytes with the highest first)`. That holds for this transaction, at most so much, and one payment. The account of the payer keeps which numbers were used (`agreed`): the one after the highest, and one bit for each of the 64 before it. Free is every number from there to 63 further, and of those 64 each that wasn't used. All before them are gone. So several entries can be on their way at once and come in any order, one that never comes costs nothing, and nobody can bring one signature twice, also where the transaction was refused and could be tried again. Where the share is enough, nothing is due and no number is used. To check the signature counts 5,000 units.

**First the share, then money.** The work of an entry is what it counts ([Spec 03 §2.2](03-RESOURCES-AND-AUTHORITY.md)), which follows from its bytes. It comes off the member's share of the present window. What is beyond that costs `price` a unit, out of the balance of `by`, or of whoever agreed to pay. If that is more than `most`, or more than there is, the entry is refused before any contract runs. The share is a count of work and no money: nobody can hand it on, and what isn't used is gone.

**What it costs to be refused.** Checks that cost next to nothing come first: form, limits, time, whether it was carried out before, and whether it can be paid. What fails there costs nothing and leaves nothing. Of a stranger's entry the devices then keep nothing either (Chronolog's `BATCH_PROGRAMS.md`, "Keys without a right"). Of a member's they keep up to 256 a day that came to nothing, and past that no more than of a stranger's ("What members send" there). After that it has paid. A refusal undoes everything but the payment and the count of the share.

**Who is a member, the log says,** and not a key: anybody can make keys. An entry shows two rows of the log's own list of people, under a root that enough of the log's signers signed: the member's seat, and that their cohort is in `audience`. In `slots` it opens the two places of the seat that name this device and the cohort. That counts 20,000 units more, so the ledger remembers it in the account of this device (`seat`) for `lastsMs` from the time of that root, and later entries name only the seat's number. All devices of a person have one share. The signers sign anew once a day and can be late with it, so a config with less than three days for `lastsMs` is none.

**Who names a seat that isn't theirs is refused,** whatever they would pay. That is read in their own account, which they write anyway. So nobody can make a ledger read or lock what it keeps of another member, and entries of different people never wait for each other.

**Being a member may make work free, and never decides whose money moves.** Whoever leaves the log has no share after `lastsMs` at the latest. They keep all their money, and pay from it like everybody else. This is all that the ledger learns of the log's authority.

| Code | When | Stage |
| :-- | :-- | :-- |
| `fee:not_taken` | It pays, and this ledger takes nothing | 1 |
| `fee:not_offered` | It doesn't say who pays | 1 |
| `fee:not_by_author` | `by` didn't write the entry | 1 |
| `fee:not_agreed` | The signature of whoever is to pay instead is not on this | 1 |
| `fee:right_not_shown` | What it shows of the log doesn't make this device a member's | 1 |
| `fee:not_a_member` | It names a seat that the ledger doesn't know as this device's, or no longer | 1 |
| `fee:above_most` | It would cost more than `most` | 1 |
| `fee:not_covered` | Whoever pays has less than that | 1 |
| `fee:other_number` | Something is due, and the number of the signed fee was used, is gone or lies too far ahead | 1 |

The last four can change, so such an entry may be tried again. The others are for good.

What is paid goes to an account and is never destroyed: to destroy it would write the asset's supply with every entry, and no two could run side by side. A ledger that others can check (Spec 07) takes no fees. No ledger takes them in an asset that somebody can freeze ([Spec 13 §12](13-people.md)): the rules are refused with one.

**Proved** over the model, for every state and every entry (`EnterSound.lean`): it never costs more than `most`, and whoever pays wrote the entry or signed for just that (`never_dearer`); a signed fee is paid once, whatever the ledger goes through after it (`agreed_once`); a refusal leaves everything but the payment as it was (`refused_leaves_payment`); there is no work that nobody paid or had free (`no_work_unpaid`). What there is of each asset stays the same with fees too, over any history.

**In a session** (`LedgerSession`): `cost` says beforehand what an entry costs beyond the share, `submit` takes `most`, and without it only enters what is free. It shows the seat by itself, and again when half of `lastsMs` is over. `cost` also takes whose money it is. If that isn't this device's key, the answer has the number that they sign, and `submit` takes the signed `fee`. It picks one of the next 16, and none that this device already asked for, so that drafts of one device never meet and those of two devices rarely do. Where they do, the second is refused, costs nothing and has to be signed again. A `Wallet` says the cost to its person before they sign, and has them sign for it where another key enters it.

**In a page** the passkey pays, since the money is its own. The approval window shows the cost as a fact and signs just that amount in the same visit as the transaction. For what the page's own key signs, such as a payment out of an allowance, the window is opened only if it costs something, and signs the cost alone. An app without a passkey asks on a sheet of its own before its share is not enough.

**Entries that come to nothing.** A member who has neither share nor money can still write entries that are refused at once. Chronolog bounds that: past 256 entries of a person and day that came to nothing, their next ones are tried before they are kept, like those of a key without a right (its `BATCH_PROGRAMS.md`, "What members send"). In a private ledger its service can't tell whose came to nothing, and the limit is that of its rate.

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
| **1** | Page declares `module: null` and calls `register` / `setUp` / `bind` | Declarative `ledgerTopic(...)` in `domain.mjs`; host supplies `logId`, `domainId`, `creator` at `start`/`run`; genesis supports `CREATOR` and `thing[i]` symbolic principals | Chronolog host + `crates/ledger` + `packages/runtime` | Creating a page instantiates its ledger in genesis with zero post-setup calls; `register`/`setUp`/`ledgerPageTopics` removed |
| **2** | 14 bespoke page RPCs, no live queries, in-memory index | `ledger/read/1` batched queries + `ledger/rows/1` named change stream feeding local SQLite/IndexedDB materialized tables with live subscriptions and per-row finality tags | `crates/ledger` + `packages/page` + Tendriller SDK | Page queries join ledger balances/rows with app tables via SQL; live updates reflect provisional → final transitions; bespoke RPCs removed |
| **5** | Committee seats (`takeSeat`) work in Node only | Browser/Worker committee seat using `createCommitteeEngine`, origin-private `IndexedDB` (`durability: 'strict'`) co-locating seat key + journal, Web Lock single-tab exclusion, and committee frame relay over peer links | Chronolog 0.5+ + `packages/runtime` + `packages/page` | A browser tab holds a consensus seat without double-voting across tab reloads or cleared storage; warns if persistent storage denied |
| **6** | Orderers and voters maintained as two separate lists | Unified member directory ("one vote per account") in Chronolog authority ([Spec 10 §2](10-MEMBER-CONSENSUS.md)) with timed `present` rights | Chronolog authority + `packages/runtime` | Single authority step manages membership; separate `voters.ts` proposal shim deleted |
| **8** | Payments signed twice (intent + outer log entry) | Carrier-free entries: kernel declares valid signers directly from entry bytes via `bound` / `about` | Chronolog batch programs + `crates/ledger` | Single ML-DSA-65 signature per single-payer payment (cuts wire size from ~17.4 KB toward ~3.5 KB) |

### 5.2 Spec 09 Least-Work & Consensus Architecture Targets

| Target | Prototype baseline ([COSTS.md](COSTS.md)) | Production target | Notes & architectural scope |
| :-- | :-- | :-- | :-- |
| **Single sequence for authority + ledger** | Separate authority closings (`quietMs = 0.5 s` floor under every batch) | Authority facts ordered at head of batch; zero `quietMs` floor | Eliminates dual-finality race conditions and redundant closing signatures |
| **Single fold & single sig check** | ~1.8–2.1 folds and ~2.5–7.5 sig checks per payment per member | 1 parallel ML-DSA-65 verification + 1 execution fold in settled order | Pre-settlement checks signature and reserves balance only; parallel worker verification |
| **Wire size & throughput** | 17.4 KB/tx; ~6 tx/s (4 members, 167–174 ms CPU/tx) | <= 3.5 KB/tx (carrier-free, binary payload); <= 1–10 ms CPU/tx, 100+ tx/s | Tracked continuously by `bench/rust-kernel.ts` and `bench/transfers.ts` |
| **Step-based orderer recovery** | Manual step replacement; flat 7-day wall-clock reorg cap | Online-day automatic reorg bound (7 active online days, <= 1 day credited per contact gap); loud UI recovery banner | Never rolls back silently; re-submits dropped transactions with identical `once` |
| **Omission / censorship resistance** | Unbuilt | **Flat member consensus ([Spec 10](10-MEMBER-CONSENSUS.md)) prevents omission/censorship by design — forced inclusion (FOCIL / precommit inclusion lists) is NOT needed and NOT a P0 target for flat member consensus.** | Forced inclusion remains strictly legacy/optional for committee-ordered (`settled-sequence`) ledgers only |
| **Sealed entries (MEV / privacy before ordering)** | Committee-ordered draft only | **Open research/design item for flat member consensus.** | Existing committee-ordered threshold-sealed entry design does **not** carry over directly to flat member consensus; requires a dedicated flat-consensus sealing design before implementation |

### 5.3 Spec 18 S1–S5 End-to-End Trust Closure

| Sentence | Current state | P0 closure deliverables | Verification |
| :-- | :-- | :-- | :-- |
| **S1** (Nothing leaves without shown consent, once each) | Proved for bare keys (`Window.lean`, `Review.lean`) | (1) Compile canonical `review` inside `crates/ledger` Wasm (single source of truth for wallet, page, approval window, Namlu); (2) Enforce signer ask-scoping (`forSigners`) so signatures speak only for named asks; (3) Enforce kernel-checked ask spend ceilings (`maxGives`) so review bounds any unknown contract; (4) Prove `crates/contracts/account` keeps its wish via Charon + Aeneas in Lean (`account.wasm` S1 closure) | `scripts/contracts.sh prove`, `conformance/review-parity.test.ts`, Lean theorem extending `Window.never_more_than_shown` to `account.wasm` and arbitrary bounded asks |
| **S2** (Displayed balance & finality are truthful) | `Finality.lean` (`TruthfulFinality`) proved for built apps | Thread authenticated `StateTree` root + finality tag (`final` / `settling` / `only here`) into every UI amount value rendered by Tendriller / `packages/ui` | Lean `TruthfulFinality` + browser renderer tests |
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
| **Spec 07 (§3.2, §8.1–8.2)** | Chunked `adopt` step judging in `crates/ledger/src/judge.rs`; vault auto-follow on authority export (`>= 4 days` notice); home's own invariant reader (`read`/`place`) verifying conservation, owner signatures, and conversion preservation; external security audit of watch/dispute path | **Yes** (no watch-backed vault holds real money before §8.2 and external review) |
| **Spec 12 (§4–§9)** | The waiting time, `adopts` and `adopt` are built. An intent can name the only rules it is good under (`rules`). Missing: Lean proofs that a conversion keeps the ledger and that vaults survive a change | **Yes** (required before first multi-user ledger upgrade) |
| **Spec 13 & Spec 15** | **Built or settled:** open jobs, messages between ledgers whose rows go, two presets for finality; running numbers are not needed ([Spec 15 §2](15-ONE-WAY-FOR-EACH-THING.md)). Missing: persons and their devices as rows of the kernel, which [`CORE.md`](../CORE.md) would rather have as a program | **Yes** for production multi-device personal ledgers |
| **Spec 19** | Multi-party account provable app (`formal/ui`); route Tendriller's own device/people management window through the Guard; on-log `nanoda` second proof checker | **Yes** for multi-party governance UIs and defense-in-depth proof checking |
| **`CORE.md`** | Convergence benchmark proving the stock account program has zero size/latency regression against bare key payments; act-by-act migration verification ensuring zero Spec 13 capabilities are lost; multi-topic TLA+ model with hostile writers and timed-out rounds | **Yes** before collapsing device tables into unified writer rows |

---

## 6. Verification & Release Gate

No production release may ship until:

1. `pnpm check:all` passes cleanly with zero skipped/todo/empty tests, zero Lean warnings/sorries, only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), Aeneas proofs re-checked over live Rust source, reproducible Wasm hashes pinned in `crates/modules.sha256`, and all TLC models matching expected verdicts.
2. `bench/rust-kernel.ts` is executed on the pinned release Wasm build and its table replaces the legacy QuickJS figures in [`COSTS.md`](COSTS.md), confirming every operation stays under 500 instructions per fuel unit (`conformance/work.test.ts`).
