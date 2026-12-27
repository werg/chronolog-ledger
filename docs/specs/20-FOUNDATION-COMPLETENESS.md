# 20 — Foundation Completeness: Production Closure Blueprint

**Status:** Authoritative completeness specification and engineering blueprint (26 December 2026). **Built in this layer:** the pure `#![no_std]` upgrade timelock and static step-size base (`crates/contracts/upgrade`), canonical CBOR codecs, verifier, chunked adoption planner, and client posture summary (`packages/kit/src/upgrade.ts`), and the Rust Wasm kernel benchmark harness (`bench/rust-kernel.ts`). Everything else in §5 is the exact production closure matrix across Specs 00, 07, 09, 12, 13, 15, 17, 18, 19, [`CORE.md`](../CORE.md), and [`NATIVE.md`](../NATIVE.md).

> **Owns** `UpgradeNotice`, `AdoptionPlan`, `AdoptionChunk`, `StaticStepBound`, `Fees` and `EntryPays` (Strict Ledger CBOR; hash preimage tags `chronolog-ledger/upgrade-notice/v1` and `chronolog-ledger/adopt-chunk/v1`), the formal Spec 12 upgrade timelock transition law (`crates/contracts/upgrade`, `packages/kit/src/upgrade.ts`), and the parametric Spec 07 §7.2 static worst-case step-size formula.

---

## 1. Purpose

The prototype proved the core ledger architecture end-to-end: one Rust WebAssembly kernel (`crates/ledger`), Lean 4 differential parity, authenticated Chronolog state trees, rows with kernel-enforced terms, proved contract bases, law-governed admission, checked dispute watches, and provable UIs (`formal/ui`). What stands between that prototype and a production release holding real value is a finite, closed set of P0 gaps scattered across twelve specifications.

This specification closes those gaps in two ways:

1. **Concrete canonical schemas and pure state-machine laws** for the two highest-risk operational invariants: safe protocol upgrades ([Spec 12](12-CHANGING-THE-PROGRAM.md)) and neighbor-independent checkable step bounds ([Spec 07 §7.2](07-DISPUTES.md)).
2. **A single authoritative completion matrix** (§5) mapping every remaining P0 item across `NATIVE.md`, Spec 09, Spec 12, Spec 13, Spec 15, Spec 17, Spec 18, Spec 19, and `CORE.md` to exact deliverables, owning crates/packages, and verification criteria.

All schemas strictly obey the **Strict Ledger CBOR profile** ([Spec 00 §2.3](00-CHRONOLOG-REFACTORS.md)): deterministic RFC 8949 encoding, text keys sorted by length then bytewise, zero floats, zero negative integers, `U64` as canonical unsigned integer, `U256` as `bstr(32)` big-endian, 32-byte digests/identifiers as `bstr(32)`, strictly post-quantum (ML-DSA-65, ML-KEM-768, SHA-256, BLAKE3).

---

## 2. Canonical Schemas Owned by Spec 20

### 2.1 Hash Preimage Registry Additions

All digests use `prefixedHash(tag, ...parts) = SHA-256(asciiTag ‖ parts)` ([Spec 00 §2.2](00-CHRONOLOG-REFACTORS.md)):

| Artifact | Preimage tag | Input |
| :-- | :-- | :-- |
| `upgradeNoticeHash` | `chronolog-ledger/upgrade-notice/v1` | `encodeLedgerCbor(UpgradeNotice)` |
| `adoptChunkHash` | `chronolog-ledger/adopt-chunk/v1` | `encodeLedgerCbor(AdoptionChunk)` |

### 2.2 `UpgradeNotice`

Canonical record announcing a completed authority upgrade proposal waiting out its `noticeMs` period ([Spec 12 §4](12-CHANGING-THE-PROGRAM.md)):

```ts
interface UpgradeNotice {
  logId: Bytes32          // bstr(32): Chronolog log identifier
  domainId: string        // text(1..128): ledger domain identifier
  fromProgram: Bytes32    // bstr(32): current bound module contentRef
  toProgram: Bytes32      // bstr(32): target module contentRef
  configHash: Bytes32     // bstr(32): SHA-256 of canonical target LedgerConfig
  currentNoticeMs: U64    // uint: noticeMs in force when this change was accepted
  nextNoticeMs: U64       // uint: noticeMs that will govern subsequent changes
  sealAfter: boolean      // bool: if true, permanently seals upgrades upon activation
  announcedMs: U64        // uint: authoritative batch/authority completion time (ms)
  effectiveMs: U64        // uint: announcedMs + currentNoticeMs (saturating u64)
}
```

### 2.3 `AdoptionChunk` and `AdoptionPlan`

Canonical records for bounded, topic-by-topic state conversion during a `converts` upgrade ([Spec 12 §5](12-CHANGING-THE-PROGRAM.md), [Spec 07 §3.2](07-DISPUTES.md)):

```ts
interface AdoptionChunk {
  fromProgram: Bytes32        // bstr(32): previous module contentRef
  toProgram: Bytes32          // bstr(32): new module contentRef
  fromConfigHash: Bytes32     // bstr(32): hash of previous LedgerConfig
  toConfigHash: Bytes32       // bstr(32): hash of new LedgerConfig
  topic: string               // text: topic name (or "$topics" for final top-tree merge pass)
  oldRoot: Bytes32            // bstr(32): topic root before conversion
  newRootBefore: Bytes32      // bstr(32): topic new root accumulated prior to this chunk
  cursor: Uint8Array | null   // bstr | null: resume key inside topic; null at start
  rowLimit: U32               // uint: maximum rows converted by this chunk (>= 1)
  stepsLeft: U32              // uint: strictly decreasing counter, 1 <= stepsLeft <= 2^20
  effectiveMs: U64            // uint: upgrade effectiveMs carried by all pieces
}

interface AdoptionPlan {
  fromProgram: Bytes32
  toProgram: Bytes32
  fromConfigHash: Bytes32
  toConfigHash: Bytes32
  mode: 'same' | 'converts'   // text: matches `about.adopts` entry
  topicCount: U32             // uint: number of topics covered
  totalRows: U64              // uint: total rows across topics
  maxRowsPerChunk: U32        // uint: per-chunk row cap (>= 1)
  maxSteps: U32               // uint: total chunks (0 for 'same', <= 1_048_576 for 'converts')
  chunks: AdoptionChunk[]     // array: ordered topic-by-topic (UTF-8 sorted), then top-tree merge
}
```

**Invariants:**
- Every `AdoptionChunk` is a checkable leaf in the new claim's steps tree with timestamp `effectiveMs`; no user transaction may stand between chunks.
- `stepsLeft` starts at `maxSteps` (`<= 2^20 = 1_048_576`) and strictly decreases by 1 on each consecutive chunk down to `1` on the final chunk.
- Topics are sorted strictly by UTF-8 byte order so every replica and every dispute judge derives the exact same chunk sequence without coordination.
- For `mode = 'same'`, `chunks` MUST be empty and `maxSteps = 0`.

### 2.4 `StaticStepBound`

Canonical witness-independent worst-case size report for a checkable step ([Spec 07 §7.2](07-DISPUTES.md)):

```ts
interface StaticStepBound {
  readsCount: U64        // uint: distinct read rows named by the transaction
  writesCount: U64       // uint: distinct write/add rows named by the transaction
  asksCount: U64         // uint: contract asks named by the transaction
  payloadBytes: U64      // uint: canonical payload byte length
  maxTreeDepth: U32      // uint: tree depth ceiling (default 256 for Chronolog StateTree)
  worstCaseBytes: U64    // uint: neighbor-independent upper bound in bytes
  maxBytes: U64          // uint: ceiling (MAX_CHECKABLE_STEP_BYTES = 524_288)
  checkable: boolean     // bool: true iff !overflowed && worstCaseBytes <= maxBytes
}
```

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

What is paid goes to an account and is never destroyed: to destroy it would write the asset's supply with every entry, and no two could run side by side. A ledger that others can check (Spec 07) takes no fees.

**Proved** over the model, for every state and every entry (`EnterSound.lean`): it never costs more than `most`, and whoever pays wrote the entry or signed for just that (`never_dearer`); a signed fee is paid once, whatever the ledger goes through after it (`agreed_once`); a refusal leaves everything but the payment as it was (`refused_leaves_payment`); there is no work that nobody paid or had free (`no_work_unpaid`). What there is of each asset stays the same with fees too, over any history.

**In a session** (`LedgerSession`): `cost` says beforehand what an entry costs beyond the share, `submit` takes `most`, and without it only enters what is free. It shows the seat by itself, and again when half of `lastsMs` is over. `cost` also takes whose money it is. If that isn't this device's key, the answer has the number that they sign, and `submit` takes the signed `fee`. It picks one of the next 16, and none that this device already asked for, so that drafts of one device never meet and those of two devices rarely do. Where they do, the second is refused, costs nothing and has to be signed again. A `Wallet` says the cost to its person before they sign, and has them sign for it where another key enters it.

**In a page** the passkey pays, since the money is its own. The approval window shows the cost as a fact and signs just that amount in the same visit as the transaction. For what the page's own key signs, such as a payment out of an allowance, the window is opened only if it costs something, and signs the cost alone. An app without a passkey asks on a sheet of its own before its share is not enough.

**Entries that come to nothing.** A member who has neither share nor money can still write entries that are refused at once. Chronolog bounds that: past 256 entries of a person and day that came to nothing, their next ones are tried before they are kept, like those of a key without a right (its `BATCH_PROGRAMS.md`, "What members send"). In a private ledger its service can't tell whose came to nothing, and the limit is that of its rate.

---

## 3. Spec 12 Upgrade Timelock Rules

The pure `#![no_std]` state machine in [`crates/contracts/upgrade/src/lib.rs`](../../crates/contracts/upgrade/src/lib.rs) and its TypeScript mirror in [`packages/kit/src/upgrade.ts`](../../packages/kit/src/upgrade.ts) enforce the exact Spec 12 §4 laws:

### 3.1 State

```rust
pub struct UpgradePolicy {
    pub notice_ms: u64,
    pub sealed: bool,
}

pub struct PendingUpgrade {
    pub program: [u8; 32],
    pub config_hash: [u8; 32],
    pub next_notice_ms: u64,
    pub seal_after: bool,
    pub announced_ms: u64,
    pub effective_ms: u64,
}
```

### 3.2 Transition Laws

1. **Propose (`propose_upgrade`):**
   - Refused (`Sealed`) if `policy.sealed == true`.
   - If a prior `pending` exists:
     - Refused (`ClockRegressed`) if `now_ms < pending.announced_ms`.
     - Refused (`PendingAlreadyEffective`) if `now_ms >= pending.effective_ms`: on `settled-sequence` the switch precedes all acts in the first batch at or after `effective_ms`, so the pending upgrade MUST activate first before any new proposal is judged under the new policy.
     - Otherwise (`pending.announced_ms <= now_ms < pending.effective_ms`), the prior pending upgrade is replaced and the waiting clock restarts cleanly from `now_ms`.
   - **Self-covering notice:** `effective_ms = now_ms.saturating_add(policy.notice_ms)`. Reducing `next_notice_ms` (even to `0`) or setting `seal_after = true` ALWAYS waits the full `policy.notice_ms` currently in force.
2. **Withdraw (`withdraw_upgrade`):**
   - Succeeds **if and only if** `now_ms < pending.effective_ms`.
   - At `now_ms == pending.effective_ms` or later, withdrawal is refused (`AlreadyEffective`).
3. **Activate (`activate_upgrade`):**
   - Refused (`Sealed`) if `policy.sealed == true`.
   - Refused (`NoticeNotHonored`) if `pending.effective_ms < pending.announced_ms.saturating_add(policy.notice_ms)` (defense in depth against tampered pending state).
   - Refused (`TooEarly`) if `now_ms < pending.effective_ms`.
   - Succeeds when `now_ms >= pending.effective_ms`, returning:
     `UpgradePolicy { notice_ms: pending.next_notice_ms, sealed: policy.sealed || pending.seal_after }`.
4. **Seal irreversibility:** `sealed` is monotone (`false -> true` only). Once `sealed == true`, neither `propose_upgrade` nor `activate_upgrade` can ever succeed again.
5. **No exemptions:** Emergency bug fixes wait the full `notice_ms` like any other change. A ledger that wants faster repairs declares a shorter `notice_ms` upfront and displays that posture prominently to holders.

### 3.3 Client Clock-Skew & Early-Switch Anomaly Alerts

Where a single orderer or a colluding `>= 2/3` committee controls batch timestamps, no in-log rule prevents them from backdating batches or preparing batches privately and revealing them only at `effectiveMs` ([Spec 12 §4](12-CHANGING-THE-PROGRAM.md)). Every client MUST therefore track local observation time:

- Record `firstSeenLocalMs` (monotonic/wall local clock) when a `PendingUpgrade` / `UpgradeNotice` is first observed.
- When activation is observed at `activatedLocalMs`, run `detectEarlyActivation`:
  1. **`notice_truncated` (critical):** `notice.effectiveMs < computeEffectiveMs(notice.announcedMs, notice.currentNoticeMs)` — protocol-level timelock violation.
  2. **`activated_before_local_notice` (critical):** `activatedLocalMs < firstSeenLocalMs` OR `(activatedLocalMs - firstSeenLocalMs) + clockSkewToleranceMs < notice.currentNoticeMs` — strong evidence of batch backdating, withheld announcement, or prolonged eclipse.
  3. **`late_observation_short_window` (warning):** `firstSeenLocalMs > notice.announcedMs + clockSkewToleranceMs` and remaining exit window before `effectiveMs` is shorter than `notice.currentNoticeMs`.
  4. **`vault_would_close` (critical):** `vaultMinNoticeMs !== undefined && notice.currentNoticeMs < vaultMinNoticeMs` (default 4 days, [Spec 07 §8.1](07-DISPUTES.md)).
- Clients MUST render upgrade posture (`describeUpgradePosture`) before deposit or signing: who may change the rules, whether `noticeMs` is trustworthy under the current governance/ordering combination (never trustworthy for a single owner alone or single orderer), whether `noticeMs == 0`, whether the rules are sealed, and whether a known release label applies.

---

## 4. Spec 07 §7.2 Static Worst-Case Step-Size Bounding

A checkable ledger MUST bound every step's dispute proof size at **512 KiB** (`MAX_CHECKABLE_STEP_BYTES = 524_288`) using a formula that is **strictly independent of tree neighbors and mutable row contents**, so a hostile committee cannot pad neighboring keys to force a user's exit request over the bound (`bounds:not_checkable`).

### 4.1 Parametric Formula Aligned to `crates/ledger/src/size.rs`

Constants:

| Constant | Value | Meaning |
| :-- | --: | :-- |
| `MAX_CHECKABLE_STEP_BYTES` | `524_288` | 512 KiB ceiling (`crates/ledger/src/size.rs::BOUND`) |
| `HASH_BYTES` | `32` | BLAKE3 / SHA-256 sibling hash size per tree level |
| `DEFAULT_MAX_TREE_DEPTH` | `256` | Chronolog `StateTree` maximum bit-prefix depth |
| `ROW_FIXED_OVERHEAD_BYTES` | `838` | Leaf framing + private state place key (122 B); at depth 256: `256 * 32 + 838 = 9_030` (`size.rs::ROW`) |
| `TOPIC_FIXED_OVERHEAD_BYTES` | `1_108` | Topic name + root before/after + top key; at depth 256: `256 * 32 + 1_108 = 9_300` (`size.rs::TOPIC`) |
| `MAX_ROW_VALUE_BYTES` | `4_099` | Largest mutable row value (`MAX_VALUE_BYTES + 3`, `Table::State` in `size.rs`) |
| `ONCE_MARK_VALUE_BYTES` | `40` | Largest `once` mark row (`Table::Marks` in `size.rs`) |
| `THING_PROGRAM_VALUE_BYTES` | `66` | Thing program / `program \|\| laws` binding (`size.rs`) |

For `(reads_count, writes_count, asks_count, payload_bytes, max_tree_depth)`:

```text
row_path      = max_tree_depth * 32 + 838               // 9,030 at depth 256
topic_path    = max_tree_depth * 32 + 1,108             // 9,300 at depth 256
once_overhead = topic_path + 2 * row_path + 40          // 27,400 at depth 256
read_unit     = row_path + 4,099                        // 13,129 at depth 256
write_unit    = topic_path + row_path + 4,099           // 22,429 at depth 256
ask_unit      = 2 * topic_path + 2 * row_path + 66      // 36,726 at depth 256

worst_case_bytes = payload_bytes
                 + once_overhead
                 + reads_count  * read_unit
                 + writes_count * write_unit
                 + asks_count   * ask_unit

checkable = !overflowed && worst_case_bytes <= 524_288
```

### 4.2 Required Invariants

1. **Tree-neighbor independence:** `worst_case_bytes` is a pure function of `(reads_count, writes_count, asks_count, payload_bytes, max_tree_depth)`. No state query, sibling count, or neighboring key prefix enters the calculation.
2. **Conservative upper bound over `size.rs`:** At `max_tree_depth = 256`, `row_path == size::ROW (9,030)` and `topic_path == size::TOPIC (9,300)` to the byte, and every read/write is charged `MAX_ROW_VALUE_BYTES (4,099)` — which dominates every non-program table (`Balances = 17`, `Marks = 40`, `Devices = 64`, `Supply = 138`, `Definitions = 444`, `Rows = 722`, `State = 4,099`). Program bytes brought by the transaction are already inside `payload_bytes`; existing on-ledger program bytes are fixed by content hash and added separately when judging an ask.
3. **Overflow safety:** All multiplications and additions use checked `u64` arithmetic; any overflow sets `overflowed = true`, `worst_case_bytes = u64::MAX`, and `checkable = false` (fail-closed).
4. **Monotonicity:** Increasing any of `reads_count`, `writes_count`, `asks_count`, `payload_bytes`, or `max_tree_depth` never decreases `worst_case_bytes` and never turns `checkable` from `false` to `true`.
5. **Lean closure target:** Add `size` accounting to `formal/lean/ChronologLedger` and prove the four Spec 07 §7.2 theorems: (a) honest witness `<=` static bound, (b) neighbor independence, (c) read-set completeness (two states agreeing on counted rows give identical outcomes), and (d) state-invariant checkability for every acceptable transaction.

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
| **Multi-lane laid rows** | A laid row may split into `1..=64` independent lane topics (`row/<laneId>`), each holding its share and identical `RowTerms`; lane id embeds creation date so post-closing absence proves exhaustion | Kernel support for `lanes: 1..=64` on lay, `up_to` (partial multi-lane fill with refund) and `all_or_nothing` take modes, SDK random lane picker in `packages/kit/src/rows.ts` | `lanes_are_rows` (taking across lanes never pays less than taking from one row), `price_covers`, `always_leave` without contention |
| **Standing orders** | `{ lays, everyMs, fromMs, untilMs, device, instead }` in owner's account topic; callable by anyone once per period; `instead = true` reclaims unspent remainder of prior row atomically (agent purse top-up); missed periods do not accumulate unless opted in | Pure `#![no_std]` standing-order base + kernel execution path + SDK helpers; reserves amount against creating device's daily limit | `once_each` (never fires twice in one period), `only_owner_binds`, no retroactive drain after offline gap |

### 5.5 Spec 07, 12, 13, 15, 19 & `CORE.md` Remaining Closure Items

| Spec | Remaining P0 items | Required before real-value launch? |
| :-- | :-- | :-- |
| **Spec 07 (§3.2, §8.1–8.2)** | Chunked `adopt` step judging in `crates/ledger/src/judge.rs`; vault auto-follow on authority export (`>= 4 days` notice); home's own invariant reader (`read`/`place`) verifying conservation, owner signatures, and conversion preservation; external security audit of watch/dispute path | **Yes** (no watch-backed vault holds real money before §8.2 and external review) |
| **Spec 12 (§4–§9)** | Chronolog upstream `noticeMs` in `DomainRecord`, effective-time batch cut, `about.adopts` + `adopt` host verb, foreign-module `judge` `needs`, historical module retention; `rules/<hash>` state topic and intent `rules` pinning (`chronolog-ledger/rules-only/v1`); Lean proofs of timelock, adoption preservation, and vault survival; TLA+ switch-point agreement model | **Yes** (required before first multi-user ledger upgrade) |
| **Spec 13 & Spec 15** | Persons & devices table (`people` / `devices`) with 4-byte monotonic running numbers replacing `charges0`/`charges1`/key numbers; asset freeze topic (`freezes/<id>`) with watch refusal for freezable bond assets; open jobs (`out/<receiver>/<id>`), value messages without expiry; collapse seven ordering presets into `members` and `agreed` | **Yes** for production multi-device personal ledgers and public fee-bearing ledgers |
| **Spec 19** | Multi-party account provable app (`formal/ui`); route Tendriller's own device/people management window through the Guard; on-log `nanoda` second proof checker | **Yes** for multi-party governance UIs and defense-in-depth proof checking |
| **`CORE.md`** | Convergence benchmark proving the stock account program has zero size/latency regression against bare key payments; act-by-act migration verification ensuring zero Spec 13 capabilities are lost; multi-topic TLA+ model with hostile writers and timed-out rounds | **Yes** before collapsing device tables into unified writer rows |

---

## 6. Verification & Release Gate

No production release may ship until:

1. `pnpm check:all` passes cleanly with zero skipped/todo/empty tests, zero Lean warnings/sorries, only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), Aeneas proofs re-checked over live Rust source, reproducible Wasm hashes pinned in `crates/modules.sha256`, and all TLC models matching expected verdicts.
2. `crates/contracts/upgrade` is verified by Charon + Aeneas in Lean proving timelock monotonicity, self-covering notice reduction, seal irreversibility, withdrawal cut-off, and `static_step_bound` monotonicity / overflow safety.
3. `bench/rust-kernel.ts` is executed on the pinned release Wasm build and its table replaces the legacy QuickJS figures in [`COSTS.md`](COSTS.md), confirming every operation stays under 500 instructions per fuel unit (`conformance/work.test.ts`).
