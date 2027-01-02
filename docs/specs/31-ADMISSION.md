# 31 · Identity Tree Admission Contract (`admission`)

**Status:** Contract, pure rules, Lean proofs, TLA+ model, and integration tests updated to the full Design T amendment (Unit T1 + T2 of Design T).
**Implementation:** Pure `#![no_std]` rules and Lean proofs in `crates/contracts/admission_rules` (`proof/AdmissionRulesProof.lean`); TypeScript bigint twin and shared vectors in `packages/kit/src/{admission-price.ts,admission-price.test.ts,admission.vectors.json}`; contract WebAssembly program in `crates/contracts/admission` (`src/{lib,state,asks}.rs`); 16-field `ShownZk` reader/writer in `crates/book/src/imports.rs` and `formal/lean/{ChronologLedger/Shown.lean,Oracle/Main.lean}`; TLA+ model and 6 law mutants in `formal/tla/AdmissionTree.{tla,cfg}` and `AdmissionTree-law{1,2,3,7,8,9}.cfg`; end-to-end and 2,000-ask randomized tests in `crates/rules/oracle/tests/admission.rs`.

---

## 1. Purpose and Boundary

`admission` is a Layer-3 WebAssembly ledger contract ([Spec 04](04-PROGRAMS.md)) that maintains a public tree of member **places** (one place per person for life, with `leave` and `return`), difficulty-adjusted supralinear admission pricing, exact-payment (`pays`) refundable voucher/guard bonds, `spill` and `fund` pool accounting, membership set rows (`sets/admitted`, `sets/counted`, `sets/tenured`), named and zero-knowledge (Z2) challenges with paid `appeal`, self-signed founders (`found`), strictly ordered governance decisions (`decide`), key recovery (`rekey`), and reversible two-step contract succession (`release`, `resume`, `import`, `finish`).

- **Separation of authority:** `admission` decides nothing about human truth, jury draws, or governance votes. Those run in a configured `judge` domain (recommended: a sibling domain `of: ["self", "gov"]` of the same log), whose final rows are proved via Chronolog's `shown` mechanism ([Spec 06](06-COMPOSITION-AND-MINIMAL-CORE.md)).
- **No currency assumptions:** `admission` requires only one non-freezable divisible asset (`!can_freeze(asset)`) and a base fee `b` in its smallest unit. Surplus pool funds above `poolMost` route to a configurable `sink` (an account or supply burn) when anybody sends `spill`.
- **Money stays untouched:** Nothing in `admission` can freeze, seize, or move funds from any account other than its own (`mine.me`). A struck person keeps full control of their accounts.
- **One kernel of proved math:** Every curve calculation (`lg`, `price`, `snapshot`, `excess`), exact payment split (`total_cost`, `admission_bond`), epoch/bucket turn (`epoch_of`, `matured_buckets`, `turn`), share split (`slash_held`, `slash_other_bond`, `complicit_parent_slash`, `deposit`), and place lifecycle transition (`fills`, `transition_place`, `return_place`, `state_after_bond_end`, `founder_offer_open`, `can_challenge`, `can_rekey`, `is_seasoned`, `is_counted`, `is_tenured`, `can_vouch`, `bond_releasable`, `voucher_penalty`, `double_earlier_penalty`, `silence_lapsed`, `child_bond_to_pool`) delegates to `crates/contracts/admission_rules`, whose 36 theorems are proved over that exact Rust source via Charon + Aeneas in `proof/AdmissionRulesProof.lean`.

---

## 2. Fixed Protocol Constants

Changed only by replacing the contract via `decide` (`succeed`) + `finish` + `release`:

| Constant | Value | Meaning |
| :--- | :--- | :--- |
| `Q` | `65536` (`2^16`) | Q16 fixed-point scale |
| `MAX_BASE` | `2^64 - 1` | Maximum base fee `b` |
| `MAX_EXPONENT_Q` | `40 * Q` | Maximum exponent `E(E+3)/2`; above refuses (`TOO_DEEP`) |
| `MAX_DEPTH` | `32` | Maximum tree depth (`1..=32`) |
| `MIN_FOUNDERS` / `MAX_BRANCHES` | `7` / `64` | Minimum founders before admissions open / maximum branches `R` |
| Children per place / fill | `4` / `1/2` | Layer capacity `c_d = max(4 e_{d-1}, 2 c_{d-1})`, `phi_d = min(1, 2 e_d / c_d)` |
| Free shape margins | `(2, 2, 3)` | `thin` (`-2`), `fat` (`-2`), `wide` (`-3`) |
| `BOND_MULTIPLE` | `2` | Minimum voucher bond `2 * fee` (adopter bond `2 * base`); overpayment goes to bond |
| `DEPOSIT_MULTIPLE` / `COOLING_DEPOSIT_MULTIPLE` / `APPEAL_DEPOSIT_MULTIPLE` | `2` / `8` / `4` | Minimum challenge (`2b` / `8b` cooling off) and appeal (`4b`) deposits |
| `COUNTED_EPOCHS` | `1` | Epochs from admission to `counted` |
| `RETURN_COOLDOWN_EPOCHS` | `1` | Minimum epochs after `return` before counted or vouching again |
| `SEASONING_EPOCHS` | `2` | Epochs from admission to seasoned (`fresh` ring buffer of 4 slots) |
| `FOUNDER_CLAIM_EPOCHS` | `2` | Epochs within which a named founder must claim their place via `found` |
| `TENURED_EPOCHS` | `13` | Epochs to bond maturity, `tenured`, and silence lapse |
| `BAR_CARELESS_EPOCHS` | `6` | Vouching bar for `careless` voucher |
| `PENALTY_COMPLICIT_EPOCHS` | `13` | Out-of-sets penalty for `complicit` voucher and earlier `double` place |
| `COOLING_EPOCHS` | `6` | Post-clearance cooling-off period (`8 * base` deposit instead of `2 * base`) |
| `MAX_OPEN_CHALLENGES` / `MAX_ZK_SLOTS` | `3` / `3` | Open named challenges per place / Z2 slots per seat per epoch (`0..3`) |
| `EXPIRE_MS` | `26 * 7 * 86_400_000` | 26-week challenge timeout |
| `SUCCEED_NOTICE_MS` | `14 * 86_400_000` | Minimum 14-day notice for `succeed` decisions |
| `RESUME_WAIT_MS` | `7 * 86_400_000` | Wait before `resume` may cancel a stalled `closing` state |
| `MAX_IMPORT_BATCH` | `16` | Rows imported per `import` call (matches `book::ask::MAX_OF_ASK`) |

---

## 3. Canonical Schemas (Single Owner: Spec 31)

All records and choices use Strict Ledger CBOR ([Spec 00 §2.3](00-CHRONOLOG-REFACTORS.md)), with map keys sorted by `(byte_length, lexicographical)`. Because `choice!` places `"kind"` (length 4) first, every variant field key in a `choice!` sorts strictly after `"kind"`.

### 3.1 Enumerations and Primitives

- `PlaceStatus`: `"live" | "dormant" | "lapsed" | "left" | "struck"`
- `BondStatus`: `"held" | "back" | "slashed"`
- `VerdictOutcome`: `"struck" | "stays" | "silent" | "answered"`
- `VoucherTag`: `"fair" | "careless" | "complicit" | "none"`
- `PayRole`: `"inspector" | "juror" | "random"`
- `DecisionStatus`: `"done" | "void"`
- `Sink`: `{ kind: "account", owner: Id } | { kind: "destroy" }`
- `Ground`: `{ kind: "nobody" } | { kind: "double", other: u32 } | { kind: "taken" } | { kind: "name" }`
- `Challenger`: `{ kind: "named", place: u32 } | { kind: "zk", slot: u16 }`
- `FounderOpening`: `{ key: Id, who: Id, card: Id }`
- `FounderOffer`: `{ key: Id, card: Id, opening: bool, untilEpoch: u32 }`
- `PayCaps`: `{ juror: Amount, random: Amount, inspector: Amount }`
- `Judge`: `{ of: ShownFrom, prefix: Vec<PathStep> }` (`of != None`, `1 <= prefix.len() <= 16`)
- `ZkConfig`: `{ of: ShownFrom, verifier: Rc<str>, anchorPath: Vec<PathStep>, maxRootAgeMs: u64, countedCohortMask: u64 }` (`of != None`, `countedCohortMask.count_ones() == 1`, `maxRootAgeMs > 0`)

### 3.2 Opening and State Records

- `Opening`: `{ zk: Option<ZkConfig>, pay: PayCaps, base: Amount, sink: Sink, asset: Id, judge: Judge, epochMs: u64, founders: Vec<FounderOpening>, poolMost: Amount, predecessor: Option<Id>, configNoticeMs: u64 }`
- `Config` (at `b"config"`): `{ zk, pay, base, sink, asset, judge, begunMs, epochMs, poolMost, baseEpoch, baseEpochStart, configNoticeMs }`
- `TreeState` (at `b"tree"`): `{ x: u64, rows: u32, epoch: u32, means: Vec<u64>, places: u32, branches: u32, maxDepth: u16, lastDecision: u32, nextBranches: u32, judgeThroughMs: u64 }`
- `MoneyState` (at `b"money"`): `{ pool: Amount, bonds: Amount, deposits: Amount }`
- `ClosingState` (at `b"closing"`): `{ next: Id, sinceMs: u64 }`
- `EndedState` (at `b"ended"`): `{ atMs: u64, next: Id, total: Amount }`
- `ImportState` (at `b"importing"`): `{ from: Id, importedRows: u32 }`
- `SetEntry` (at `sets/{admitted,counted,tenured}/<key>`): `{ place: u32, sinceMinute: u32 }`
- `Place` (at `place/<u32 be>`): `{ fee, key, who, bond, card, case, open, size, depth, epoch, guard, state, branch, orphan, voucher, bondEpoch, bondState, complicit, confirmed, leftEpoch, barredUntil, silentSince, clearedUntil, admittedMinute, openChallenges, openingFounder, penalizedUntil }`
- `CaseRecord` (at `case/<32>`): `{ text, payer, place, ground, deposit, appealed, openedMs, reported, challenger }`

### 3.3 Governance-Shown Row Schemas

Every row shown from `judge` must appear under `[...judge.prefix, ...suffix]` in a `ShownPart` with `part.of == cfg.judge.of`, `part.zk == None`, `part.through_ms == Some(through_ms)`, and `through_ms >= tree.judge_through_ms`:

| Suffix | Schema |
| :--- | :--- |
| `["cases", caseId]` | `ShownVerdict { card, place, round, ground, newKey, newWho, finalMs, outcome, voucher, frivolous }` |
| `["first", caseId]` | `ShownFirstDecision { place, outcome, decidedMs, frivolous, appealUntilMs }` |
| `["inspect", caseId]` | `ShownInspect { place, ground, issuedMs }` |
| `["pay", caseId, to]` | `ShownPay { to, case, role, amount }` |
| `["decision", n (4B be)]` | `ShownDecision { what: DecisionWhat, decidedMs }` |

Where:
- `ConfigPatch`: `{ zk: Option<ZkConfig>, pay: Option<PayCaps>, base: Option<Amount>, sink: Option<Sink>, judge: Option<Judge>, clearZk: bool, poolMost: Option<Amount>, configNoticeMs: Option<u64> }`
- `DecisionWhat`: `{ kind: "config", patch: ConfigPatch } | { kind: "founder", founder: FounderOpening } | { kind: "succeed", next: Id }`

### 3.4 Asks (`Wish`)

Replaced asks (`config`, `succeed`, `finishImport`) are deleted. All 23 current asks:

| `kind` | Wire fields (after `"kind"`) | Required speakers |
| :--- | :--- | :--- |
| `"admit"` | `pays, newKey, newWho, voucher, cardHash` | voucher's `who`, `newWho`, `newKey` |
| `"turn"` | — | anybody |
| `"settle"` | `place` | anybody |
| `"leave"` | `place` | place's `who` |
| `"return"` | `place` | place's `who`, place's `key` |
| `"mark"` | `place` | anybody |
| `"adopt"` | `pays, guard, place` | guard's `who`, place's `who` |
| `"fund"` | `amount` | anybody (`keep`s `bonds + deposits + pool + amount`) |
| `"spill"` | — | anybody (sends `pool - poolMost` to `sink`) |
| `"challenge"` | `pays, text, payer, place, ground, sender` | `payer`, plus named challenger's `who` or Z2 `ShownZk` |
| `"verdict"` | `caseId` | anybody (with shown `cases/<caseId>`) |
| `"appeal"` | `pays, caseId` | case's `payer` (with shown `first/<caseId>`) |
| `"inspect"` | `caseId` | anybody (with shown `inspect/<caseId>`) |
| `"pay"` | `payee, caseId` | anybody (with shown `pay/<caseId>/<payee>`) |
| `"expire"` | `caseId` | anybody (at `atMs >= openedMs + EXPIRE_MS`) |
| `"rekey"` | `place, caseId, newKey, newWho` | `newWho`, `newKey` (with shown `answered` verdict) |
| `"decide"` | `number` | anybody (with shown `decision/<number>`) |
| `"found"` | `founder` (`who` Id) | founder's `who`, founder's `key` |
| `"release"` | — (to closing predecessor) | `closing.next` asked before it in the same entry (`finish`) |
| `"resume"` | — (to closing predecessor) | anybody (after `closing.sinceMs + RESUME_WAIT_MS`) |
| `"import"` | `rowKeys` (1..=16, to importing successor) | anybody (only while `importing` is set) |
| `"finish"` | — (to importing successor) | anybody (paired with predecessor's `release` in the same entry) |
| `"pruneMark"` | `mark` | anybody (once `usedEpoch < tree.epoch`) |

---

## 4. State Keys and Hash Preimages

Every state key fits well within `MAX_KEY_BYTES = 64`:

| Key | Length | Value |
| :--- | :--- | :--- |
| `config`, `tree`, `money`, `closing`, `ended`, `importing` | 4–9 B | Singleton meta CBOR records (not counted in `tree.rows` and not imported via `import`) |
| `place/<u32 be>` | 10 B | `Place` |
| `who/<32>`, `key/<32>` | 36 B | `u32` place number (permanent for every place ever made; moved only by `rekey`) |
| `kid/<u32 voucher be><u32 place be>` | 12 B | empty bytes `[]` |
| `layer/<u8 depth>` | 7 B | `Vec<u32>` seasoned filling counts per branch |
| `fresh/<u8 slot>/<u8 depth>` | 9 B | `Vec<u32>` unseasoned filling counts for `epoch % 4 == slot` |
| `founder/<32 who>` | 40 B | `FounderOffer` (dropped when claimed via `found`) |
| `case/<32>` | 37 B | `CaseRecord` |
| `taken/<32>`, `rekeyed/<32>` | 38–40 B | `u64` timestamp (once-only replay guards) |
| `decided/<u32 be>` | 12 B | `DecisionStatus` (`"done"` or `"void"`) |
| `tried/<32 next>` | 38 B | `u32` decision number that entered `closing` for `next` (prevents re-targeting an abandoned successor after `resume`) |
| `mark/<32>` | 37 B | `u32` epoch in which ZK mark was spent |
| `paid/<32>` | 37 B | `Amount` paid, keyed by `paid_digest(case, to)` |
| `sets/admitted/<32>`, `sets/counted/<32>`, `sets/tenured/<32>` | 45–46 B | `SetEntry` |

Domain-separated SHA-256 preimages ([Spec 00 §2.2](00-CHRONOLOG-REFACTORS.md)):

- `chronolog-ledger/admission/case/v1` over `txId[32] ‖ place[4 be]`
- `chronolog-ledger/admission/paid/v1` over `caseId[32] ‖ to[32]`
- `chronolog-ledger/admission/challenge-scope/v1` over `contractId[32] ‖ epoch[4 be] ‖ slot[1]`
- `chronolog-ledger/admission/challenge-purpose/v1` over `place[4 be] ‖ text[32] ‖ payer[32] ‖ CBOR(ground)`

---

## 5. Exact Lifecycle, Payment, Governance, Succession, and ZK Rules

### 5.1 Bonds, Leaving, Returning, Silence, and Orphans (Design T §3.3.1)

1. **`open` follows `BondStatus::Held` alone.** It increments on `admit` (voucher) and `adopt` (guard), and decrements only when that bond transitions to `Back` or `Slashed`. A half-slashed bond on a complicit voucher's parent stays `Held` with its remaining sum and keeps counting in `open`.
2. **Lapsed recovery:** A `Lapsed` place answering a case (`answered` or `rekey`) returns to `Live`, re-enters `size` and layer counts without posting a new bond, and qualifies for `counted` and `tenured` immediately by admission age.
3. **Leaving preserves bond responsibility:** `leave` removes the place from `size`, layer counts, and all `sets/*`, and records `leftEpoch = Some(epoch)`, while leaving any `Held` bond in `open` until maturity or slash. While the bond is `Held`, the left place may still be challenged or inspected; once no bond is `Held`, challenges are refused until it comes back.
4. **One place per person for life (`return`):** `who/<w>` and `key/<k>` remain bound to a place across `Left`, `Lapsed`, and `Struck` (only `rekey` moves them), so neither account can be admitted again.
   - `return { place }`, spoken by `who` and `key`, brings a `Left` place back to `Live` at no fee (unless a case is open or `silentSince` is set), re-entering `size`, layer/fresh counts, and `sets/admitted`. Depth, voucher, `complicit`, `barredUntil`, and `penalizedUntil` stay.
   - Time away counts for nothing: `away = epoch - leftEpoch` is added to `epoch` and, if `bondState == Held`, to `bondEpoch`.
   - Counted/vouching resumes no earlier than the next epoch: `barredUntil` and `penalizedUntil` are raised to at least `epoch + 1` (never shortened).
   - If a held bond ends while the place is `Left` (paid back by `settle`, slashed by a bad poster in `mark`/`settle`, or forfeited after 13 epochs of silence), the place becomes `Lapsed`, refusing `return` so it may return only by being met (`answered`/`rekey`).
   - `leave` on a `Lapsed` place only drops `sets/admitted` and keeps the place `Lapsed`.
   - In a case against a `Left` place, `stays` clears silence and leaves the place `Left`; `answered` and `rekey` bring it back to `Live` immediately.
   - `double` may name any earlier place (`other < place`), including `Left` and `Struck` places; if the earlier place is `Struck`, it is left untouched.
5. **Silence cannot be escaped by leaving:** `leave` is refused while `Dormant`. If a `Left` place is `silent` in a case, it remains `Left` with `silentSince` set, blocking bond release until `stays`/`answered` clears silence or 13 epochs pass and `settle` forfeits the bond to the pool and moves it to `Lapsed`.
6. **Single reward:** At most one reporter reward (`floor(bond / 2)`) is ever paid, solely from a struck place's own `Held` bond in a reported challenge. Every other slashed bond or half-bond goes whole to the pool. The half of the bond behind a complicit voucher is taken by the first `complicit` finding against them and by no later one.
7. **Bounded child slashing:** Bonds posted by a `Struck` or `Complicit` place are slashed one child at a time by `mark`, `settle` (checked before any release), or `adopt`.
8. **Odd-amount rounding:** Reporter reward, frivolous challenged compensation, and complicit parent slash all round down (`n / 2`); the pool or remaining held bond receives `n - n / 2`, so every split conserves the exact sum.
9. **Silence of a lapsed place:** a `silent` verdict on a `Lapsed` place closes the case (deposit back) and changes nothing else.

### 5.2 Exact Payment (`pays`), `spill`, `fund`, and Paid `appeal` (§3.2, §4.2)

- Every ask bringing money (`admit`, `adopt`, `challenge`, `appeal`) names `pays`. All of `pays` goes to the contract (`want(me, asset, pays)`). If signers' own `gives` in `Question.gives` to `me` in `asset` exceed `pays`, the ask refuses (`OVERPAID`).
- Any surplus above the minimum stays in the refundable share: `bond = pays - fee` on `admit` (requiring `pays >= 3 * fee`), `bond = pays` on `adopt` (`pays >= 2 * base`), `deposit = pays` on `challenge` (`pays >= 2 * base`, or `8 * base` during cooling-off) and `appeal` (`pays >= 4 * base`).
- `admit` puts the whole `fee` into `pool`. Anybody may send `spill {}` whenever `pool > poolMost` to transfer `pool - poolMost` to `sink` (`To::Account` or `To::Supply` burn).
- Money arriving outside an ask's `pays` (e.g., overpaid by an account program) or concurrently is pulled into `pool` by `fund { amount }`, which requires `q.mine(&mine.me, &cfg.asset)` and asks the book to `keep(asset, bonds + deposits + pool + amount)` rather than demanding a new `want`.
- For an open paid challenge, after `judge` publishes `first/<case>` with `outcome == stays`, the case's `payer` (who speaks also for an unnamed Z2 challenger) may send `appeal { pays, case }` up to `appealUntilMs` with `pays >= 4 * base`. `pays` is added to `case.deposit`, `case.appealed` becomes `true`, one combined deposit shares one fate on `verdict`/`expire`, and `verdict` refuses `round == 1` once appealed.

### 5.3 Self-Signed Founders (`found`) and Ordered Governance (`decide`) (§1.2, §6.4)

- **Founders sign:** A fresh opening writes only `founder/<who> { key, card, opening: true, untilEpoch: 2 }` rows (7..=64 distinct founders). A governance `founder` decision writes `founder/<who> { key, card, opening: false, untilEpoch: epoch + 2 }`. Each founder claims their place via `found { founder: who }` spoken by both `who` and `key` within 2 epochs (`epoch < untilEpoch`), subject to `< 64` branches and neither `who` nor `key` ever having had a place. `admit` is refused (`TOO_FEW_FOUNDERS`) until at least 7 founders have taken their places. Opening founders are tenured at once; later founders after 13 epochs. `R` (`tree.branches`) grows to `tree.nextBranches` at the next epoch turn.
- **Ordered governance:** Non-case governance instructions form a single numbered sequence `decision/<n>` (`n = 1, 2, 3, …`, 4-byte big-endian) executed strictly in order (`n == tree.lastDecision + 1`). Notice is computed by the contract: `cfg.configNoticeMs` for `config` and `founder`, and `max(cfg.configNoticeMs, 14 days)` for `succeed`.
- **Void decisions:** A decision that cannot be decoded or whose content is invalid against current state (including `base == 0`, `base > MAX_BASE`, `base` more than 2× from current `cfg.base`, `clearZk && zk.is_some()`, invalid `judge`/`zk`/`sink`/`pay`, or re-targeting an already-tried successor) is recorded as `decided/<n> = "void"` and consumes `n` so later decisions are never blocked. A `base` change within 2× of current `cfg.base` but more than 2× from `cfg.baseEpochStart` is *not* void: it refuses (`BASE_STEP_TOO_LARGE`) and waits for the next epoch turn. When `judge` changes, `lastDecision` continues unchanged under the new `judge` and `judgeThroughMs` resets to `0`.

### 5.4 Two-Step Reversible Succession (`release`, `resume`, `import`, `finish`) (§6.4)

1. `decide` with `DecisionWhat::Succeed { next }` (after at least 14 days notice) writes `tried/<next>` and `closing { next, sinceMs }`. While closing, the old contract refuses every ask except `release` and `resume` (`CLOSING`) and keeps all of its money.
2. `next` begins with `predecessor: Some(old)` reading `closing`, `tree`, `money`, and `config` from `old`. It verifies `closing.next == next` and `old_cfg.asset == o.asset`, adopts `config`, `tree` (preserving `rows` and `lastDecision`), and `money`, writes `importing { from: old, importedRows: 0 }`, and holds no money. With the same `epochMs` it keeps `begunMs`; with another `epochMs` it sets `begunMs = atMs - epoch * epochMs` so epoch numbers neither jump nor stall.
3. Anybody sends `import { rowKeys }` (1..=16 non-meta keys per call) until `importedRows == tree.rows`.
4. **Atomic handover:** One entry asks first `next: finish {}`, then `old: release {}` (with both accounts' balances in `deal.from` when `total > 0`). `next` checks `importedRows == tree.rows`, verifies `old` is asked `release` after it in `q.asks`, asks the book to `keep(asset, total)` (which counts money arriving at an account with no prior balance row), sets `agrees: To([old])`, and drops `importing`. `old` checks `q.speaks(next)`, pays `total` to `next`, drops `closing`, and writes `ended { atMs, next, total }`.
5. **Reversal (`resume`):** If handover has not happened after 7 days (`atMs >= closing.sinceMs + RESUME_WAIT_MS`), anybody may send `resume {}` to `old`, dropping `closing` so `old` resumes normally. The abandoned `next` can never finish (and `tried/<next>` voids any accidental retry targeting the same `next`).

### 5.5 16-Field Checked ZK Proof Format (`ShownZk`, U-B)

Chronolog's runner (`batch-messages.ts`, `@chronolog/peer-session >= 0.23.0`) delivers 16 fields in `fact.shown[].zk`, adding `secretBeforeMinute` and `memberSinceMaxMinute` to the earlier 14. Both `crates/book/src/imports.rs` (`ShownZk`, `read_part`, `write_part`) and `formal/lean/{ChronologLedger/Shown.lean,Oracle/Main.lean}` enforce all 16 fields strictly and reject truncated 14-field or unknown-field maps as malformed.

For an unnamed Z2 `challenge`, `admission` requires:
- `cfg.zk == Some(zk_cfg)` (switched off when `None` per DECISIONS D2);
- `part.of == zk_cfg.of`, `part.through_ms == Some(through_ms)`, `q.at_ms <= through_ms + zk_cfg.max_root_age_ms`;
- `zk.verifier == zk_cfg.verifier`, `zk.shape == "lasting"`, `zk.anchor_path == zk_cfg.anchor_path`;
- `zk.cohorts_mask.count_ones() == 1 && zk.cohorts_mask == zk_cfg.counted_cohort_mask`;
- `zk.scope == challenge_scope(me, epoch, slot)` (`slot < 3`), `zk.purpose == challenge_purpose(place, ground, text, payer)`;
- `zk.secret_before_minute <= 0xffff_ffff` (and `<= valid_at_minute` when `< 0xffff_ffff`), same for `zk.member_since_max_minute`;
- `zk.mark != 0^32` and `mark/<mark>` unused.

---

## 6. Laws and Verification

The nine laws of `admission` (Design T §6.4):

1. **Solvency & bond uniqueness:** `balance >= bonds + deposits + pool`, and every unit of a bond is paid back or slashed once and never both.
2. **Exact tree & bond counts:** `size` of every place equals the count of filling (`Live` or `Dormant`) places in its subtree (itself included); `open` equals the count of `Held` bonds it posted; `layer` and `fresh` buckets sum to exact seasoned and unseasoned filling counts.
3. **Permanent unique identity:** One `who` and one `key` lead to one place, whatever its state (`Live`, `Dormant`, `Lapsed`, `Left`, `Struck`), and every place ever made has both. Only `rekey` changes them.
4. **Sound `counted` set:** Every row in `sets/counted` belongs to a place that is `Live`, at least 1 epoch old (or a founder), unpenalized, and not a marked orphan.
5. **Account isolation:** The contract never moves money from any account other than its own.
6. **Immutable topology:** `depth`, `voucher`, and `branch` of a place never change after creation.
7. **Monotonic penalties:** No ask makes a penalty shorter or clears `complicit`: `complicit` is never unset, and `barredUntil` and `penalizedUntil` never fall.
8. **Safe succession:** While the contract has not ended, its money stays in its own account; once it has ended, its successor is live with all of its rows and all of its money.
9. **Verdict-gated punishment:** No place is `Struck` without a shown `struck` verdict from `judge`, and no bond is `Slashed` except by a shown `struck` verdict, 13 epochs of silence begun by a shown `silent` verdict, or a poster struck/found complicit by a shown verdict.

**Verification artifacts:**
- **Lean 4 over Rust (`crates/contracts/admission_rules/proof/AdmissionRulesProof.lean`):** 36 theorems proving `price` monotonicity/totality, `total_cost` and `admission_bond` conservation, share conservation, monotonic `epoch_of`, `turn` equivalence to iterated single-epoch turns, `return_place` and `state_after_bond_end` laws, Law 7 penalty monotonicity (`voucher_penalty_monotone`, `double_earlier_penalty_monotone`), and every §3.3.1 transition and predicate law.
- **TLA+ (`formal/tla/AdmissionTree.tla`):** checks `Law1_Solvent`, `Law2_CountsExact`, `Law3_UniqueIdentity`, `Law7_PenaltiesStay`, `Law8_Succession` (closing, begin, import, release, and resume in any order), and `Law9_VerdictRequired` in both TLC and TLA-ts, with one mutant per law (`AdmissionTree-law{1,2,3,7,8,9}.cfg`) confirmed to violate its target invariant.
- **Rust integration & fuzzing (`crates/rules/oracle/tests/admission.rs`):** runs `admission.wasm` through the full 3-layer ledger across all 23 asks, every refusal in §6.4 and §3.3.1, exact `pays`/`spill`/`fund` (including `obedient` overpayment capture), `return`, `appeal`, `found`, ordered `decide` (including void decisions and two doublings in one epoch), 16-field `ShownZk` checks, atomic recouping, two-step `finish`+`release`/`resume` and unbeginnable successor recovery, and 2,000 randomized asks asserting all 9 laws followed by full handover.

---

## 7. Refusal Codes (`no:<n>`)

| Code | Name | Condition |
| :--- | :--- | :--- |
| `no:1` | `NOT_NAMED` | Missing contract balance or read key in deal |
| `no:2` | `MALFORMED` | Bad CBOR, out-of-range parameter, duplicate founder, invalid `double` target, or `import`/`finish` when not importing |
| `no:3` | `NOT_ALLOWED` | Missing required speaker signature/agreement, invalid `appeal` payer, or unpaired `release`/`finish` |
| `no:4` | `CAN_BE_FROZEN` | Opening asset has freeze bit set |
| `no:5` | `ENDED` | Contract has already ended via `release` |
| `no:6` | `IMPORTING` | Non-`import`/non-`finish` ask while successor is still importing rows |
| `no:7` | `NO_PLACE` | Place number does not exist |
| `no:8` / `no:9` | `WHO_TAKEN` / `KEY_TAKEN` | `who` or `key` already bound to a place (for life) |
| `no:10` | `CANNOT_VOUCH` | Voucher/guard ineligible (§1.3: unseasoned, open case, dormant, barred, or orphan) |
| `no:11` | `TOO_DEEP` | Depth > 32, branch cap > 64, or `E(E+3)/2 > 40*Q` |
| `no:12` | `PAYS_TOO_LOW` | `pays` below `3 * fee` (`admit`) or `2 * base` (`adopt`) |
| `no:13` | `EPOCH_NOT_MOVED` | `turn` called before next epoch |
| `no:14` | `NOTHING_TO_DO` | `settle`, `mark`, `spill`, `pruneMark`, or second `leave` on `Lapsed` has no effect |
| `no:15` | `CANNOT_LEAVE` | `leave` refused (open case, `Dormant`, `Left`, or `Struck`) |
| `no:16` / `no:17` | `NOT_ORPHAN` / `ALREADY_CONFIRMED` | `mark`/`adopt` target is not an orphan (or is `Left`/`Struck`) or is already confirmed |
| `no:18` | `CANNOT_CHALLENGE` | Open case, `Struck`, or `Left` with no held bond |
| `no:19` | `NOT_COUNTED` | Named challenger is not currently in `counted` |
| `no:20` | `TOO_MANY_CHALLENGES` | Named challenger has 3 open cases, or ZK `slot >= 3` |
| `no:21` | `DEPOSIT_TOO_LOW` | `pays` below required deposit (`2b`, `8b` cooling-off, or `4b` appeal) |
| `no:22`–`no:25` | `ZK_DISABLED`, `BAD_ZK`, `OLD_ZK_ROOT`, `MARK_USED` | Z2 proof rejected |
| `no:26`–`no:30` | `BAD_JUDGE`, `NOT_FINAL`, `STALE_ROOT`, `NOT_FOUND`, `ALREADY_TAKEN` | Judge shown row rejected, missing, or replayed, or unknown `founder` offer |
| `no:31`–`no:33` | `NO_CASE`, `CASE_MISMATCH`, `CANNOT_ANSWER` | Unknown case, mismatched place/ground, or `answered` on `Struck` |
| `no:34`–`no:36` | `ALREADY_PAID`, `PAY_OVER_CAP`, `POOL_SHORT` | Pool payout rejected (bonds/deposits untouched) |
| `no:37` | `TOO_EARLY` | `expire` before 26 weeks, `resume` before 7 days, or `pruneMark` in current epoch |
| `no:38`–`no:40` | `BAD_VERDICT`, `KEY_MISMATCH`, `CANNOT_REKEY` | `rekey` rejected, non-`stays` first decision on `appeal`, or round-1 `verdict` after `appeal` |
| `no:41`–`no:43` | `NOT_READY`, `BASE_STEP_TOO_LARGE`, `OVERFLOW` | Decision notice not over / `finish` missing rows, `base` > 2× from epoch start (waits for next epoch), or arithmetic overflow |
| `no:44` | `OVERPAID` | Signers' own `gives` in `Question.gives` to contract exceed `pays` |
| `no:45` | `CANNOT_RETURN` | `return` refused (not `Left`, open case, `silentSince` set, or `leftEpoch` unset) |
| `no:46` | `TOO_FEW_FOUNDERS` | `admit` refused before 7 founders have claimed their places via `found` |
| `no:47` | `TOO_LATE` | `found` after 2 epochs or `appeal` after `appealUntilMs` |
| `no:48` | `WRONG_DECISION` | `decide { number }` out of sequence (`number != lastDecision + 1`) |
| `no:49` / `no:50` | `CLOSING` / `NOT_CLOSING` | Ordinary ask while `closing`, or `release`/`resume` when not `closing` |
| `no:51` | `ALREADY_APPEALED` | Second `appeal` on a case already appealed |
