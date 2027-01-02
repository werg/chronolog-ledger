# 31 · Identity Tree Admission Contract (`admission`)

**Status:** Contract, pure rules, Lean proofs, TLA+ models, and integration tests updated to Design T (Unit T1 + T2, including non-locking config bounds, judge offer / `seat_judge`, and 10-minute clock guard; no successor contracts — the ledger's rules can exchange the program in place under [Spec 04 §6](04-PROGRAMS.md)).
**Implementation:** Pure `#![no_std]` rules and Lean proofs in `crates/contracts/admission_rules` (`proof/AdmissionRulesProof.lean`, 36 theorems); exported TypeScript client quote functions (`admissionPrice` in `packages/kit/src/index.ts`) and shared quote vectors in `packages/kit/src/{admission-price.ts,admission-price.test.ts,admission.vectors.json}`; contract WebAssembly program in `crates/contracts/admission` (`src/{lib,state,asks}.rs`); 16-field `ShownZk` reader/writer in `crates/book/src/imports.rs` and `formal/lean/{ChronologLedger/Shown.lean,Oracle/Main.lean}`; TLA+ model (`formal/tla/AdmissionTree.tla`), passing config (`AdmissionTree.cfg`), and 5 law mutants (`AdmissionTree-law{1,2,3,7,8}.cfg`); end-to-end and 2,000-ask randomized tests in `crates/rules/oracle/tests/admission.rs`.

---

## 1. Purpose and Boundary

`admission` is a Layer-3 WebAssembly ledger contract ([Spec 04](04-PROGRAMS.md)) that maintains a public tree of member **places** (one place per person for life, with `leave` and `return`), difficulty-adjusted supralinear admission pricing, exact-payment (`pays`) refundable voucher/guard bonds, `spill` and `fund` pool accounting, membership set rows (`sets/admitted`, `sets/counted`, `sets/tenured`), named and zero-knowledge (Z2) challenges with paid `appeal`, self-signed founders (`found`), strictly ordered non-locking governance decisions (`decide`), answer-first judge handoff (`seat_judge`), and key recovery (`rekey`).

- **Separation of authority:** `admission` decides nothing about human truth, jury draws, or governance votes. Those run in a configured `judge` domain (recommended: a sibling domain `of: ["self", "gov"]` of the same log), whose final rows are proved via Chronolog's `shown` mechanism ([Spec 06](06-COMPOSITION-AND-MINIMAL-CORE.md)).
- **No currency assumptions:** `admission` requires only one non-freezable divisible asset (`!can_freeze(asset)`) and a base fee `b` in its smallest unit. Surplus pool funds above `poolMost` route to a configurable `sink` (an account or supply burn) when anybody sends `spill`.
- **Money stays untouched:** Nothing in `admission` can freeze, seize, or move funds from any account other than its own (`mine.me`). A struck person keeps full control of their accounts.
- **No self-replacement:** `admission` has no successor contract mechanism. If a ledger's members want to change its program after launch, they give the ledger's rules the right to exchange the contract's program in place with notice ([Spec 04 §6](04-PROGRAMS.md), `changes` + `adopts`), keeping its account id, rows, and balances intact.
- **One kernel of proved math:** Every curve calculation (`lg`, `price`, `snapshot`, `excess`), exact payment split (`total_cost`, `admission_bond`), epoch/bucket turn (`epoch_of`, `matured_buckets`), share split (`slash_held`, `slash_other_bond`, `complicit_parent_slash`, `deposit`), non-locking config bound (`min_pool_most`, `pool_most_valid`, `epoch_ms_valid`, `config_notice_valid`, `zk_root_age_valid`), and place lifecycle transition (`transition_place`, `return_place`, `state_after_bond_end`, `founder_offer_open`, `can_challenge`, `can_rekey`, `is_seasoned`, `is_counted`, `is_tenured`, `can_vouch`, `bond_releasable`, `voucher_penalty`, `double_earlier_penalty`, `silence_lapsed`, `child_bond_to_pool`) delegates to `crates/contracts/admission_rules`, whose 36 theorems are proved over that exact Rust source via Charon + Aeneas in `proof/AdmissionRulesProof.lean`.

---

## 2. Fixed Protocol Constants

Changed only with the contract's program ([Spec 04 §6](04-PROGRAMS.md)):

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
| `COUNTED_EPOCHS` / `RETURN_COOLDOWN_EPOCHS` | `1` / `1` | Epochs from admission to `counted` / minimum epochs after `return` before counted or vouching |
| `SEASONING_EPOCHS` / `FOUNDER_CLAIM_EPOCHS` | `2` / `2` | Epochs to seasoned (`fresh` 4-slot ring) / window for a named founder to sign `found` |
| `TENURED_EPOCHS` | `13` | Epochs to bond maturity, `tenured`, and silence lapse |
| `BAR_CARELESS_EPOCHS` / `PENALTY_COMPLICIT_EPOCHS` / `COOLING_EPOCHS` | `6` / `13` / `6` | `careless` vouch bar / `complicit` & `double` set penalty / post-clearance cooling off |
| `MAX_OPEN_CHALLENGES` / `MAX_ZK_SLOTS` | `3` / `3` | Open named challenges per place / Z2 slots per seat per epoch (`0..3`) |
| `EXPIRE_MS` | `26 * 7 * 86_400_000` | 26-week challenge timeout |
| `MIN_EPOCH_MS` / `MAX_EPOCH_MS` | `1 d` / `56 d` | Allowed `epochMs` range (opening only; immutable) |
| `MIN_CONFIG_NOTICE_MS` / `MAX_CONFIG_NOTICE_MS` | `4 d` / `28 d` | Allowed `configNoticeMs` range |
| `MIN_ZK_ROOT_AGE_MS` / `MAX_ZK_ROOT_AGE_MS` | `1 h` / `14 d` | Allowed `zk.maxRootAgeMs` range |
| `MAX_CLOCK_AHEAD_MS` | `600_000` (`10 min`) | Maximum amount any shown root's `throughMs` may lead `q.at_ms` |
| `MAX_VERIFIER_BYTES` | `128` | Maximum byte length of `zk.verifier` |
| Case inspectors / jurors | `6` / `32` | Minimum `poolMost >= 6 * pay.inspector + 32 * pay.juror` (one case with appeal) |

---

## 3. Canonical Schemas (Single Owner: Spec 31)

All records and choices use Strict Ledger CBOR ([Spec 00 §2.3](00-CHRONOLOG-REFACTORS.md)), with map keys sorted by `(byte_length, lexicographical)`. Because `choice!` places `"kind"` (length 4) first, every variant field key in a `choice!` sorts strictly after `"kind"`. The module emits its `words` custom section ([Spec 04 §5.1](04-PROGRAMS.md)) via `contract::program!` and `contract::rows!` (`ROWS`), describing `Opening`, all 20 `Wish` asks (including `seatJudge`), and all 20 state-row prefixes (including `judge_offer` and `TreeState.baseEpochStart`) for the approval window.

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
- `ZkConfig`: `{ of: ShownFrom, verifier: Rc<str>, anchorPath: Vec<PathStep>, maxRootAgeMs: u64, countedCohortMask: u64 }` (`of != None`, `1 <= verifier.len() <= 128`, `1 <= anchorPath.len() <= 16`, `countedCohortMask.count_ones() == 1`, `1 h <= maxRootAgeMs <= 14 d`)

### 3.2 Opening and State Records

- `Opening` (immutable opening hashed into the contract account id): `{ zk: Option<ZkConfig>, pay: PayCaps, base: Amount, sink: Sink, asset: Id, judge: Judge, epochMs: u64, founders: Vec<FounderOpening>, poolMost: Amount, configNoticeMs: u64 }`
- `Config` (at `b"config"`): `{ zk, pay, base, sink, asset, judge: Option<Judge>, begunMs, epochMs, poolMost, configNoticeMs }` (whole CBOR encoding `<= 4,096` bytes, both as stored and with any active `judge_offer` seated)
- `TreeState` (at `b"tree"`): `{ x: u64, epoch: u32, means: Vec<u64>, places: u32, branches: u32, maxDepth: u16, lastDecision: u32, nextBranches: u32, baseEpochStart: Amount, judgeThroughMs: u64 }`
- `MoneyState` (at `b"money"`): `{ pool: Amount, bonds: Amount, deposits: Amount }`
- `SetEntry` (at `sets/{admitted,counted,tenured}/<key>`): `{ place: u32, sinceMinute: u32 }`
- `Place` (at `place/<u32 be>`): `{ fee, key, who, bond, card, case, open, size, depth, epoch, guard, state, branch, orphan, voucher, bondEpoch, bondState, complicit, confirmed, leftEpoch, barredUntil, silentSince, clearedUntil, admittedMinute, openChallenges, openingFounder, penalizedUntil }`
- `CaseRecord` (at `case/<32>`): `{ text, payer, place, ground, deposit, appealed, openedMs, reported, challenger }`

### 3.3 Governance-Shown Row Schemas

Every row shown from `judge` (or from `judge_offer` on `seat_judge`) must appear under `[...prefix, ...suffix]` in a `ShownPart` with `part.of == judge.of`, `part.zk == None`, `part.through_ms == Some(through_ms)`, `through_ms <= q.at_ms + 10 min` (clock guard, else `FUTURE_ROOT`), and for seated-judge rows `through_ms >= tree.judgeThroughMs` (non-regressing, else `STALE_ROOT`):

| Suffix | Schema |
| :--- | :--- |
| `["cases", caseId]` | `ShownVerdict { card, place, round, ground, newKey, newWho, finalMs, outcome, voucher, frivolous }` |
| `["first", caseId]` | `ShownFirstDecision { place, outcome, decidedMs, frivolous, appealUntilMs }` |
| `["inspect", caseId]` | `ShownInspect { place, ground, issuedMs }` |
| `["pay", caseId, to]` | `ShownPay { to, case, role, amount }` |
| `["decision", n (4B be)]` | `ShownDecision { what: DecisionWhat, decidedMs }` |
| `["accepts", contractId]` | any non-absent row from the offered judge (checked by `seat_judge`) |

Where:
- `ConfigPatch`: `{ zk: Option<ZkConfig>, pay: Option<PayCaps>, base: Option<Amount>, sink: Option<Sink>, judge: Option<Judge>, clearZk: bool, poolMost: Option<Amount>, configNoticeMs: Option<u64>, clearJudgeOffer: bool }`
- `DecisionWhat`: `{ kind: "config", patch: ConfigPatch } | { kind: "founder", founder: FounderOpening }`

### 3.4 Asks (`Wish`)

All 20 asks:

| `kind` | Wire fields (after `"kind"`) | Required speakers |
| :--- | :--- | :--- |
| `"admit"` | `pays, newKey, newWho, voucher, cardHash` | voucher's `who`, `newWho`, `newKey` (requires 7+ founders and seated `judge`) |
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
| `"seatJudge"` | — | anybody (with shown `accepts/<contract>` from `judge_offer`) |
| `"pruneMark"` | `mark` | anybody (once `usedEpoch < tree.epoch`) |

---

## 4. State Keys and Hash Preimages

Every state key fits well within `MAX_KEY_BYTES = 64`:

| Key | Length | Value |
| :--- | :--- | :--- |
| `config`, `tree`, `money` | 4–6 B | Singleton CBOR state records |
| `judge_offer` | 11 B | `Judge` (dropped by `seat_judge` or offer cancellation) |
| `place/<u32 be>` | 10 B | `Place` |
| `who/<32>`, `key/<32>` | 36 B | `u32` place number (permanent for every place ever made; moved only by `rekey`) |
| `kid/<u32 voucher be><u32 place be>` | 12 B | empty bytes `[]` |
| `layer/<u8 depth>` | 7 B | `Vec<u32>` seasoned filling counts per branch |
| `fresh/<u8 slot>/<u8 depth>` | 9 B | `Vec<u32>` unseasoned filling counts for `epoch % 4 == slot` |
| `founder/<32 who>` | 40 B | `FounderOffer` (dropped when claimed via `found`) |
| `case/<32>` | 37 B | `CaseRecord` |
| `taken/<32>`, `rekeyed/<32>` | 38–40 B | `u64` timestamp (once-only replay guards) |
| `decided/<u32 be>` | 12 B | `DecisionStatus` (`"done"` or `"void"`) |
| `mark/<32>` | 37 B | `u32` epoch in which ZK mark was spent |
| `paid/<32>` | 37 B | `Amount` paid, keyed by `paid_digest(case, to)` |
| `sets/admitted/<32>`, `sets/counted/<32>`, `sets/tenured/<32>` | 45–46 B | `SetEntry` |

Domain-separated SHA-256 preimages ([Spec 00 §2.2](00-CHRONOLOG-REFACTORS.md)):

- `chronolog-ledger/admission/case/v1` over `txId[32] ‖ place[4 be]`
- `chronolog-ledger/admission/paid/v1` over `caseId[32] ‖ to[32]`
- `chronolog-ledger/admission/challenge-scope/v1` over `contractId[32] ‖ epoch[4 be] ‖ slot[1]`
- `chronolog-ledger/admission/challenge-purpose/v1` over `place[4 be] ‖ text[32] ‖ payer[32] ‖ CBOR(ground)`

---

## 5. Exact Lifecycle, Payment, Governance, and ZK Rules

### 5.1 Bonds, Leaving, Returning, Silence, and Orphans (Design T §3.3.1, §6.4)

1. **`open` follows `BondStatus::Held` alone.** It increments on `admit` (voucher) and `adopt` (guard), and decrements only when that bond transitions to `Back` or `Slashed`. A half-slashed bond on a complicit voucher's parent stays `Held` with its remaining sum and keeps counting in `open`.
2. **Lapsed recovery:** A `Lapsed` place answering a case (`answered` or `rekey`) returns to `Live`, re-enters `size` and layer counts without posting a new bond, and qualifies for `counted` and `tenured` immediately by admission age.
3. **Leaving preserves bond responsibility:** `leave` removes the place from `size`, layer counts, and all `sets/*`, sets `leftEpoch = Some(epoch)`, while leaving any `Held` bond in `open` until maturity or slash. While the bond is `Held`, the left place may still be challenged or inspected; once no bond is `Held`, challenges are refused until it comes back.
4. **One place per person for life (`return`):** `who/<w>` and `key/<k>` remain bound to a place across `Left`, `Lapsed`, and `Struck` (only `rekey` moves them), so neither account can be admitted again.
   - `return { place }`, spoken by `who` and `key`, brings a `Left` place back to `Live` at no fee (unless a case is open or `silentSince` is set), and re-enters `size`, layer/fresh counts, and `sets/admitted`. Depth, voucher, `complicit`, `barredUntil`, and `penalizedUntil` stay.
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

- `challenge` is refused (`NO_JUDGE`) before the opening judge has answered, so that no money goes into a contract that nobody can judge.
- Every ask bringing money (`admit`, `adopt`, `challenge`, `appeal`) names `pays`. All of `pays` goes to the contract (`want(me, asset, pays)`). If signers' own `gives` in `Question.gives` to `me` in `asset` exceed `pays`, the ask refuses (`OVERPAID`).
- Any surplus above the minimum stays in the refundable share: `bond = pays - fee` on `admit` (requiring `pays >= 3 * fee`), `bond = pays` on `adopt` (`pays >= 2 * base`), `deposit = pays` on `challenge` (`pays >= 2 * base`, or `8 * base` during cooling-off) and `appeal` (`pays >= 4 * base`).
- `admit` puts the whole `fee` into `pool`. Anybody may send `spill {}` whenever `pool > poolMost` to transfer `pool - poolMost` to `sink` (`To::Account` or `To::Supply` burn).
- Money arriving outside an ask's `pays` (e.g., overpaid by an account program or sent concurrently) is pulled into `pool` by `fund { amount }`, which requires `q.mine(&mine.me, &cfg.asset)` and asks the book to `keep(asset, bonds + deposits + pool + amount)`.
- For an open paid challenge, after `judge` publishes `first/<case>` with `outcome == stays`, the case's `payer` (who speaks also for an unnamed Z2 challenger) may send `appeal { pays, case }` up to `appealUntilMs` with `pays >= 4 * base`. `pays` is added to `case.deposit`, `case.appealed` becomes `true`, one combined deposit shares one fate on `verdict`/`expire`, and `verdict` refuses `round == 1` once appealed.

### 5.3 Self-Signed Founders (`found`), Non-Locking Governance (`decide`), and Offered Judges (`seat_judge`) (§1.2, §6.4)

- **Founders sign:** Opening (`Opening`) writes only `founder/<who> { key, card, opening: true, untilEpoch: 2 }` rows (7..=64 distinct founders) and `judge_offer = opening.judge` (leaving `cfg.judge = None`). A governance `founder` decision writes `founder/<who> { key, card, opening: false, untilEpoch: epoch + 2 }`. Each founder claims their place via `found { founder: who }` spoken by both `who` and `key` within 2 epochs (`epoch < untilEpoch`), subject to `< 64` branches and neither `who` nor `key` ever having had a place. `admit` is refused (`TOO_FEW_FOUNDERS`) until at least 7 founders have taken their places, and refused (`NO_JUDGE`) until the opening judge has answered via `seat_judge`. Opening founders are tenured at once; later founders after 13 epochs. `R` (`tree.branches`) grows to `tree.nextBranches` at the next epoch turn.
- **Ordered governance:** Non-case governance instructions form a single numbered sequence `decision/<n>` (`n = 1, 2, 3, …`, 4-byte big-endian) executed strictly in order (`n == tree.lastDecision + 1`). Notice is computed by the contract as `cfg.configNoticeMs`.
- **Values that governance sets can't lock it out:** Every bound is checked over the *whole `Config` as it would be afterwards* (opening is refused with `MALFORMED` for the same reasons; `decide` marks the decision `"void"` and consumes `n`):
  - `configNoticeMs`: `4 days ..= 28 days`.
  - `decidedMs > throughMs` (future decision timestamp): **void at once**, before checking notice.
  - `epochMs`: `1 day ..= 56 days`, opening only (cannot be changed on a live contract).
  - Encoded size of `config`: `<= 4,096` bytes (`MAX_CONFIG_BYTES`, within `MAX_VALUE_BYTES = 18,432`), checked both for stored `Config` and with any active/offered `judge_offer` seated; `zk.verifier <= 128` bytes. `baseEpochStart` lives in `TreeState` so epoch turns never grow `config`.
  - `poolMost`: `>= 6 * pay.inspector + 32 * pay.juror` (one case with appeal).
  - `zk.maxRootAgeMs`: `1 hour ..= 14 days`.
  - `base`: `1 ..= 2^64 - 1`, within 2× of current `cfg.base` (void if outside). Within 2× of current `cfg.base` but outside 2× of `tree.baseEpochStart` is *not* void: it refuses (`BASE_STEP_TOO_LARGE`) and waits for the next epoch turn.
  - **Replacing an unexecuted decision:** Until decision `n` is executed, governance may replace `decision/<n>` with a void row; the last shown final state counts.
- **A new judge answers first (`judge_offer` + `seat_judge`):**
  - Opening writes `judge_offer` and sets `cfg.judge = None`; no admission or judge-gated ask runs until `seat_judge` answers.
  - A `Config` decision naming a new `judge` writes `judge_offer` and leaves the old `cfg.judge` in office so its decisions continue unaffected. A later decision may replace `judge_offer`, or take it back via `clearJudgeOffer: true` or by re-naming the current `cfg.judge`.
  - Anybody may send `seat_judge {}` with a final shown row `accepts/<contractId>` from `judge_offer` (subject to the 10-minute clock guard). It installs `cfg.judge = Some(offered)`, drops `judge_offer`, sets `tree.judgeThroughMs = throughMs`, and continues `lastDecision` numbering seamlessly.
- **Clock guard:** Any shown root (judge row, `seat_judge`, or ZK proof) whose `throughMs > q.at_ms + 10 minutes` is refused (`FUTURE_ROOT`).
- **Exchanging the program later:** The contract has no way to replace itself. The ledger's rules can be given the right to exchange its program in place, announced with a notice ([Spec 04 §6](04-PROGRAMS.md), `changes` + `adopts`), keeping its id, rows, and money where they are.

### 5.4 16-Field Checked ZK Proof Format (`ShownZk`, U-B)

Chronolog's runner (`batch-messages.ts`, `@chronolog/peer-session >= 0.23.0`) delivers 16 fields in `fact.shown[].zk`, adding `secretBeforeMinute` and `memberSinceMaxMinute` to the earlier 14. Both `crates/book/src/imports.rs` (`ShownZk`, `read_part`, `write_part`) and `formal/lean/{ChronologLedger/Shown.lean,Oracle/Main.lean}` enforce all 16 fields strictly and reject truncated 14-field or unknown-field maps as malformed.

For an unnamed Z2 `challenge`, `admission` requires:
- `cfg.zk == Some(zk_cfg)` (switched off when `None` per DECISIONS D2);
- `part.of == zk_cfg.of`, `part.through_ms == Some(through_ms)`, `through_ms <= q.at_ms + 10 min` (`FUTURE_ROOT`), and `q.at_ms <= through_ms + zk_cfg.max_root_age_ms` (`OLD_ZK_ROOT`);
- `zk.verifier == zk_cfg.verifier`, `zk.shape == "lasting"`, `zk.anchor_path == zk_cfg.anchor_path`;
- `zk.cohorts_mask.count_ones() == 1 && zk.cohorts_mask == zk_cfg.counted_cohort_mask`;
- `zk.scope == challenge_scope(me, epoch, slot)` (`slot < 3`), `zk.purpose == challenge_purpose(place, ground, text, payer)`;
- `zk.secret_before_minute <= 0xffff_ffff` (and `<= valid_at_minute` when `< 0xffff_ffff`), same for `zk.member_since_max_minute`;
- `zk.mark != 0^32` and `mark/<mark>` unused.

---

## 6. Laws and Verification

The eight laws of `admission` (Design T §6.4):

1. **Solvency & bond uniqueness:** `balance >= bonds + deposits + pool`, and every unit of a bond is paid back or slashed once and never both.
2. **Exact tree & bond counts:** `size` of every place equals the count of filling (`Live` or `Dormant`) places in its subtree (itself included); `open` equals the count of `Held` bonds it posted; `layer` and `fresh` buckets sum to exact seasoned and unseasoned filling counts.
3. **Permanent unique identity:** One `who` and one `key` lead to one place, whatever its state (`Live`, `Dormant`, `Lapsed`, `Left`, `Struck`), and every place ever made has both. Only `rekey` changes them.
4. **Sound `counted` set:** Every row in `sets/counted` belongs to a place that is `Live`, at least 1 epoch old (or a founder), unpenalized, and not a marked orphan.
5. **Account isolation:** The contract never moves money from any account other than its own.
6. **Immutable topology:** `depth`, `voucher`, and `branch` of a place never change after creation.
7. **Monotonic penalties:** No ask makes a penalty shorter or clears `complicit`: `complicit` is never unset, and `barredUntil` and `penalizedUntil` never fall.
8. **Verdict-gated punishment:** No place is `Struck` without a shown `struck` verdict from `judge`, and no bond is `Slashed` except by a shown `struck` verdict, 13 epochs of silence begun by a shown `silent` verdict, or a poster struck/found complicit by a shown verdict.

**Verification artifacts:**
- **Lean 4 over Rust (`crates/contracts/admission_rules/proof/AdmissionRulesProof.lean`):** 36 theorems proving `price` monotonicity/totality, `total_cost` and `admission_bond` conservation, share conservation, monotonic `epoch_of`, `return_place` and `state_after_bond_end` laws, all non-locking config bound predicates (`min_pool_most`, `pool_most_valid`, `epoch_ms_valid`, `config_notice_valid`, `zk_root_age_valid`), Law 7 penalty monotonicity (`voucher_penalty_monotone`, `double_earlier_penalty_monotone`), and every §3.3.1 transition and predicate law.
- **TLA+ (`formal/tla/AdmissionTree.tla`):** checks `Law1_Solvent`, `Law2_CountsExact`, `Law3_UniqueIdentity`, `Law7_PenaltiesStay`, and `Law8_VerdictRequired` in both TLC and TLA-ts across `AdmissionTree.cfg` (3-place tree), with one mutant per law (`AdmissionTree-law{1,2,3,7,8}.cfg`) confirmed to violate its target invariant.
- **Rust integration & fuzzing (`crates/rules/oracle/tests/admission.rs`):** runs `admission.wasm` through the full 3-layer ledger across all 20 asks, every refusal in §6.4 and §3.3.1, every non-locking config bound at limits and 1 unit beyond, exact 4,096 B vs 4,097 B config, future `decided_ms` immediate voiding and unexecuted decision replacement, 10-minute clock guard, `judge_offer` / `seat_judge` (never answers, answers, replaced, taken back), and 2,000 random asks preserving all 8 laws.

---

## 7. Refusal Codes (`no:<n>`)

| Code | Name | Condition |
| :--- | :--- | :--- |
| `no:1` | `NOT_NAMED` | Missing contract balance or read key in deal |
| `no:2` | `MALFORMED` | Bad CBOR, out-of-range parameter, duplicate founder, or invalid `double` target |
| `no:3` | `NOT_ALLOWED` | Missing required speaker signature/agreement or invalid `appeal` payer |
| `no:4` | `CAN_BE_FROZEN` | Opening asset has freeze bit set |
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
| `no:26`–`no:30` | `BAD_JUDGE`, `NOT_FINAL`, `STALE_ROOT`, `NOT_FOUND`, `ALREADY_TAKEN` | Judge/offer shown row rejected, missing, or replayed, unknown `founder`/`judge_offer`, or a case id already used |
| `no:31`–`no:33` | `NO_CASE`, `CASE_MISMATCH`, `CANNOT_ANSWER` | Unknown case, mismatched place/ground, or `answered` on `Struck` |
| `no:34`–`no:36` | `ALREADY_PAID`, `PAY_OVER_CAP`, `POOL_SHORT` | Pool payout rejected (bonds/deposits untouched) |
| `no:37` | `TOO_EARLY` | `expire` before 26 weeks or `pruneMark` in current epoch |
| `no:38`–`no:40` | `BAD_VERDICT`, `KEY_MISMATCH`, `CANNOT_REKEY` | `rekey` rejected, non-`stays` first decision on `appeal`, or round-1 `verdict` after `appeal` |
| `no:41`–`no:43` | `NOT_READY`, `BASE_STEP_TOO_LARGE`, `OVERFLOW` | Decision notice not over, `base` > 2× from epoch start (waits for next epoch), or arithmetic overflow |
| `no:44` | `OVERPAID` | Signers' own `gives` in `Question.gives` to contract exceed `pays` |
| `no:45` | `CANNOT_RETURN` | `return` refused (not `Left`, open case, `silentSince` set, or `leftEpoch` unset) |
| `no:46` | `TOO_FEW_FOUNDERS` | `admit` refused before 7 founders have claimed their places via `found` |
| `no:47` | `TOO_LATE` | `found` after 2 epochs or `appeal` after `appealUntilMs` |
| `no:48` | `WRONG_DECISION` | `decide { number }` out of sequence (`number != lastDecision + 1`) |
| `no:51` | `ALREADY_APPEALED` | Second `appeal` on a case already appealed |
| `no:52` | `FUTURE_ROOT` | Shown root's `throughMs` is more than 10 minutes ahead of `q.at_ms` |
| `no:53` | `NO_JUDGE` | `admit` or judge-gated ask before the opening judge has answered via `seat_judge` |
