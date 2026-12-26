# Spec 26: Confidential Rows, Anti-MEV Uniform Batch Auctions & Intent Solver Competition

**Status:** Draft (v1)  
**Owns:** `HiddenRowCommitment`, `HiddenAmountOpening`, `ConfidentialProofEnvelope`, `ConfidentialTransferEnvelope`, `BatchRound`, `BidSlot`, `SolverAuctionWish`, `SolverIntent`, `SolverOffer`, and hash preimage tags `chronolog-ledger/{hidden-row,confidential-proof,bid-commit,solver-intent}/v1`.  
**Depends on:** [01-COMPUTATION-AND-EVIDENCE.md](01-COMPUTATION-AND-EVIDENCE.md), [02-TEMPORAL-SEMANTICS.md](02-TEMPORAL-SEMANTICS.md), [03-RESOURCES-AND-AUTHORITY.md](03-RESOURCES-AND-AUTHORITY.md), [04-PROGRAMS.md](04-PROGRAMS.md), [10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md), [17-LAWS.md](17-LAWS.md), [`docs/CORE.md`](../CORE.md), and Chronolog's [`PROOFS_BY_DESIGN.md`](../../../chronolog/docs/PROOFS_BY_DESIGN.md).

---

## 1. Motivation & Design Position

Three problems sit at the frontier of resource-oriented ledgers for humans and autonomous agents:

1. **Hidden Amounts without Classical Crypto:** Public balance rows expose wealth, salaries, and agent treasury positions. `CORE.md` leaves hidden amounts open ("*A hidden amount would be a second form of the same row, with its proof. Open.*"). Classical Pedersen/ElGamal commitments and Groth16/Bulletproofs are forbidden by the post-quantum rule: every commitment and balance proof MUST rely exclusively on symmetric hash functions (BLAKE3 / SHA-256) and hash-based STARKs with zero trusted setup, matching Chronolog's `PROOFS_BY_DESIGN.md`.
2. **MEV-Resistant Price Discovery on Flat Member Consensus:** Sequential AMM swaps let fast observers or adversarial proposers reorder or sandwich trades. Batching demand into a **uniform-clearing batch auction** whose outcome is mathematically invariant under any permutation of bids (`order_independence`) removes ordering advantage completely.
3. **Cross-Pool Routing Without Reentrancy:** `CORE.md` notes a deliberate architectural boundary of non-reentrant programs: *"What it can't say: 'buy wherever it's cheapest at this moment', where prices are computed. Things don't hear each other's answers."* Instead of adding reentrancy or cross-contract callbacks (which break atomic conservation laws and bounded work), users and autonomous agents express **declarative intent rows** (`want >= minOut of B for <= maxIn of A`), and competing off-log **solvers** submit concrete execution plans that settle atomically in a single kernel transaction.

### Target Consensus Model (Flat Member Consensus vs. Committee-Ordered Lanes)

**Flat member consensus (Spec 10) is the primary target of `chronolog-ledger`**, not committee-ordered `settled-sequence` lanes. Two architectural consequences follow directly:

- **No forced-inclusion channel is needed:** Flat member consensus already provides censorship resistance across members without a separate forced-inclusion queue.
- **Commit-reveal vs. sealed-until-ordered entries:** Two-phase **commit-reveal** batch auctions (`solver_auction.wasm`) operate cleanly, deterministically, and without any consensus-layer modifications on **both** flat member consensus and committee-ordered lanes today. By contrast, **sealed-until-ordered entries** (e.g., threshold ML-KEM-768 encryption decrypted after ordering) are useful conceptually, **but the committee-ordered sealed-entry design does NOT carry over directly to flat member consensus**, because flat member consensus orders entries by authored time across per-topic/per-row histories rather than assembling a single committee-ordered batch. Extending sealed entries to flat member consensus is therefore explicitly tracked as an **open design problem** (§3.4), never conflated with the committee-ordered batch protocol.

---

## 2. Post-Quantum Confidential Rows (Hidden Amounts)

### 2.1 Fixed-Layout 64-Byte State Record

Consistent with Chronolog's `PROOFS_BY_DESIGN.md` §1.2 (*"What is shown is a record of 64 bytes in a numbered list. That is one hash step for the record, and one step a level for the path. No CBOR, no text and no map inside a proof."*), a confidential row's state-tree leaf has a fixed 64-byte layout:

| Byte Range | Width | Field | Description |
| --- | --- | --- | --- |
| `0..32` | 32 B | `commitment` | Post-quantum hash commitment to `(asset, amount, blinding)` |
| `32..64` | 32 B | `asset` | Canonical 32-byte `resourceId` of the committed asset |

Because the leaf is exactly 64 bytes, opening a confidential row inside a BLAKE3 STARK circuit consumes **1 hash compression step** for the leaf plus 1 step per Merkle tree level, with zero CBOR parsing inside the arithmetic circuit.

### 2.2 Amount Commitment Preimage

Let `amount_le_u128` be the 16-byte little-endian unsigned encoding of `amount` (`0 <= amount < 2^128`), `asset` be the 32-byte `resourceId`, and `blinding` be a 32-byte cryptographically random secret chosen by the row's owner.

- **Preimage tag:** `HIDDEN_ROW_TAG = "chronolog-ledger/hidden-row/v1"` (30 ASCII bytes).
- **Preimage bytes (110 bytes, fixed width):**
  ```text
  HIDDEN_ROW_TAG (30 B) || asset (32 B) || amount_le_u128 (16 B) || blinding (32 B)
  ```
- **In-circuit / state-tree commitment:**
  ```text
  commitment = BLAKE3-256(HIDDEN_ROW_TAG || asset || amount_le_u128 || blinding)
  ```
- **Off-circuit / kernel SHA-256 profile:** When verified outside a BLAKE3 STARK circuit by host or SDK tools using `@chronolog-ledger/core`'s `prefixedHash`, the identical preimage bytes may be hashed with SHA-256; the envelope explicitly declares `hashAlg: "blake3" | "sha256"`.

**Cryptographic properties (strictly post-quantum):**
- **Binding:** Collision resistance of BLAKE3-256 / SHA-256 (~128-bit quantum security under BHT, 256-bit classical).
- **Hiding:** Preimage / PRF security with 256-bit uniform `blinding`; zero elliptic curves, zero pairings, zero trusted setup.
- **Asset binding:** `asset` is hashed inside the commitment AND mirrored in bytes `32..64` of the leaf record, preventing cross-asset replay.

### 2.3 Canonical Schemas

All wire records use canonical ledger CBOR (text map keys sorted by length then lexicographical UTF-8 byte order; unsigned integers `<= 2^64 - 1`; `U256` amounts as 32-byte big-endian byte strings; zero floats).

```text
HiddenRowCommitment := {
  asset:       Id,                       // 32-byte resourceId
  commitment:  Id,                       // 32-byte digest
  hashAlg:     "sha256" | "blake3",
  recordBytes: bytes(64),                // commitment (32 B) || asset (32 B)
}

HiddenAmountOpening := {
  asset:    Id,
  amount:   Amount,                      // 32-byte big-endian U256, constrained to < 2^128
  blinding: Id,                          // 32-byte random blinding factor
}

ConfidentialProofEnvelope := {
  proofSystem:      "hash-stark-blake3-v1" | "hash-stark-sha256-v1",
  publicInputsHash: Id,                  // SHA-256(CONFIDENTIAL_PROOF_TAG || canonical_cbor(public_fields))
  proofBytes:       bytes,               // FRI / hash-based STARK proof bytes
}

ConfidentialTransferEnvelope := {
  asset:          Id,
  inputs:         [HiddenRowCommitment],
  outputs:        [HiddenRowCommitment],
  publicDelta:    Amount,                // 0 for confidential-to-confidential; >0 for shield/unshield
  deltaDirection: "none" | "shield" | "unshield",
  nullifiers:     [Id],                  // 1-to-1 with inputs; distinct within transfer and recorded in marks
  proof:          ConfidentialProofEnvelope,
}
```

### 2.4 Proof Statement & Conservation Rules

A `ConfidentialTransferEnvelope` is valid only if ALL of the following hold:

1. **Structural Integrity:**
   - Every commitment in `inputs` and `outputs` has `c.asset == envelope.asset` and `c.recordBytes == c.commitment || c.asset`.
   - `nullifiers.length == inputs.length`, and all `nullifiers` are pairwise distinct (and unmarked in the topic's one-time mark table).
   - `deltaDirection == "none"` iff `publicDelta == 0`; if `"shield"` or `"unshield"`, `0 < publicDelta < 2^128`.
2. **Public-Input Binding:**
   - `CONFIDENTIAL_PROOF_TAG = "chronolog-ledger/confidential-proof/v1"`.
   - `proof.publicInputsHash == SHA-256(CONFIDENTIAL_PROOF_TAG || cbor({ asset, inputs, outputs, publicDelta, deltaDirection, nullifiers }))`.
3. **STARK Relation (Range + Exact Conservation):**
   - There exist secret openings `{(a_i, r_i)}` for each input and `{(b_j, s_j)}` for each output such that:
     - Every `a_i` and `b_j` lies in `[0, 2^128 - 1]` (no modular wraparound / negative amounts).
     - Each `(asset, a_i, r_i)` opens `inputs[i].commitment` and each `(asset, b_j, s_j)` opens `outputs[j].commitment`.
     - Exact integer conservation holds over $\mathbb{Z}$ (not modulo a prime):
       - If `deltaDirection == "none"`: $\sum_i a_i = \sum_j b_j$.
       - If `deltaDirection == "shield"`: $\sum_i a_i + \text{publicDelta} = \sum_j b_j$.
       - If `deltaDirection == "unshield"`: $\sum_i a_i = \sum_j b_j + \text{publicDelta}$.
   - Following `PROOFS_BY_DESIGN.md` §2, proofs pad to at least 16 hash steps so small-circuit randomness bounds hold; verifier runtime is ~4–5 ms and requires zero host-native crypto addons.

---

## 3. MEV-Resistant Uniform-Clearing Batch Auctions

### 3.1 Architecture: Verified Pure Base + Zero-Import Wasm Shell

In accordance with Principle 6 (`04-PROGRAMS.md` & `17-LAWS.md`), clearing logic is split cleanly into:

1. **Pure `#![no_std]` Rust base (`crates/contracts/auction`):** Zero external dependencies, Aeneas-friendly pure loops, integer-only fixed-point arithmetic (`PRICE_SCALE = 1_000_000`), and a self-contained FIPS 180-4 SHA-256 implementation.
2. **Zero-import Wasm contract (`crates/contracts/solver_auction`):** Manages round lifecycle, escrows seller supply and bidder deposits via kernel `wants` / `takes`, verifies bid commitments during reveal, delegates clearing to `auction::clear_uniform_batch`, and enforces conservation on settlement.

### 3.2 Two-Phase Commit-Reveal Protocol

Each auction round has a unique 32-byte `roundId`, a `sellAsset`, a distinct `payAsset`, a positive `supply: u64`, and two monotonic millisecond timestamps `commitEndMs < revealEndMs` evaluated against `Question.at_ms`:

1. **Open (`OpenRound`):** At `at_ms < commitEndMs`, `seller` (authorized via `says(q, &seller)`) opens `round/<roundId>` and transfers `supply` of `sellAsset` to the auction contract (`yes.want(sellAsset, supply)`).
2. **Commit (`CommitBid`):** At `at_ms < commitEndMs`, a `bidder` (up to `MAX_BIDDERS = 6` per round, guaranteeing `ClearRound` stays comfortably within `MAX_OF_ASK = 16` reads and pays) deposits `deposit > 0` of `payAsset` and stores `BidSlot` at `bid/<roundId[..16]><bidder[..16]>` containing `commitHash`:
   ```text
   BID_COMMIT_TAG = "chronolog-ledger/bid-commit/v1" (30 B)
   commitHash = SHA-256(
     BID_COMMIT_TAG || roundId (32 B) || bidder (32 B)
                    || be_u64(maxPriceNum) (8 B) || be_u64(quantity) (8 B) || salt (32 B)
   )
   ```
   Fixed preimage length: **142 bytes**. Bidders may over-deposit to hide their exact bid value during the commit phase.
3. **Reveal (`RevealBid`):** At `commitEndMs <= at_ms < revealEndMs`, `bidder` submits `(maxPriceNum, quantity, salt)`. The contract verifies:
   - `quantity > 0` and `maxPriceNum > 0`,
   - `auction::bid_commitment(roundId, bidder, maxPriceNum, quantity, salt) == slot.commitHash`,
   - `slot.deposit >= ceil(quantity * maxPriceNum / PRICE_SCALE)` (guaranteeing solvency at the bidder's maximum limit price).
4. **Uniform Clear (`ClearRound`):** Permissionless at `at_ms >= revealEndMs`. The contract reads all bidder slots for `round.bidders`, passes revealed bids and deposits to `auction::clear_uniform_batch`, and atomically:
   - Pays each filled bidder `filled_qty` of `sellAsset` and `refund = deposit - cost` of `payAsset`.
   - Refunds `100%` of `deposit` to unfilled revealed bidders and to any unrevealed bidder whose slot was not already reclaimed.
   - Pays `seller` total proceeds `sum(cost)` of `payAsset` plus any unsold `supply - sum(filled_qty)` of `sellAsset`.
   - Marks every slot `settled = true` and `round.cleared = true` with `round.clearingPrice = clearing_price`.
5. **Unconditional Unrevealed Exit (`ReclaimUnrevealed`):** At `at_ms >= revealEndMs`, an unrevealed bidder whose slot is not yet `settled` may immediately reclaim `100%` of `slot.deposit` without waiting for `ClearRound`. `ClearRound` skips already-settled slots so double-refund is impossible.

### 3.3 Clearing Semantics & Formal Invariants

Let `PRICE_SCALE = 1_000_000` and `ceil_cost(qty, price) = (qty * price + PRICE_SCALE - 1) / PRICE_SCALE` computed in `u128` (overflow-free since `(2^64 - 1)^2 + 999_999 < 2^128 - 1`).

Given `supply: u64` and a slice of `(Bid { bidder_id, max_price_num, quantity }, deposit)` pairs:

1. **Canonical Ordering:** Sort bids strictly by `(max_price_num DESC, bidder_id ASC, quantity DESC, deposit DESC)`.
2. **Greedy Allocation:** Walk sorted eligible bids (`quantity > 0`, `max_price_num > 0`, `deposit >= ceil_cost(quantity, max_price_num)`), assigning `filled_qty = min(bid.quantity, remaining)` and updating `clearing_price = bid.max_price_num` whenever `filled_qty > 0`.
3. **Uniform Pricing:** Every filled bid pays `cost = ceil_cost(filled_qty, clearing_price)` and receives `refund = deposit - cost`. Every unfilled bid pays `0` and receives `refund = deposit`.

**Proven / Tested Invariants:**
- **`order_independence`:** For any permutation $\pi$ of input `(bids, deposits)`, `clear_uniform_batch(supply, π(bids), π(deposits)) == clear_uniform_batch(supply, bids, deposits)` (identical `clearing_price` AND identical allocation vector). Ordering bids inside a commit window yields **zero** MEV advantage.
- **`uniform_price_improvement`:** Every filled bidder has `clearing_price <= bid.max_price_num`, so `cost <= ceil_cost(filled_qty, bid.max_price_num) <= deposit` (individual rationality and price improvement).
- **`supply_conservation`:** $\sum_i \text{filled\_qty}_i \le \text{supply}$, with exact equality whenever total eligible demand $\ge \text{supply}$, and seller receives $\text{supply} - \sum_i \text{filled\_qty}_i$.
- **`deposit_conservation`:** For every bidder $i$, $\text{cost}_i + \text{refund}_i = \text{deposit}_i$, so $\sum_i \text{cost}_i + \sum_i \text{refund}_i = \sum_i \text{deposit}_i$ with zero dust trapped in the contract.

### 3.4 Sealed-Until-Ordered Entries & Flat Member Consensus (Open Problem)

Commit-reveal (`solver_auction.wasm`) requires two user interactions (commit, then reveal) and works identically on flat member consensus (Spec 10) and committee-ordered lanes today.

A natural one-round optimization is **sealed-until-ordered entries**, where bids are encrypted under a threshold post-quantum KEM (e.g., threshold ML-KEM-768) and decrypted only after inclusion in an ordered cut. However:

> **Architectural note:** The committee-ordered sealed-entry construction (encrypt to a batch committee's epoch ML-KEM-768 key, decrypt once a committee-ordered `settled-sequence` batch is finalized) **does NOT carry over directly to flat member consensus (Spec 10)**. In flat member consensus, entries are ordered by authored time `(authorTime, factId)` across per-topic/per-row histories rather than finalized in a single global committee batch. Defining when a decryption threshold may release keys without leaking order across independent topic histories—or allowing late-arriving authored timestamps to undercut already-decrypted bids—remains an **open design problem**. Until a flat-consensus sealed-entry protocol is specified and model-checked in TLA+, applications targeting flat member consensus MUST use two-phase commit-reveal (§3.2).

### 3.5 Contract State & Wish Schemas

State keys (both within `MAX_KEY_BYTES = 64`):
- Initialization marker: `"init"` (4 bytes) -> `bool`
- Round record: `"round/" || roundId` (38 bytes) -> `BatchRound`
- Bid slot record: `"bid/" || roundId[0..16] || bidder[0..16]` (36 bytes) -> `BidSlot`

Canonical CBOR schemas (keys listed in canonical CBOR order: shorter length first, then ASCII lexicographical):

```text
BatchRound := {
  seller:        Id,
  supply:        u64,
  bidders:       [Id],       // length <= 6 (MAX_BIDDERS)
  cleared:       bool,
  bidCount:      u32,
  payAsset:      Id,
  sellAsset:     Id,
  commitEndMs:   u64,
  revealEndMs:   u64,
  clearingPrice: u64,
}

BidSlot := {
  deposit:     Amount,
  settled:     bool,
  quantity:    u64,
  revealed:    bool,
  commitHash:  Id,
  maxPriceNum: u64,
}

SolverAuctionWish :=
  | { kind: "begin" }
  | { kind: "openRound", seller: Id, supply: u64, roundId: Id, payAsset: Id, sellAsset: Id, commitEndMs: u64, revealEndMs: u64 }
  | { kind: "commitBid", bidder: Id, deposit: Amount, roundId: Id, commitHash: Id }
  | { kind: "revealBid", salt: Id, bidder: Id, roundId: Id, quantity: u64, maxPriceNum: u64 }
  | { kind: "clearRound", roundId: Id }
  | { kind: "reclaimUnrevealed", bidder: Id, roundId: Id }
```

Contract error codes (`Answer::No { number }`):
- `1`: `NOT_NAMED` (missing state/balance row in ask)
- `2`: `MALFORMED` (invalid CBOR, invalid parameters, duplicate init)
- `3`: `NOT_AUTHORIZED` (required principal/account did not authorize)
- `4`: `BAD_PHASE` (outside commit/reveal/clear time window)
- `5`: `ROUND_EXISTS`
- `6`: `ROUND_ABSENT`
- `7`: `ROUND_FULL` (`bidders.len() >= 6`)
- `8`: `ALREADY_COMMITTED`
- `9`: `BAD_COMMITMENT` (preimage does not match `commitHash`)
- `10`: `INSUFFICIENT_DEPOSIT` (`deposit < ceil_cost(quantity, maxPriceNum)`)
- `11`: `ALREADY_REVEALED`
- `12`: `ALREADY_CLEARED`
- `13`: `ALREADY_SETTLED`

---

## 4. Declarative Intent Solver Competition (Cross-Pool Routing Without Reentrancy)

### 4.1 Solving `CORE.md`'s Cross-Pool Routing Problem

In `chronolog-ledger`, programs are pure functions asked in parallel within one transaction (`04-PROGRAMS.md`); they never invoke each other synchronously. Consequently, a single contract cannot ask two AMM pools *"what is your price right now?"* and route to the cheaper one inside the same call.

Instead, **declarative intent rows + solver competition** resolve routing cleanly without breaking non-reentrancy:

1. **User / Agent Expresses Intent:** The user lays a conditioned row (`03-RESOURCES-AND-AUTHORITY.md`) holding `maxIn` of `inputAsset` with terms requiring at least `minOut` of `outputAsset` paid back to `user` before `deadlineMs`, and publishes a signed `SolverIntent` off-log (or in a shared intent topic).
2. **Solvers Compete Off-Log (or via Commit-Reveal Auction):** Competing solvers inspect current state trees across all available liquidity sources (AMM pools, order books, batch auctions, private inventory) and compute concrete `SolverOffer`s promising `outAmount >= minOut` for `inAmount <= maxIn`.
3. **Deterministic Winner Selection (`select_best_solver`):**
   - `SOLVER_INTENT_TAG = "chronolog-ledger/solver-intent/v1"`.
   - `intentHash = SHA-256(SOLVER_INTENT_TAG || cbor(SolverIntent))`.
   - Among all valid offers matching `intentHash` with `inAmount <= maxIn` and `outAmount >= minOut`, `select_best_solver` deterministically selects the offer with the **highest `outAmount`**, breaking ties by lowest `inAmount` (if variable) and then smallest 32-byte `solverId`.
   - Like `clear_uniform_batch`, `select_best_solver` is **strictly order-independent**: any permutation of submitted offers selects the exact same winning solver.
4. **Atomic Single-Transaction Settlement:** The winning solver constructs one atomic kernel `IntentBody` that takes from the user's intent row, routes across one or more `market` pools or solver inventory in parallel asks, and satisfies the user's `Want(outputAsset, outAmount >= minOut)`. The kernel enforces conservation and user-minimum payout unconditionally—even if a solver submits a buggy or malicious route, the user can NEVER receive less than `minOut` or lose more than `maxIn`.

### 4.2 Canonical Intent & Offer Schemas

```text
SolverIntent := {
  user:        Id,
  nonce:       Id,
  maxIn:       Amount,
  minOut:      Amount,
  inputAsset:  Id,
  deadlineMs:  u64,
  outputAsset: Id,
}

SolverOffer := {
  inAmount:   Amount,
  solverId:   Id,
  outAmount:  Amount,
  routeHint:  bytes,     // opaque solver execution hint (not trusted by kernel)
  intentHash: Id,        // SHA-256("chronolog-ledger/solver-intent/v1" || cbor(SolverIntent))
}
```

---

## 5. Summary of Security & Resource Bounds

| Property | Mechanism | Enforcement Layer |
| --- | --- | --- |
| Post-quantum secrecy & binding | BLAKE3 / SHA-256 commitments + hash-based STARKs | Confidential row spec & SDK (§2) |
| Zero trusted setup, zero floats | Integer `U256` / `u128` / `u64` fixed-point (`PRICE_SCALE = 1_000_000`) | `auction` base + `solver_auction` + SDK |
| Anti-MEV order independence | Canonical `(max_price_num DESC, bidder_id ASC)` sort + commit-reveal | `auction::clear_uniform_batch` (§3.3) |
| Exact asset & deposit conservation | Kernel atomic takes + `cost + refund == deposit` + `sold + unsold == supply` | Kernel + `auction` base (§3.3) |
| Bounded ask footprint | `MAX_BIDDERS = 6` -> `<= 7` reads, `<= 14` pays (`<= MAX_OF_ASK = 16`) | `solver_auction` contract (§3.2) |
| Unconditional liveness / exit | Permissionless `ClearRound` + individual `ReclaimUnrevealed` after `revealEndMs` | `solver_auction` contract (§3.2) |
| Cross-pool routing without reentrancy | Declarative intent rows + deterministic `select_best_solver` | Kernel rows + `auction::select_best_solver` (§4) |
