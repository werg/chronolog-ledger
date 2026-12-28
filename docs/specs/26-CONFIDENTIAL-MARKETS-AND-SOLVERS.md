# Spec 26: Confidential Rows, Anti-MEV Uniform Batch Auctions & Intent Solver Competition

**Status:** §3, the batch auction, is built and tested (`crates/contracts/auction`, `solver_auction`, `packages/kit/src/auction.ts`), and its clearing is proved (§3.3). So are the solvers of §4 (`crates/contracts/offers`, `solvers`, `packages/kit/src/solvers.ts`). **§2 is design, not built.** A vault with hidden amounts was tried on 2026-12-26 and taken out: it believed one named signer instead of checking a proof, so that signer could have taken everything.  
**Owns:** `HiddenRowCommitment`, `HiddenAmountOpening`, `ConfidentialProofEnvelope`, `ConfidentialTransferEnvelope`, `BatchRound`, `BidSlot`, `SolverAuctionWish`, `SolverJob`, `SolverWish`, and hash preimage tags `chronolog-ledger/{hidden-row,confidential-proof,bid-commit,offer}/v1`.  
**Depends on:** [01-COMPUTATION-AND-EVIDENCE.md](01-COMPUTATION-AND-EVIDENCE.md), [02-TEMPORAL-SEMANTICS.md](02-TEMPORAL-SEMANTICS.md), [03-RESOURCES-AND-AUTHORITY.md](03-RESOURCES-AND-AUTHORITY.md), [04-PROGRAMS.md](04-PROGRAMS.md), [10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md), [17-LAWS.md](17-LAWS.md), [`docs/CORE.md`](../CORE.md), and Chronolog's [`PROOFS_BY_DESIGN.md`](../../../chronolog/docs/PROOFS_BY_DESIGN.md).

---

## 1. Motivation & Design Position

Three problems sit at the frontier of resource-oriented ledgers for humans and autonomous agents:

1. **Hidden Amounts without Classical Crypto:** Public balance rows expose wealth, salaries, and agent treasury positions. `CORE.md` leaves hidden amounts open ("*A hidden amount would be a second form of the same row, with its proof. Open.*"). Classical Pedersen/ElGamal commitments and Groth16/Bulletproofs are forbidden by the post-quantum rule: every commitment and balance proof MUST rely exclusively on symmetric hash functions (BLAKE3 / SHA-256) and hash-based STARKs with zero trusted setup, matching Chronolog's `PROOFS_BY_DESIGN.md`.
2. **MEV-Resistant Price Discovery on Flat Member Consensus:** Sequential AMM swaps let fast observers or adversarial proposers reorder or sandwich trades. Batching demand into a **uniform-clearing batch auction** whose outcome is mathematically invariant under any permutation of bids (`order_independence`) removes ordering advantage completely.
3. **Cross-Pool Routing Without Reentrancy:** `CORE.md` notes a deliberate architectural boundary of non-reentrant programs: *"What it can't say: 'buy wherever it's cheapest at this moment', where prices are computed. Programs don't hear each other's answers."* Instead of adding reentrancy or cross-contract callbacks (which break atomic conservation laws and bounded work), somebody puts in what they have and says the least they want for it, **solvers** outside the log find a way and offer what they would pay, and whoever offers most does it in one transaction (§4).

### Target Consensus Model (Flat Member Consensus vs. Committee-Ordered Lanes)

**Flat member consensus (Spec 10) is the primary target of `chronolog-ledger`**, not committee-ordered `settled-sequence` lanes. Two architectural consequences follow directly:

- **No forced-inclusion channel is needed:** Flat member consensus already provides censorship resistance across members without a separate forced-inclusion queue.
- **Commit-reveal vs. sealed-until-ordered entries:** Two-phase **commit-reveal** batch auctions (`solver_auction.wasm`) operate cleanly, deterministically, and without any consensus-layer modifications on **both** flat member consensus and committee-ordered lanes today. By contrast, **sealed-until-ordered entries** (e.g., threshold ML-KEM-768 encryption decrypted after ordering) are useful conceptually, **but the committee-ordered sealed-entry design does NOT carry over directly to flat member consensus**, because flat member consensus orders entries by authored time across per-topic/per-row histories rather than assembling a single committee-ordered batch. What it would take stands in Spec 27 §2.2.

---

## 2. Post-Quantum Confidential Rows (Hidden Amounts)

> **Not to be built.** Hidden coins do its work, and [28 §6.5](28-WHAT-IS-LEFT-TO-BUILD.md) says what is lost. The text stays until the owner has looked at that.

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

1. **Pure `#![no_std]` Rust base (`crates/contracts/auction`):** Zero external dependencies, Aeneas-friendly pure loops, integer-only fixed-point arithmetic (`PRICE_SCALE = 1_000_000`). Hashing is the contract library's.
2. **Zero-import Wasm contract (`crates/contracts/solver_auction`):** Manages round lifecycle, escrows seller supply and bidder deposits via the book's `wants` / `gives`, verifies bid commitments during reveal, delegates clearing to `auction::clear_uniform_batch`, and enforces conservation on settlement.

### 3.2 Two-Phase Commit-Reveal Protocol

A round has an id, a lot of `supply` of one asset, an asset to pay in, a least price, and two times. All its bids stand in the round's own row, so no round touches what was paid in for another.

1. **Open (`openRound`)**: before `commitEndMs`, the seller pays the lot in and names `reservePrice`, below which no bid counts, and the `forfeit`.
2. **Commit (`commitBid`)**: before `commitEndMs`, a bidder pays in a deposit and says only a hash, 142 bytes in:
   ```text
   commitHash = SHA-256("chronolog-ledger/bid-commit/v1" || roundId || bidder
                        || be_u64(maxPriceNum) || be_u64(quantity) || salt)
   ```
   The deposit is public, no less than the forfeit, and at least what the bid can cost, so whoever wants to hide the price pays in more. A round takes 6 bids (`MAX_BIDDERS`), since one ask may pay to 16 rows. In a full round a larger deposit takes the place of the smallest, which is paid back at once. So nobody can fill a round with empty bids for nothing.
   The kit makes no bid that could never be revealed (`commitAuctionBid`): one for nothing, below the least price, or with a deposit that doesn't cover it.
3. **Reveal (`revealBid`)**: until `revealEndMs`, the bidder says price, quantity and salt. The hash has to fit and the deposit has to cover it.
4. **Clear (`clearRound`)**: from `revealEndMs` on, by anybody, once. Winners get their part and what is left of their deposit, and whoever revealed and won nothing has everything back. Whoever never revealed loses the forfeit to the seller, or the whole deposit if that is less, and never more (`forfeit_says`). The seller gets this, the proceeds and what wasn't sold.

**What it does not prevent:** a bidder can still see what others reveal and then stay away, but it costs them the forfeit. It is the seller who has to say one that is worth more than that choice; with 0 it is free.

**When to reveal.** Whoever reveals before the end of the bids is final gives others time to date a bid back to before it (Spec 10 orders by written time). So a wallet reveals only once everything dated before `commitEndMs` is final on the log, and rounds leave time for that. The same goes for the offers of §4. The log can't check it for them; it is the one who reveals who loses by it.

### 3.3 Clearing Semantics & Formal Invariants

Let `PRICE_SCALE = 1_000_000` and `ceil_cost(qty, price) = (qty * price + PRICE_SCALE - 1) / PRICE_SCALE` computed in `u128` (overflow-free since `(2^64 - 1)^2 + 999_999 < 2^128 - 1`).

Given `supply: u64` and a slice of `Bid { bidder_id, max_price_num, quantity, deposit }`:

1. **Canonical Ordering:** Sort bids strictly by `(max_price_num DESC, bidder_id ASC, quantity DESC, deposit DESC)`.
2. **Greedy Allocation:** Walk sorted eligible bids (`quantity > 0`, `max_price_num > 0`, `deposit >= ceil_cost(quantity, max_price_num)`), assigning `filled_qty = min(bid.quantity, remaining)` and updating `clearing_price = bid.max_price_num` whenever `filled_qty > 0`.
3. **Uniform Pricing:** Every filled bid pays `cost = ceil_cost(filled_qty, clearing_price)` and receives `refund = deposit - cost`. Every unfilled bid pays `0` and receives `refund = deposit`.

**Proved** in Lean over the Rust itself (`crates/contracts/auction/proof/AuctionProof.lean`), for any lot, any bids and any deposits:
- It always ends, and comes to what stands above (`round_says`).
- **The order in which bids come in never counts** (`order_never_counts`): the price is the same and so is the list of shares. Whoever orders the entries gains nothing by it.
- **Nobody pays more than they offered** (`fair_to_each`): each share belongs to a bid that was made and isn't larger than it asked for, everybody who gets something pays the one price, rounded up, which isn't above theirs, and whoever gets nothing pays nothing.
- **No more is sold than there is** (`never_oversold`).
- **Nobody is passed over** (`nobody_passed_over`): while somebody has less than they asked for, nobody served after them has anything.
- **Nothing is lost** (`nothing_lost`, and for each share in `fair_to_each`): what everybody pays and what goes back is what was paid in.

What the shell around it does with rows, times and hashes is tested and not proved, and what the kernel looks after holds whatever it answers.

### 3.4 In one step

Bids here take two entries, one to say the hash and one to open it. What it would take to do it in one stands in [Spec 27 §2.2](27-FLAT-SEALED-ENTRIES.md).

### 3.5 Records and refusals

Those of `crates/contracts/solver_auction/src/lib.rs`; `packages/kit/src/auction.ts` has the same codecs. State: `init`, and `round/` with the round's id.

---

## 4. Solvers: whoever offers most does it

### 4.1 What it is for

Programs answer side by side in one transaction and don't hear each other (`04-PROGRAMS.md`), so none can ask two pools for their price and take the cheaper one. Somebody outside the log can: they look at every pool, shelf and stock there is, work out a way, and offer what they would pay. What is left for the log to decide is who of several does it, and that they keep their word.

A person who only wants to sell at a price they know needs none of this: they set it aside under `terms` with a price ([17-LAWS.md](17-LAWS.md) §2), and whoever brings that takes it. The job here is for getting the most out of it.

### 4.2 How a job goes

Each is an account of its own (`crates/contracts/solvers`, `packages/kit/src/solvers.ts`), which holds all its money and is over at the end.

1. **Begin.** The owner puts in all of what they sell, and says what they want, the `least` of it, the smallest bond, and three times.
2. **Offer**, before `offersEndMs`. A solver lays down a bond and says only a hash:
   ```text
   commitHash = SHA-256("chronolog-ledger/offer/v1" || job || solver || be_u128(amount) || salt)
   ```
   Nobody sees what others offer, and the bond needn't be more than the smallest, so it tells nothing. There are 12 places, since one ask pays to at most 16. In a full job a larger bond takes the place of the smallest, which is paid back at once.
3. **Open**, before `openEndMs`. The solver says amount and salt.
4. **Settle.** Whoever offered most has the first turn of `turnMs`, the next one the second. Of two that are the same the earlier one is first. In their turn a solver pays in just what they offered, and says to whom what was sold goes: to themselves, or straight to the pools they trade it in, in the same transaction. They pay out of what they had before: a transaction can't pay with money that only comes in it (`row:too_little`).
5. **End**, by anybody, once it was done or all turns went by. The owner gets what was paid in, or their own back. Bonds go back, but for those of solvers who never opened their offer or let their turn go by: these are the owner's. The owner may also end it while nobody has offered.

All of what is sold goes to one solver. Several solvers who each do a part, or "so much out for as little in as possible", are not built.

### 4.3 What is proved

Whose turn it is and who loses a bond is a base of its own in plain Rust, proved in Lean over that source (`crates/contracts/offers`), for any number of offers:
- **More goes first** (`more_goes_first`): nobody has a turn while somebody who offers more still waits for theirs.
- **A turn is one's alone** (`turn_is_ones`), **everybody who offered enough has one** (`everybody_has_a_turn`), **and none goes by for nobody** (`no_turn_for_nobody`).
- **Whoever keeps their word loses nothing** (`word_kept`), **and whoever doesn't loses just the bond** (`word_broken`).

Times, hashes and rows around it are tested and not proved. The kernel holds whatever it answers: nothing is made or lost, and what is paid in is what was asked for.

---

## 5. Summary of Security & Resource Bounds

| Property | Mechanism | Enforcement Layer |
| --- | --- | --- |
| Post-quantum secrecy & binding | BLAKE3 / SHA-256 commitments + hash-based STARKs | Confidential row spec & SDK (§2) |
| Zero trusted setup, zero floats | Integer `U256` / `u128` / `u64` fixed-point (`PRICE_SCALE = 1_000_000`) | `auction` base + `solver_auction` + SDK |
| Anti-MEV order independence | Canonical `(max_price_num DESC, bidder_id ASC)` sort + commit-reveal | `auction::clear_uniform_batch` (§3.3) |
| Exact asset & deposit conservation | Kernel atomic takes + `cost + refund == deposit` + `sold + unsold == supply` | Kernel + `auction` base (§3.3) |
| Bounded ask footprint | `MAX_BIDDERS = 6` -> `<= 7` reads, `<= 14` pays (`<= MAX_OF_ASK = 16`) | `solver_auction` contract (§3.2) |
| Unconditional liveness / exit | Anybody may clear from `revealEndMs` on, which pays everybody back | `solver_auction` contract (§3.2) |
| Cross-pool routing without reentrancy | Whoever offers most has the first turn, and a bond for their word | `offers` base + `solvers` contract (§4) |
