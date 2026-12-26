# Spec 27: Flat-Consensus Windowed Sealed Entries & Private Cross-Log Value Messages

**Status:** Draft for review, **not built**. The SDK part of a first version was removed on 2026-12-26, since nothing on a log checked what it made. A sender's device could still see its own message claimed; no claim here about who learns what has been proved.  
**Owns:** `WindowSealedCommit`, `WindowSealedReveal`, `MlKem768EnvelopeMetadata`, `PrivateCrossLogMessage`, `PrivateCrossLogClaim`, and hash preimage tags `chronolog-ledger/{flat-sealed-window,flat-sealed-commit,flat-sealed-ciphertext,flat-sealed-seal,ml-kem-768-ek,private-xlog-mark,private-xlog-msg,private-xlog-envelope,private-xlog-stream}/v1`.  
**Depends on:** [00-CHRONOLOG-REFACTORS.md](00-CHRONOLOG-REFACTORS.md), [01-COMPUTATION-AND-EVIDENCE.md](01-COMPUTATION-AND-EVIDENCE.md), [02-TEMPORAL-SEMANTICS.md](02-TEMPORAL-SEMANTICS.md), [03-RESOURCES-AND-AUTHORITY.md](03-RESOURCES-AND-AUTHORITY.md), [06-COMPOSITION-AND-MINIMAL-CORE.md](06-COMPOSITION-AND-MINIMAL-CORE.md), [10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md), [15-ONE-WAY-FOR-EACH-THING.md](15-ONE-WAY-FOR-EACH-THING.md), [26-CONFIDENTIAL-MARKETS-AND-SOLVERS.md](26-CONFIDENTIAL-MARKETS-AND-SOLVERS.md).

---

## 1. Scope & Cryptographic Baseline

This specification closes the two remaining Phase 5 privacy and anti-MEV design items left open in [Spec 26 §3.4](26-CONFIDENTIAL-MARKETS-AND-SOLVERS.md) and [Spec 15 §2](15-ONE-WAY-FOR-EACH-THING.md):

1. **Part A — Sealed Entries under Flat Member Consensus ([Spec 10](10-MEMBER-CONSENSUS.md)):** A windowed, bond-backed sealed commit-and-reveal protocol that delivers anti-MEV confidentiality and anti-free-option slashing directly over flat member consensus without requiring a central BFT batch proposer or global committee sequence.
2. **Part B — Private Cross-Log Value Messages ([Spec 15 §2](15-ONE-WAY-FOR-EACH-THING.md)):** Unlinkable one-time cross-log claim marks sealed to the receiver via FIPS 203 ML-KEM-768 envelope metadata, keeping value transfers hidden from outsiders on the receiving log while allowing sending-log members with the epoch view to verify the receiver's `shown` mark row and cleanly prune `out/<receiver>/<id>`.

**Strict cryptographic & numeric invariants:**
- **Strictly post-quantum:** ML-DSA-65 (FIPS 204, 1952-byte keys, 3309-byte signatures), ML-KEM-768 (FIPS 203, 1184-byte encapsulation keys, 1088-byte ciphertexts, 32-byte shared secrets), SHA-256, and BLAKE3 (state trees). Zero elliptic curves, zero pairings, zero BLS, zero Groth16, zero trusted setup.
- **Zero floating-point arithmetic:** Every timestamp is a canonical `u64` (`bigint` milliseconds), every economic bond or value amount is a `U256` (`bstr(32)` big-endian unsigned integer), and every canonical wire structure uses Strict Ledger CBOR ([Spec 00 §2.3](00-CHRONOLOG-REFACTORS.md)).
- **Deterministic & self-contained:** Admission, reveal verification, slashing, and outbox pruning depend solely on entry bytes, finalized `ShownPart` rows verified by Chronolog, and signed window parameters — never on local wall clocks, caches, or network timing.

---

## 2. Part A — Sealed Entries under Flat Member Consensus (Spec 10)

### 2.1 Why Committee-Ordered Batch Threshold Encryption Does Not Carry Over

Under an `agreed` / `settled-sequence` committee lane (Malachite BFT), threshold-encrypted ("sealed-until-ordered") entries rely on two global synchronization guarantees:

1. A single batch proposer assembles a globally ordered batch $B_h$ of opaque ciphertexts at height $h$.
2. A threshold committee signs a batch certificate for $B_h$ that makes $B_h$ immutable before any committee member releases decryption shares for height $h$.

Because no entry can ever be inserted into $B_h$ after its certificate exists, releasing decryption shares reveals nothing an adversary can exploit to reorder or insert a competing transaction into $B_h$.

**Flat member consensus ([Spec 10](10-MEMBER-CONSENSUS.md), `members` preset) deliberately omits both guarantees:**

- **No central batch proposer and no global height:** Entries are ordered deterministically by authored time `(authorTime, factId)` across independent per-topic and per-row histories.
- **Self-closing time windows:** Present members vote on what comes next in each topic and issue per-topic closings (`closed` up to time `T`).

Attempting to port committee-ordered threshold encryption directly to flat member consensus fails in two concrete ways:

1. **Authored-time undercutting (back-dated front-running):** If threshold key holders decrypt entries for a topic before every honest quorum has finalized a closing at `T`, an adversary observing the plaintext of an entry dated $t_1 < T$ can author a competing entry dated $t_0 < t_1$ on an unclosed peer view and legally win `(authorTime, factId)` order ahead of the victim.
2. **Cross-topic closing skew:** Multi-topic transactions touch multiple independent topics whose Spec 10 closings finalize asynchronously. Releasing a global epoch key as soon as Topic A closes leaks ciphertexts that also target Topic B while Topic B's closing at `T` is still open.

### 2.2 The Flat-Consensus Windowed Sealed-Entry Protocol

Instead of relying on a central BFT proposer, flat member consensus binds sealed entries to an explicit, topic-scoped **closing cut** `windowCloseMs` and pairs it with an escrowed **`revealBond`** that eliminates free-option griefing.

A sealed execution window is uniquely identified by its canonical parameters:

```text
windowId = SHA-256(
  "chronolog-ledger/flat-sealed-window/v1"
  || len_prefixed_utf8(domainId)
  || canonical_cbor(sorted_unique(targetTopics))
  || be_u64(windowCloseMs)
  || be_u64(revealDeadlineMs)
  || bondAsset (32 B)
)
```

where `targetTopics` is a non-empty, lexicographically sorted, duplicate-free list of topic names, and `windowCloseMs < revealDeadlineMs`.

#### Phase 1 — Sealed Commit Before Window Close (`authorTimeMs < windowCloseMs`)

1. **Sealing:** The author chooses a fresh 32-byte random `salt` and seals `plaintextIntent` (e.g., a bid, swap wish, or solver offer) using a post-quantum SHA-256 counter-mode stream + MAC keyed by:
   ```text
   maskKey = SHA-256(
     "chronolog-ledger/flat-sealed-seal/v1"
     || windowId (32 B) || author (32 B) || salt (32 B) || epochSharedSecret (0 or 32 B)
   )
   encryptedBytes = plaintextIntent XOR SHA256_CTR_STREAM(maskKey, len(plaintextIntent))
   authTag        = SHA-256("chronolog-ledger/flat-sealed-seal/v1" || "mac" || maskKey || encryptedBytes)
   ciphertext     = encryptedBytes || authTag
   ciphertextHash = SHA-256(
     "chronolog-ledger/flat-sealed-ciphertext/v1"
     || windowId (32 B) || author (32 B) || ciphertext
   )
   ```
   - In **self-committed mode** (zero committee assumption), `epochSharedSecret` is empty (`0` bytes) and `kemCiphertextHash` is `null`.
   - In **optional topic-epoch ML-KEM-768 mode**, the author encapsulates a 32-byte `epochSharedSecret` under the window's topic-scoped ML-KEM-768 key (producing a 1088-byte `kemCiphertext`), sets `kemCiphertextHash = SHA-256("chronolog-ledger/flat-sealed-ciphertext/v1" || "kem" || kemCiphertext)`, and publishes the ciphertext so epoch-key holders can open the entry after `windowCloseMs` closes across ALL `targetTopics` even if the author goes offline.
2. **Deterministic Commit ID:**
   ```text
   commitId = SHA-256(
     "chronolog-ledger/flat-sealed-commit/v1"
     || windowId (32 B)
     || author (32 B)
     || canonical_cbor(targetTopics)
     || be_u64(windowCloseMs)
     || ciphertextHash (32 B)
     || u256_be(revealBond) (32 B)
   )
   ```
3. **Admission & Window Close:** The author submits `WindowSealedCommit` with `authorTimeMs < windowCloseMs`, locking `revealBond >= minRevealBond > 0` of `bondAsset` into window escrow.
   - Any commit with `authorTimeMs >= windowCloseMs` MUST be refused (`COMMIT_AFTER_WINDOW_CLOSE`).
   - Duplicate `commitId` submissions MUST be refused (`DUPLICATE_COMMIT`).
   - Flat consensus members order admitted commits strictly by `(authorTimeMs, factId)` without seeing `plaintextIntent`.
   - Once every topic in `targetTopics` reaches a finalized Spec 10 closing at or beyond `windowCloseMs`, the admitted commit set for `windowId` is **completely frozen**: no later commit can ever enter with `authorTimeMs < windowCloseMs`.

#### Phase 2 — Reveal After Window Close (`windowCloseMs <= revealAtMs <= revealDeadlineMs`)

1. **Strict Lower & Upper Boundary Enforcement:**
   - Any reveal dated `revealAtMs < windowCloseMs` MUST be refused (`REVEAL_BEFORE_WINDOW_CLOSE`). No plaintext may be accepted while the commit window is still open.
   - Any reveal dated `revealAtMs > revealDeadlineMs` MUST be refused (`REVEAL_AFTER_DEADLINE`).
2. **Cryptographic Opening Verification:** The kernel/verifier checks:
   - `commitId` exists in the admitted commit set and is still in `'committed'` state (no double-reveal, no reveal after slashing).
   - `SHA-256("chronolog-ledger/flat-sealed-ciphertext/v1" || windowId || author || reveal.ciphertext) == commit.ciphertextHash`.
   - If `commit.kemCiphertextHash != null`, `reveal.kemCiphertext` is 1088 bytes and matches `commit.kemCiphertextHash`.
   - Re-sealing `(windowId, author, reveal.plaintextIntent, reveal.salt, epochSharedSecret)` reproduces `reveal.ciphertext` byte-for-byte (rejecting any tampered ciphertext, plaintext, or salt).
3. **Order-Independent Canonical Batch Execution:**
   - Upon valid reveal, the author's `revealBond` is marked for 100% refund.
   - All revealed intents in the window are executed in **canonical order-independent batch order** — sorted deterministically by `(SHA-256(plaintextIntent) ASC, commitId ASC)` (or cleared by Spec 26's order-independent `auction::clear_uniform_batch` / `select_best_solver`).
   - Because batch execution is mathematically invariant under any permutation of commit `(authorTimeMs, factId)` order and any permutation of reveal arrival order, neither clock manipulation nor reveal timing confers MEV advantage.

#### Phase 3 — Anti-Free-Option Slashing (`atMs > revealDeadlineMs`)

Without a bond, a commit-reveal participant holds a **free option**: commit before `windowCloseMs`, observe price moves or rival reveals during `[windowCloseMs, revealDeadlineMs]`, and selectively withhold their reveal whenever execution would be unfavorable.

- After `revealDeadlineMs` (`atMs > revealDeadlineMs`), any participant may permissionlessly invoke `slashUnrevealedCommits(atMs)`.
- Invoking slashing while `atMs <= revealDeadlineMs` MUST be refused (`REVEAL_WINDOW_STILL_OPEN`).
- Every commit still in `'committed'` state transitions permanently to `'slashed'`, forfeiting 100% of its `revealBond` to `slashRecipient` (e.g., honest-revealer reward pool, protocol treasury, or burn address).
- Every commit in `'revealed'` state receives 100% of its `revealBond` back.
- **Exact Conservation Invariant:**
  $$\sum_{c \in \text{admitted}} c.\text{revealBond} = \sum_{c \in \text{pending}} c.\text{revealBond} + \sum_{c \in \text{revealed}} c.\text{revealBond} + \sum_{c \in \text{slashed}} c.\text{revealBond}$$
  After `slashUnrevealedCommits` completes, $\text{pending} = \emptyset$, so $\text{refundedTotal} + \text{slashedTotal} = \text{totalEscrowed}$ with exact `U256` integer equality and zero dust.

---

## 3. Part B — Private Cross-Log Value Messages (Spec 15 §2)

### 3.1 Threat Model & Spec 15 §2 Visibility Asymmetry

Standard cross-log messages ([Spec 15 §2](15-ONE-WAY-FOR-EACH-THING.md), `MultiLedgerHub`) write `out/<receiver>/<id>` on the sending log and record `crossLogMarkId(senderLogId, senderDomainId, messageId)` on the receiving log. Because `senderLogId` and `messageId` are public inputs to that mark, outsiders observing the receiving log learn which sending log and outbox row originated every claim.

Spec 15 §2 states the exact privacy property required for private cross-log value messages:

> *"Hidden messages with value need no rule of their own. The receiving log doesn't see which row was taken. The sending log's members can work out the mark of each of their rows, so one of them shows row and mark, and the row goes. That tells them nothing they couldn't work out before. **So such a message is hidden from the receiving log, and not from the sending one.**"*

### 3.2 Unlinkable One-Time Mark & Post-Quantum ML-KEM-768 Envelope

1. **Unlinkable One-Time Mark:**
   For each private cross-log value message with 32-byte `messageId`, the sender generates a fresh 32-byte high-entropy `recipientSecret` and computes:
   ```text
   privateMark = SHA-256(
     "chronolog-ledger/private-xlog-mark/v1"
     || recipientSecret (32 B)
     || messageId (32 B)
   )
   ```
   - To any outsider on the receiving log (who does not hold `recipientSecret`), `privateMark` is computationally indistinguishable from a uniform 32-byte random value and reveals neither `senderLogId` nor `messageId` nor `out/<receiver>/<id>`.
   - On the receiving log's state tree, the mark is stored solely at:
     ```text
     ['tree', 'marks/private-xlog', privateMark]
     ```
2. **ML-KEM-768 Sealed Envelope Metadata:**
   The sender encapsulates a 32-byte shared secret `ss` to the receiver's FIPS 203 ML-KEM-768 public encapsulation key `ek` (`1184` bytes, identified by `recipientKemKeyId = SHA-256("chronolog-ledger/ml-kem-768-ek/v1" || ek)`), producing a `1088`-byte `kemCiphertext`.
   Using `ss`, the sender encrypts the canonical CBOR of `{ recipientSecret, messageId, assetId, amount, memo }` via a domain-separated SHA-256 counter-mode keystream (`"chronolog-ledger/private-xlog-stream/v1"`) and authenticates the envelope with:
   ```text
   envelopeTag = SHA-256(
     "chronolog-ledger/private-xlog-envelope/v1"
     || kemCiphertext (1088 B)
     || recipientKemKeyId (32 B)
     || sealedPayload
     || ss (32 B)
   )
   ```
   Only the receiver holding the ML-KEM-768 decapsulation key (or a sending-log member authorized to read the sending log's epoch view) can recover `recipientSecret` and compute `privateMark`.

### 3.3 Permanent Claiming (Zero Expiry for Value Messages)

Consistent with [Spec 15 §2](15-ONE-WAY-FOR-EACH-THING.md):

- **Value messages NEVER expire:** Every `PrivateCrossLogMessage` carrying economic value MUST have `amount > 0` and `expiresAtMs == null`. Any attempt to attach an expiry timestamp to a private value message MUST be refused (`VALUE_MESSAGE_NO_EXPIRY`).
- **Permanent 32-byte replay mark:** When the receiver claims the message (`claimPrivateMessage`), the receiving log verifies that `marks/private-xlog/<privateMark>` is absent, writes the permanent `PrivateCrossLogClaim` (`permanent: true`), and NEVER deletes that mark.
- **Zero leakage on the receiving log:** `PrivateCrossLogClaim` stores ONLY `{ privateMark, receiverLogId, receiverDomainId, claimTxId, claimedAtMs, permanent }` — never `senderLogId`, `senderDomainId`, or `messageId`.
- **Replay immunity:** Any second claim attempt using the same `privateMark` is deterministically rejected (`PRIVATE_XLOG_ALREADY_CLAIMED`), even arbitrarily far in the future and even after the sender has pruned its outbox row.

### 3.4 Sender Outbox Pruning via Receiver `ShownPart`

Because sending-log members with the epoch view know `(messageId, recipientSecret)` for every `out/<receiver>/<id>` row:

1. Any sending-log member derives `expectedMark = SHA-256("chronolog-ledger/private-xlog-mark/v1" || recipientSecret || messageId)`.
2. That member obtains a Chronolog `ShownPart` ([Spec 06](06-COMPOSITION-AND-MINIMAL-CORE.md), Chronolog `docs/SHOWN.md`) under a finalized state root of the receiving log proving that the state-tree row `['tree', 'marks/private-xlog', expectedMark]` exists with non-null value.
3. Chronolog verifies the `ShownPart`'s finality root and Merkle proof before the ledger runs.
4. `pruneSenderOutbox` verifies:
   - The outbox row `out/<receiver>/<id>` exists and is not yet pruned.
   - The `ShownPart` is canonically encoded and matches the message's `(receiverLogId, receiverDomainId)` (or configured Chronolog `source`).
   - `ShownPart.rows` contains a proved row whose path equals `['tree', 'marks/private-xlog', expectedMark]` with `value != null`.
5. Only when all checks succeed does the sending log delete `out/<receiver>/<id>`.
   - Outsiders on the receiving log STILL cannot correlate `expectedMark` with `senderLogId` or `out/<receiver>/<id>`.
   - The receiver's permanent mark remains in place, preserving replay protection forever.

---

## 4. Canonical CBOR Schemas

All wire records use Strict Ledger CBOR ([Spec 00 §2.3](00-CHRONOLOG-REFACTORS.md)): text map keys sorted by byte length then UTF-8 lexicographical order, `u64` unsigned integers, `Amount` as 32-byte big-endian `U256` byte strings, `Id` as 32-byte byte strings, and zero floats.

```text
WindowSealedCommit := {
  author:            Id,                // 32-byte principalId of commit author
  factId:            Id,                // 32-byte Spec 10 factId (tie-breaker after authorTimeMs)
  commitId:          Id,                // 32-byte deterministic commit digest
  windowId:          Id,                // 32-byte flat-consensus sealed window digest
  revealBond:        Amount,            // U256 > 0 escrowed anti-free-option bond
  authorTimeMs:      u64,               // Spec 10 authored timestamp; MUST be < windowCloseMs
  targetTopics:      [text],            // non-empty sorted unique topic names
  windowCloseMs:     u64,               // closing cut timestamp across all targetTopics
  ciphertextHash:    Id,                // SHA-256(FLAT_SEALED_CIPHERTEXT_TAG || windowId || author || ciphertext)
  kemCiphertextHash: Id | null,         // optional SHA-256 binding for 1088-byte epoch ML-KEM-768 ciphertext
}

WindowSealedReveal := {
  salt:            Id,                  // 32-byte sealing salt
  author:          Id,                  // 32-byte principalId matching commit.author
  commitId:        Id,                  // 32-byte commitId matching commit.commitId
  windowId:        Id,                  // 32-byte windowId matching commit.windowId
  ciphertext:      bytes,               // encryptedBytes || authTag (32 B)
  revealAtMs:      u64,                 // MUST satisfy windowCloseMs <= revealAtMs <= revealDeadlineMs
  kemCiphertext:   bytes(1088) | null,  // optional FIPS 203 ML-KEM-768 ciphertext (1088 bytes)
  plaintextIntent: bytes,               // revealed canonical intent bytes
}

MlKem768EnvelopeMetadata := {
  kemAlg:            "ml-kem-768",      // strictly FIPS 203 ML-KEM-768
  envelopeTag:       Id,                // 32-byte post-quantum MAC authenticating envelope
  kemCiphertext:     bytes(1088),       // FIPS 203 ML-KEM-768 ciphertext
  sealedPayload:     bytes,             // SHA-256-CTR encrypted private payload CBOR
  recipientKemKeyId: Id,                // SHA-256("chronolog-ledger/ml-kem-768-ek/v1" || ek[1184])
}

PrivateCrossLogMessage := {
  amount:           Amount,             // U256 > 0 (carries economic value)
  assetId:          Id,                 // 32-byte resourceId
  envelope:         MlKem768EnvelopeMetadata,
  messageId:        Id,                 // 32-byte unique cross-log message id
  createdAtMs:      u64,                // creation timestamp on sending log
  expiresAtMs:      u64 | null,         // MUST be null for all value messages (Spec 15 §2)
  senderLogId:      Id,                 // 32-byte sending log id
  receiverLogId:    Id,                 // 32-byte receiving log id
  senderDomainId:   domainId,           // sending domain id
  receiverDomainId: domainId,           // receiving domain id
}

PrivateCrossLogClaim := {
  claimTxId:        Id,                 // 32-byte claiming transaction id on receiving log
  permanent:        bool,               // MUST be true for value messages (Spec 15 §2)
  claimedAtMs:      u64,                // claim timestamp on receiving log
  privateMark:      Id,                 // SHA-256("chronolog-ledger/private-xlog-mark/v1" || recipientSecret || messageId)
  receiverLogId:    Id,                 // 32-byte receiving log id
  receiverDomainId: domainId,           // receiving domain id
}
```

---

## 5. Hash Preimage Tag Registry

Every digest uses Chronolog's SHA-256 `prefixedHash(tag, ...parts)` with prefix-free ASCII tags:

| Tag | Preimage Structure | Purpose |
| :--- | :--- | :--- |
| `chronolog-ledger/flat-sealed-window/v1` | `len_utf8(domainId) \|\| cbor(targetTopics) \|\| be_u64(windowCloseMs) \|\| be_u64(revealDeadlineMs) \|\| bondAsset[32]` | Deterministic flat-consensus sealed window id |
| `chronolog-ledger/flat-sealed-commit/v1` | `windowId[32] \|\| author[32] \|\| cbor(targetTopics) \|\| be_u64(windowCloseMs) \|\| ciphertextHash[32] \|\| u256_be(revealBond)[32]` | Deterministic `WindowSealedCommit.commitId` |
| `chronolog-ledger/flat-sealed-ciphertext/v1` | `windowId[32] \|\| author[32] \|\| ciphertext` (or `"kem" \|\| kemCiphertext[1088]`) | Ciphertext & optional ML-KEM-768 binding hash |
| `chronolog-ledger/flat-sealed-seal/v1` | `windowId[32] \|\| author[32] \|\| salt[32] \|\| epochSecret` (plus counter / `"mac"` domain) | Post-quantum SHA-256-CTR stream & MAC key derivation |
| `chronolog-ledger/ml-kem-768-ek/v1` | `ek[1184]` | Canonical 32-byte identifier of a FIPS 203 ML-KEM-768 public key |
| `chronolog-ledger/private-xlog-mark/v1` | `recipientSecret[32] \|\| messageId[32]` | Unlinkable one-time cross-log claim mark (Spec 15 §2) |
| `chronolog-ledger/private-xlog-msg/v1` | `senderLogId[32] \|\| len_utf8(senderDomainId) \|\| receiverLogId[32] \|\| len_utf8(receiverDomainId) \|\| assetId[32] \|\| u256_be(amount)[32] \|\| be_u64(createdAtMs) \|\| nonce[32]` | Deterministic cross-log message id |
| `chronolog-ledger/private-xlog-envelope/v1` | `kemCiphertext[1088] \|\| recipientKemKeyId[32] \|\| sealedPayload \|\| sharedSecret[32]` | Post-quantum authentication tag for ML-KEM-768 sealed metadata |
| `chronolog-ledger/private-xlog-stream/v1` | `sharedSecret[32] \|\| kemCiphertext[1088] \|\| be_u32(blockIndex)` | Post-quantum SHA-256-CTR keystream block for envelope metadata |

---

## 6. Security Invariants Summary

| Invariant | Protocol Rule | Violation Code |
| :--- | :--- | :--- |
| Strict window close boundary (no late commits) | `commit.authorTimeMs < windowCloseMs` | `COMMIT_AFTER_WINDOW_CLOSE` |
| Strict reveal start boundary (no premature leakage) | `reveal.revealAtMs >= windowCloseMs` | `REVEAL_BEFORE_WINDOW_CLOSE` |
| Strict reveal deadline boundary | `reveal.revealAtMs <= revealDeadlineMs` | `REVEAL_AFTER_DEADLINE` |
| Ciphertext & plaintext tamper resistance | `ciphertextHash` and SHA-256-CTR MAC must match byte-for-byte | `CIPHERTEXT_HASH_MISMATCH` / `PLAINTEXT_TAMPERED` |
| Anti-free-option slashing & exact bond conservation | Unrevealed commits forfeit `revealBond` after `revealDeadlineMs`; `refunded + slashed == escrowed` | `REVEAL_WINDOW_STILL_OPEN` |
| Order-independent execution (MEV removal) | Canonical batch sorted by `(SHA-256(plaintextIntent), commitId)`, invariant to commit/reveal order | Guaranteed by construction |
| Zero expiry on cross-log value messages | `PrivateCrossLogMessage.expiresAtMs === null` and `amount > 0` | `VALUE_MESSAGE_NO_EXPIRY` |
| Receiver-side unlinkability & permanent replay guard | Receiving log stores ONLY opaque 32-byte `privateMark` (`permanent: true`) | `PRIVATE_XLOG_ALREADY_CLAIMED` |
| Authenticated sender outbox pruning | `out/<receiver>/<id>` deleted ONLY against canonical `ShownPart` proving `marks/private-xlog/<expectedMark>` exists with non-null value | `SHOWN_PART_INVALID` / `SHOWN_MARK_MISSING` |
