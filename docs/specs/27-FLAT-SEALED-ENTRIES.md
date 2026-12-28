# Spec 27: Flat-Consensus Windowed Sealed Entries & Private Cross-Log Value Messages

**Status:** Part A is built as two contracts (§2.1), and its shorter form is open (§2.2). **Part B is a draft and not built.** The SDK part of a first version was removed on 2026-12-26, since nothing on a log checked what it made. A sender's device could still see its own message claimed; no claim here about who learns what has been proved.  
**Owns:** `MlKem768EnvelopeMetadata`, `PrivateCrossLogMessage`, `PrivateCrossLogClaim`, and hash preimage tags `chronolog-ledger/{ml-kem-768-ek,private-xlog-mark,private-xlog-msg,private-xlog-envelope,private-xlog-stream}/v1`.  
**Depends on:** [00-CHRONOLOG-REFACTORS.md](00-CHRONOLOG-REFACTORS.md), [01-COMPUTATION-AND-EVIDENCE.md](01-COMPUTATION-AND-EVIDENCE.md), [02-TEMPORAL-SEMANTICS.md](02-TEMPORAL-SEMANTICS.md), [03-RESOURCES-AND-AUTHORITY.md](03-RESOURCES-AND-AUTHORITY.md), [06-COMPOSITION-AND-MINIMAL-CORE.md](06-COMPOSITION-AND-MINIMAL-CORE.md), [10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md), [15-ONE-WAY-FOR-EACH-THING.md](15-ONE-WAY-FOR-EACH-THING.md), [26-CONFIDENTIAL-MARKETS-AND-SOLVERS.md](26-CONFIDENTIAL-MARKETS-AND-SOLVERS.md).

---

## 1. Scope & Cryptographic Baseline

Two things that [Spec 26](26-CONFIDENTIAL-MARKETS-AND-SOLVERS.md) and [Spec 15 §2](15-ONE-WAY-FOR-EACH-THING.md) left open:

1. **Part A — Sealed Entries under Flat Member Consensus ([Spec 10](10-MEMBER-CONSENSUS.md)):** how somebody can offer something that nobody sees until it is too late to act on it, and has to stand by it.
2. **Part B — Private Cross-Log Value Messages ([Spec 15 §2](15-ONE-WAY-FOR-EACH-THING.md)):** Unlinkable one-time cross-log claim marks sealed to the receiver via FIPS 203 ML-KEM-768 envelope metadata, keeping value transfers hidden from outsiders on the receiving log while allowing sending-log members with the epoch view to verify the receiver's `shown` mark row and cleanly prune `out/<receiver>/<id>`.

**Strict cryptographic & numeric invariants:**
- **Strictly post-quantum:** ML-DSA-65 (FIPS 204, 1952-byte keys, 3309-byte signatures), ML-KEM-768 (FIPS 203, 1184-byte encapsulation keys, 1088-byte ciphertexts, 32-byte shared secrets), SHA-256, and BLAKE3 (state trees). Zero elliptic curves, zero pairings, zero BLS, zero Groth16, zero trusted setup.
- **Zero floating-point arithmetic:** Every timestamp is a canonical `u64` (`bigint` milliseconds), every economic bond or value amount is a `U256` (`bstr(32)` big-endian unsigned integer), and every canonical wire structure uses Strict Ledger CBOR ([Spec 00 §2.3](00-CHRONOLOG-REFACTORS.md)).
- **Deterministic & self-contained:** Admission and outbox pruning depend solely on entry bytes, finalized `ShownPart` rows verified by Chronolog — never on local wall clocks, caches, or network timing.

---

## 2. Part A — Sealed Entries under Flat Member Consensus (Spec 10)

### 2.1 Built: say a hash, open it later, and lose something if you don't

Two contracts do this (Spec 26 §3 and §4). Offers come in as hashes until a time, and are opened between that and a second one. Whoever doesn't open theirs loses a forfeit or a bond, which goes to whoever had to wait for them. What comes out doesn't depend on who was there first, but for offers that are the same. An earlier draft of this part had windows, bonds and slashing as rules of the ledger beside those contracts. They would have done the same thing a second time, so they went:

| What the draft had | Where it is |
| --- | --- |
| A window with two times | The round or job, a contract with its own times |
| `revealBond`, and slashing after the deadline | `forfeit` in the auction, `leastBond` in a job, handed out when it is cleared or ended |
| Execution in an order that nobody can influence | `auction::clear_uniform_batch` and `offers::place`, both proved |
| A window over several topics | Not needed: all that is decided together is one contract, which lies in one topic |
| No reveal before the window has closed on every member's side | Whoever reveals waits until the first time is final (Spec 26 §3.2) |

### 2.2 Open: one step instead of two

Whoever seals an offer has to come back and open it. With a key that comes out by itself once the time is final they wouldn't. The members would have to hold it in parts, give out their part only when everything dated before the end is final in the contract's topic, and make a new one for each window. Otherwise somebody who sees an offer early could date their own back to before it.

An ordering committee has such a key (Spec 10), since a batch it has signed can't get another entry. Members who order by written time have none, and there is no split key for ML-KEM-768 in Chronolog yet. It would be built there. Until then the two steps are what there is.

---

## 3. Part B — Private Cross-Log Value Messages (Spec 15 §2)

> **Not to be built.** Hidden coins do its work, and [28 §6.5](28-WHAT-IS-LEFT-TO-BUILD.md) says what stays visible. The text stays until the owner has looked at that.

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
| `chronolog-ledger/ml-kem-768-ek/v1` | `ek[1184]` | Canonical 32-byte identifier of a FIPS 203 ML-KEM-768 public key |
| `chronolog-ledger/private-xlog-mark/v1` | `recipientSecret[32] \|\| messageId[32]` | Unlinkable one-time cross-log claim mark (Spec 15 §2) |
| `chronolog-ledger/private-xlog-msg/v1` | `senderLogId[32] \|\| len_utf8(senderDomainId) \|\| receiverLogId[32] \|\| len_utf8(receiverDomainId) \|\| assetId[32] \|\| u256_be(amount)[32] \|\| be_u64(createdAtMs) \|\| nonce[32]` | Deterministic cross-log message id |
| `chronolog-ledger/private-xlog-envelope/v1` | `kemCiphertext[1088] \|\| recipientKemKeyId[32] \|\| sealedPayload \|\| sharedSecret[32]` | Post-quantum authentication tag for ML-KEM-768 sealed metadata |
| `chronolog-ledger/private-xlog-stream/v1` | `sharedSecret[32] \|\| kemCiphertext[1088] \|\| be_u32(blockIndex)` | Post-quantum SHA-256-CTR keystream block for envelope metadata |

---

## 6. Security Invariants Summary

| Invariant | Protocol Rule | Violation Code |
| :--- | :--- | :--- |
| Zero expiry on cross-log value messages | `PrivateCrossLogMessage.expiresAtMs === null` and `amount > 0` | `VALUE_MESSAGE_NO_EXPIRY` |
| Receiver-side unlinkability & permanent replay guard | Receiving log stores ONLY opaque 32-byte `privateMark` (`permanent: true`) | `PRIVATE_XLOG_ALREADY_CLAIMED` |
| Authenticated sender outbox pruning | `out/<receiver>/<id>` deleted ONLY against canonical `ShownPart` proving `marks/private-xlog/<expectedMark>` exists with non-null value | `SHOWN_PART_INVALID` / `SHOWN_MARK_MISSING` |
