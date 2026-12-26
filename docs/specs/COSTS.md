# What a fold and a replica cost

## Rust Wasm kernel (measured 26 December 2026, `node --import tsx bench/rust-kernel.ts`)

**Machine:** 13th Gen Intel Core i7-1360P (16 threads), Node v22.22.1, 100 runs per row (10 warm-up), CPU ms via `TestLedger` + `boundOf`.

| Workload | Fastest | 10th percentile | Median | Bound fuel | Run fuel | Payload | Load |
| :-- | --: | --: | --: | --: | --: | --: | --: |
| plain transfer | 0.87 ms | 1.14 ms | 1.80 ms | 10,885 | 10,885 | 3,911 B | 3.8–3.8 |
| multi-row take (4 rows) | 0.95 ms | 1.01 ms | 1.59 ms | 19,681 | 19,681 | 4,707 B | 3.8–3.8 |
| account contract payment | 2.32 ms | 2.71 ms | 4.92 ms | 66,956 | 66,956 | 7,504 B | 3.8–3.8 |
| pool swap (`market.wasm`) | 1.91 ms | 2.15 ms | 2.46 ms | 63,830 | 63,830 | 4,441 B | 3.8–3.8 |

---

**Historical baseline (first kernel, JavaScript in QuickJS, 22 December 2026 — deleted):** kept for comparison. The two were not measured in the same way. Nothing here is a promise or a rule.

**Owed:** a test that an ask takes no more than the 40,000 units that Spec 03 §2.2 counts for it. Measured once on 23 December 2026 with Chronolog's own engine, that is about three times what an ask takes: a payment out of an account 1.06 ms in a batch of 128, a plain one 0.45 ms, both with their signature check, and some 13 ms to take in a contract of 110 KB for the first time.

**Machine:** 13th Gen Intel Core i7-1360P (4 fast cores, 8 slow ones, 16 threads), Node 24.22.1, Chronolog 0.3.3. Other work ran all the time, so every table gives the load. Times are CPU time, not waiting. The fastest fold says most about the code. The median also holds the slow cores and the shared caches.

## One fold

`pnpm bench:fold`, 200 folds a row. *Start* is a command the ledger does not know, so it is what a fold costs before the ledger does anything. *Pay* is a plain payment, each from another account. *Lock* puts a coin in escrow: one predicate and three signatures.

| Fold | Accounts | Fastest | 10th percentile | Median | SHA-256 calls | Hashed | Load |
| :-- | --: | --: | --: | --: | --: | --: | --: |
| start | 500 | 6.4 ms | 7.0 ms | 7.9 ms | 0 | 0 | 33 |
| pay | 500 | 27.1 ms | 35.8 ms | 40.6 ms | 544 | 114 KB | 31–33 |
| start | 20,000 | 4.2 ms | 6.3 ms | 7.0 ms | 0 | 0 | 30 |
| pay | 20,000 | 25.8 ms | 44.0 ms | 49.3 ms | 895 | 197 KB | 30–31 |
| lock | – | 109.2 ms | 133.2 ms | 188.5 ms | 48 | 40 KB | 25–31 |

**Where a payment's time goes** (20,000 accounts; a sampling profile of 250 folds, load 21–27):

| Part | Share |
| :-- | --: |
| QuickJS running the ledger's code, the start included | 54% |
| The tree, on the host | 27% |
| – hashing | 11% |
| – encoding and storing pages | 8% |
| – decoding pages, 45 to 85 KB of them | 8% |
| Bytes crossing from QuickJS to the host, as arrays of numbers | 15% |
| The signature (0.7 ms) | 2% |
| The sandbox around it | 2% |

Inside QuickJS, the calls of one payment were recorded and run again by themselves in the same engine, without the sandbox (fastest of 8, load 20–25): CBOR encoding 2.7 ms, hex 2.7 ms, bytes made ready for SHA-256 1.9 ms, CBOR to and from the ledger's values 1.7 ms, CBOR decoding 1.7 ms, comparing bytes 0.9 ms, UTF-8 0.2 ms. The ledger's own rules are what is left, about 5 ms; that is an estimate.

**Hashing.** A payment at 20,000 accounts takes about 2,500 SHA-256 compressions, from 1,800 to 3,600 (8 runs of 30 payments, counted; one sender a run). The spread is the sender's: how large the pages on the way to an account are is chance. All but about 150 are the tree's. Where one run's 1,890 went: chunk boundaries 683, Merkle nodes inside a page 515, entries 525, the key of the signature cache 84, the rest 85. A fold does not check a witness: Chronolog reads pages from its own store without hashing them.

**Predicates.** The WASM interpreter takes 0.6 to 1 ms of a *lock*. Most of the rest is QuickJS decoding, checking and encoding the predicate's program, which happens three times each time it is used.

## One replica

From `pnpm bench:transfers`, 500 accounts, no network delay, with Chronolog's own counters read out. This ran on a copy of Chronolog 0.3.3 with two changes, both on their way into 0.4.0: the authority domain closes under steady writes ([Spec 00 §5.1](00-CHRONOLOG-REFACTORS.md)), and the hash of a closing statement is remembered. The first two columns also carry the profiler.

| Per payment, on one member | 1 member, 5/s | 4 members, 3/s | 4 members, as many as they take (5.8/s) |
| :-- | --: | --: | --: |
| CPU | 112 ms | 167–174 ms | 91–96 ms |
| Folds | 1.8 | 1.9–2.1 | 1.5–1.6 |
| Signatures made | 2.5 | 1.8–2.0 | 0.4–0.5 |
| Signatures checked | 1.8 | 7.4–7.5 | 2.5–2.6 |
| Payments in a batch | 1.3 | 1.8 | 21 |
| Load | 19–24 | 21–32 | 34 |

* **A payment is folded about twice:** when it arrives, and in the order its batch settles. Folding a fact again because an earlier one came late adds little.
* **Folds are half of a member's time** with 4 members at 3/s (48–49%) and 61% with one member at 5/s. With 4 members the rest is Chronolog's: making signatures 7–8%, taking in the others' closings 5–6%, finality 5%, its own closings 4–5%, garbage collection 4–6%, checking signatures 4%, and many small parts.
* **So a kernel that cost nothing would at most halve the work of a member of four** at that rate. It helps more when batches are large and signatures few.

## The rules in Rust: instructions for each unit they count

The rules count what a transition costs ([Spec 03 §2.2](03-RESOURCES-AND-AUTHORITY.md)), and Chronolog's meter counts the instructions their module takes. A replica stops what takes more than 2,000 instructions a unit, so nothing may take more than 500. `conformance/work.test.ts` measures everything there is a scenario for. It has to run on the release build: the quick one that tests may use takes up to a third more.

On 23 December 2026, for `rust-tree` at 95732cb. The meter counts instructions and not time, so the load does not matter, and another machine gives the same for the same module. **Built and measured on:** 13th Gen Intel Core i7-1360P, Node 24.22.1, rustc 1.94.1.

| The dearest | Instructions a unit | Instructions | Units |
| :-- | --: | --: | --: |
| Steps: products | 424 | 1,679,573,770 | 3,963,908 |
| Steps: quotients | 389 | 1,542,730,667 | 3,963,908 |
| A program with many types, added | 381 | 32,947,687 | 86,368 |
| Steps: products divided | 380 | 1,504,376,418 | 3,963,908 |
| Steps: large values made | 349 | 1,381,559,579 | 3,963,908 |
| Steps: lists written | 342 | 1,355,059,443 | 3,963,908 |
| A definition with its first supply | 331 | 7,975,946 | 24,073 |
| Steps: short hashes | 312 | 1,234,910,063 | 3,963,908 |
| Evidence with a mebibyte of steps, shown | 305 | 625,667,510 | 2,051,221 |
| 32 full objects moved | 299 | 480,715,593 | 1,610,044 |
| A transition that does nothing | 277 | 6,577,957 | 23,770 |

Telling the most a payload can cost takes at most 127 a unit. Until that day a transaction was hashed anew by each part of the program that needed its id, its programs' hashes or its topics; adding a program then took 1,070 a unit in a quick build.
