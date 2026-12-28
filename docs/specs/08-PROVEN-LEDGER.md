# 08 — One Rust Core, and Proofs That a Ledger Kept Its Rules

**A study, kept for what it measured** (spec 09 rests on its figures). What it plans is not built, and its spikes (`spikes/proven`, `spikes/count`) are not kept: nothing here is checked now.

**Status:** A plan with a working spike (2026-12-23). Spike: `spikes/proven` (Rust, Flock `d5050a6`). Counts behind section 1: `spikes/count`.
**Marks:** *measured* means run here and timed; *computed* means worked out from measured parts; *claimed* means others' figures, not checked here.
**Machines:** laptop = i7-1360P, 16 threads, shared and busy (load 20–60). Desktop = Ryzen 5 8645HS, 6 cores, 14 GB, runs hot (76–99 °C). Card = RTX 4060 8 GB, in the desktop's owner's machine.

## 0. The answer in short

Yes, it is feasible. Proving a batch of plain payments, FORS signatures included, takes about 7 ms of one desktop core a payment (2.4 ms on its 6 cores) from 256 payments up. Memory decides who can prove: 2.9 GB for 256 payments, 7.4 GB for 1,024, about 5.5 MB more a payment. Checking a proof takes 14–24 ms on 6 cores, 38–54 ms on one, nearly whatever the batch; in a browser's WebAssembly 163–165 ms at 256 payments, once the circuit is at hand. A proof is 360–560 KiB.

What it takes: one Rust core with one tree format and one signature for daily payments, used by replicas and by the prover alike. That core is worth building even without proofs: it runs a payment in 18–20 µs natively and 23–26 µs in WebAssembly, signature check included, against 28–62 ms for a fold today. That is the plain payment of section 3 (numbered accounts, FORS). A transition in today's form carries ML-DSA-65 signatures, and one check alone is about 0.43 ms natively and 0.7–1.4 ms in WebAssembly.

A batch proof makes a ledger **checkable, not private** (section 7).

## 1. Where the work goes today

Counted by hooking SHA-256 in the present kernel (*measured*, compressions of 64 bytes):

| A step of… | 100 accounts | 20,000 accounts |
| :--- | ---: | ---: |
| plain payment | 1,024 | 4,669 |
| payment by allowance | 1,107 | 4,752 |
| mint from a deposit (4 signatures, 3,190 predicate steps) | 1,388 | — |
| vault payout (4 signatures, 1,016 predicate steps) | 3,835 | 5,013 |

These are what `verifyStep` does when it checks a witness: the tree before (1,100), the kernel (148) and the tree after (3,421) at 20,000 accounts. A replica's own fold does less: 1,780–3,574 SHA-256 compressions, mean about 2,490 (8 runs, *measured* by the `consensus` work). Either way the tree is 70–90 % of the hashing; the rules are about 150 compressions and about 5 ms of a 28–62 ms fold. The rest of a fold's time is QuickJS (54 %), numbers crossing QuickJS and the host as arrays (15 %) and the tree on the host (26 %).

Tree hashing per payment, 20,000 accounts (*computed* from the counts):

| Batch of | today's tree | sparse, by hash | numbered accounts, one update a batch |
| ---: | ---: | ---: | ---: |
| 1 | 8,341 | 128 | 62 |
| 256 | — | 65.2 | 25.4 |
| 1,024 | — | 49 | 17.8 |

With 1,000,000 accounts the numbered tree costs 82 / 48.4 / 40.4. Today's tree measured 2,681.5 a payment at batch 100 and 112.8 at batch 10,000.

## 2. Representation

* **Accounts are numbered.** An account is a 64-byte record: cold key digest (32), balance (16), asset (4), next key number (4), spare (8, for the signer's window of used numbers). Records sit in a numbered list: Chronolog's state-tree format (`docs/STATE_TREE.md` there), the list kind.
* **One hash for the tree:** BLAKE3 `keyed_hash` of one 64-byte block per node, the key naming the use. SHA-256 stays for everything outside the tree (content ids, Chronolog's facts). Both take 64 bytes a compression, but BLAKE3 is 2.1–2.5× faster to prove (*measured*, desktop: 162,183 against 78,092 compressions/s at 16,384, 6 threads; 55,867 against 22,301 on one thread).
* **The spike's hashes are that format byte for byte**: its test checks Chronolog's vectors (`spikes/proven/tests/format.rs`, copied `tree-v1.json`). The root a proof states is the list's root; the top block above it (kind, count) is one compression more per batch.
* **A batch is applied whole:** every payment in order, then one update of the tree. Nodes two touched accounts share are hashed once.

**Lists by number, maps by hash.** The spike places accounts by number, in a list; nothing in it is placed by hash, and no constraint assumes a depth for anything placed by hash. A fixed depth (30 or 32) is only for lists, where places are given out in order. Accounts filling 2^15 places of a depth-32 list cost almost nothing more (*measured*: 648 against 633 ms for 256 payments, 17 more tree rows): the 17 levels above them are one path that every batch shares, two compressions a level, once a batch.

Whatever asks "is it not there yet?" about a hash (a key when its account opens, a spent note, a used receipt id) is a map, placed by the full 256-bit hash, so its paths have any length up to 256. The circuit already takes paths as pooled rows: a tree node is a row of its own, sent up a bus to its parent, and a batch has as many such rows as its paths need, shared where they meet. A map's steps go on the same bus. The batch cutter counts rows, not operations: a batch with deep paths holds fewer operations, and any single path (256 rows at most) always fits, so no batch becomes unprovable.

What deep paths cost an attacker: with n entries an honest path is about log2 n + 2 levels. Each level beyond that doubles the work of finding a key that shares the prefix: e extra levels cost about 2^e hashes. Filling a batch of 256 operations with 40 extra levels each (about 10,000 extra rows, roughly a third of the rows of 256 signed payments) costs 256 × 2^40 ≈ 2^48 hashes, about a day on one card, to make one batch about a third larger. A fee per row, not per operation, makes that pay for itself.

**Numbers are used up, never again.** Opening an account costs a deposit, and a closed account keeps its number with an empty record; otherwise an old signature or proof could speak for the next holder of the number. When the list's depth is full, nobody new can open, but those who have accounts can still pay and leave: an exit takes no new number (Chronolog's `docs/STATE_TREE.md` §1).

**One key, two account numbers.** Nothing in the list stops one cold key from being in two accounts, and it does no harm to anyone else: a payment's id names its account number, so a signature for one account is no signature for the other. It harms only the key's holder, whose FORS key numbers are then used once per account (the forgery bound of section 3, with r counted over both accounts). Where one-to-one matters (looking an account up by its key), opening an account, a rare fact signed with ML-DSA, inserts the key into a map `accounts-by-key` and proves it was not there, with a path of any length.

## 3. Signatures for daily payments

**FORS at a numbered key, the key number being the account's counter.** A device holds a tree of 256–1,024 FORS keys under one root, which is in the account's cold digest. A payment names its key number; the rules ask that it be the account's next number, which is also the replay counter. Registration and rekeying stay ML-DSA-65 signed, and the registration's content carries the full ML-DSA key.

**Strength, plainly: daily payments are NIST category 1, authority is category 3.** Daily payments use FORS with 16-byte values, as SLH-DSA-128 does. Every value is hashed with its address, so many targets do not help a classical attacker. Everything that gives or takes a right (keys, allowances, roles, settlement) stays ML-DSA-65. A key names its parameter set, so a stronger one is another kind of key.

Why FORS and not a one-time signature: a signer may sign two payments with one number before either applies (two devices, a retry). With W-OTS that reveals enough to forge any payment from the account. With FORS a forger then needs every pick of a new message among the revealed values: (r/2^a)^k after r signatures at one number. W-OTS (87 compressions) was the first measurement only.

| FORS values of | trees k × height a | compressions to check | signature | forgery after 2 uses / 8 uses |
| :--- | :--- | ---: | ---: | :--- |
| 16 bytes | 15 × 12 | about 210 | 3.3 KB | 2^-165 / 2^-135 |
| 24 bytes (category 3) | 18 × 14 | about 288 | 6.5 KB | 2^-234 / 2^-198 |
| 32 bytes | 18–24 × 14 | about 290–383 | 8.6–11.5 KB | as above or better |

(*computed*; only the 16-byte row is built and measured.) ML-DSA-65 is category 3; 16-byte values are not. With 16-byte values a quantum search for a second preimage of one of many tree values costs about 2^64 per value hit, not 2^96. 24 bytes would be the stronger kind of key: about 37 % more hashing per signature and twice the bytes. The cost of a 32-byte value can be brought to that of 24 by moving the node's address into BLAKE3's counter field, so both children fill the block; not built.

**Who relies on a signed payment before it applied: nobody.** A signer can always sign another payment with the same number, so a signed, unapplied payment promises nothing; a payee waits for it to apply. The ledger records each applied payment's full 256-bit id in its history, so a signer who finds two payments with one 128-bit digest gains nothing they could not get by signing twice.

Key making is the price: about 184,000 compressions a key number, about 30 ms on one desktop core (*measured*: making 1,024 numbers and signing once with each took 62 s, and signing rebuilds the trees, so making is about half). So 256 numbers take about 8 s and 1,024 about 30 s; a phone would take several times that, once every few hundred payments. A device rekeys every 200–250 payments with an ML-DSA signature. Other options: leanSPHINCS (about 900 compressions, stateless, claimed), ML-DSA-65 inside the proof (about 3,500 compression equivalents, computed from its parts), Dovetail aggregation of ML-DSA (0.21 s for 256 signatures, 107 KB, claimed by its authors on an M5 Max, unaudited).

## 4. One Rust core

One source for rules, state tree, codecs, hashing, signature checks and the check of an answer. Built native (replicas, the prover), as WebAssembly (browsers, phones, `workerd`) and read as the reference for the circuit. No QuickJS and no JSON on a payment's path; the whole batch goes in one call; a program (predicates, CRL) is checked once when published and kept as bytes.

Crates (`rust/core`, a workspace in Chronolog): `tree` (Chronolog's, under way), `codec`, `sig` (ML-DSA-65 verify, FORS), `ledger` (rules: a batch in, root, outcomes and trace out), `answer` (checks an answer against a root), `crl`, `prover` (Flock), `bind` (JS and WASM bindings).

**The kernel alone, measured** (`spikes/proven/src/bin/kernel.rs`: bytes in, every rule and signature checked, the tree updated; 20,000 accounts; one desktop core at 4.3–4.6 GHz, load 7–10, 9 runs, median):

| Batch | native, a payment | WebAssembly (Node 24), a payment | of which the FORS check, native / WASM |
| ---: | ---: | ---: | ---: |
| 16 | 19.7 µs | 26.2 µs | 16.6 / 20.8 µs |
| 256 | 18.7 µs | 23.7 µs | 16.4 / 20.5 µs |
| 1,024 | 18.0 µs | 23.2 µs | 15.9 / 20.3 µs |

The WebAssembly module is 213 KB. Building the tree of 20,000 accounts from their records takes 4–7 ms.

Budget per plain payment, as aims (*computed* from the above):

| Part | native | WebAssembly | in a proof (desktop core) |
| :--- | ---: | ---: | ---: |
| signature (FORS, 211 compressions) | 16 µs | 20 µs | 2.0 ms |
| tree (about 25 compressions), rules, bytes | 2–3 µs | 3 µs | 0.4 ms |
| a payment | 18–20 µs | 23–26 µs | 2.4 ms on 6 cores, 7 ms on one |

The proof's split comes from two runs of 256 payments, with and without signatures, on different days (*computed*). Signatures are four fifths of the proof: a cheaper signature is the largest lever left.

**The limit of a faster kernel.** Folds are 48–49 % of a member's CPU with 4 members at 3 payments/s (61 % with one member at 5/s); the other half is Chronolog's own (signing 7–8 %, taking in closings 5–6 %, finality 5 %, own closings 4–5 %, GC 4–6 %, checking signatures 4 %). A kernel that costs nothing at most halves a 4-member replica's CPU at that rate. A batch proof does not touch that half for committee members: they must still run every batch before they sign the next header. It removes the fold for everyone else: followers, newcomers, other logs and phones check one proof instead.

**What Chronolog's present design forbids, and how it should change:**
1. *Reducers in QuickJS over JSON-like values.* A domain's reducer should be able to be a native or WASM module that takes a whole batch as bytes and returns a root, outcomes and a trace.
2. *Folding one fact at a time.* Batches are cut by time (at least 250 ms, at most 4,096 facts); the reducer gets the batch.
3. *A prolly tree rewritten per step, SHA-256 everywhere.* State is the numbered or keyed BLAKE3 tree of `docs/STATE_TREE.md`, updated once a batch.
4. *Signature checks inside the reducer at the host's pace.* Daily payments carry FORS; ML-DSA stays for authority facts.
5. *Proofs as a separate path.* A proof is evidence beside the headers, covering consecutive batches; its hash goes in no header.

Each is one step with no period in which both run: old state is made anew, nothing reads the old format.

## 5. The batch proof

**What is proven.** One Flock proof (Boolean R1CS over GF(2), Ligerito; no trusted setup, hash-based, so post-quantum) that a list of payments, applied in order, takes the state root *before* to the root *after*, with: the payer's balance covers the amount; sums do not overflow; amounts are not zero; payer and payee hold the same asset; the key number is not below the payer's next, and the next becomes that number plus one; the payment has not expired at the batch's `now`; the signature opens to the payer's key root under that number; every touched account's record and the nodes above it are hashed into both roots; the receipts root lists every payment's id. Public: ledger id, `now`, both roots, the receipts root.

How it is built: payments, touched accounts and tree nodes are rows of their own kinds. An account's state travels from its opening row through each payment that touches it, in order, to its closing row on a bus (a permutation argument); so do tree nodes from leaves to the root. Hashes are rows of Flock's BLAKE3 compression.

**Measured** (desktop, 20,000 accounts, FORS inside; 5 runs each, median; before each run the machine cooled below 78 °C and its clock was back above 2 GHz; load 3–7):

| Payments | one core: witness and proof | a payment | peak memory | 6 cores | check, one core / 6 | proof |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 209 ms | 13.1 ms | 1.4 GB | 73 ms | 38 / 14 ms | 391 KiB |
| 64 | 700 ms | 10.9 ms | 1.9 GB | — | 40 ms / — | 359 KiB |
| 256 | 1,874 ms | 7.3 ms | 2.9 GB | 621 ms | 43 / 19 ms | 523 KiB |
| 512 | 3,478 ms | 6.8 ms | 4.3 GB | 1,186 ms | 48 / 24 ms | 534 KiB |
| 1,024 | 7,094 ms | 6.9 ms | 7.4 GB | — | 54 ms / — | 555 KiB |
| 4,096 (*computed*) | about 28 s | about 7 ms | about 24 GB | about 10 s | — | — |

The same 256 payments with W-OTS (87 compressions, unsafe when a key number is used twice) took 322–330 ms on 6 cores (*measured* earlier, 3 runs). That is not the design; 621 ms is.

Memory grows about 5.5 MB a payment over a base of 1.3 GB, nearly in step with the circuit's size (2^27 bits at 16 payments, 2^32 at 1,024). So a 16 GB laptop proves about 2,000 payments at once, a phone with 3 GB to spare about 300, and 4,096 need a 32 GB machine or joined proofs (*computed*). Where it goes: below.

**The statement, word by word.** Each public value with its full width, what binds all of it, and the test that changes its top bit (the prover claims the changed statement with the batch's own witness; each is refused, *measured*):

| Public value | Width | Bound by | Test |
| :--- | :--- | :--- | :--- |
| ledger id | 2 × 128 bits | the key of every payment id's BLAKE3 hash, so all 256 bits reach the receipts root | ledger 0, ledger 1 |
| `now` | 128 on the wire | bits 64–127 checked zero in each payment row; bits 0–63 compared with each expiry | now; now + 2^64 |
| old root, new root | 2 × 128 each | the root row's tree tuple, whole words | four, one a word |
| receipts root | 2 × 128 | joined word by word to the root of the payments' ids | receipts 0, receipts 1 |
| counts | 6 numbers, sent beside the proof | the verifier checks them before building the circuit (`Counts::allowed`): depth = the ledger's, 1 ≤ payments < 2^24, touched ≤ 2 × payments, tree rows ≤ touched × depth | another depth |

The number of payments is bound only through the receipts root. With Chronolog's list format the root's top block holds the count, and the statement should name that top block, not the bare root.

**Tamper tests** (`spikes/proven/tests/refuses.rs`, 8 payments, FORS inside, *measured*). Honest batches prove: a plain one, a payment to oneself, an account that pays and is paid, a payee's sum at exactly the largest amount. Refused: each statement word above; a balance the tree does not hold; a payee credited twice; more than the balance; an amount of 0; a sum that overflows; a used key number; an expired payment; a payer or a payee holding another asset; payments applied in another order than the batch's; a ninth payment against a statement for eight; a forged signature; a key number past the key tree; an amount that was not signed. A statement is refused two ways: told to the verifier, and claimed by the prover. Every kind of row has exactly as many rows as the counts say, so there are no spare rows to fill; Flock's padding past a slot's count is kept out of the bus and the wiring by its live-row indicator (Flock's, read, not tested).

**Mutation tests.** Each group of constraints left out in turn (`mutate.sh`), then each single constraint (`mutate-one.sh`: 32 of them: checks in the rule rows, bus ports, joins): some test must then go wrong.

| Left out | then proves |
| :--- | :--- |
| balance covers amount / no overflow / amount not zero | more than the balance / a sum that overflows / an amount of 0 |
| payer's asset / payee's asset | a payer / a payee holding another asset |
| key number not below the next | a used key |
| not expired; `now` from the statement; `now` fits 64 bits | an expired payment, a time after expiry; the batch's time plus 2^64 |
| payer's state older than the payment | payments out of the batch's order |
| state bus / tree bus | a balance the tree does not hold / another old or new root |
| receipts root, word 0 / word 1 | other receipts, another ledger / other receipts' second half |
| signature opens to the account's key | a forged signature |
| any one bus port (9) | honest batches fail: the bus no longer balances |

Seven single constraints no test notices. Each is kept, and this is why no test can:
* *time is even* (pay#9): a row's time is joined to the last row's next time, whose low bit is 0 by construction, or is the constant 2.
* *time counter does not overflow* (pay#12) and *level does not overflow* (two node rows): they wrap only after 2^30 payments or 64 levels, and the verifier refuses such counts.
* *next key number does not overflow* (pay#6) and *key number fits the key tree* (a join): either alone keeps the counter from wrapping. A number of 1,024 or more enters every address of the key-tree walk, so only a tree built for that range opens it; numbers still only go up.
* *the payee's state is older than the payment* (pay#11): receipts commute (sums are checked for overflow), so taking one later changes no final balance and only makes a payer's check stricter; a cycle is impossible, since each payer row raises the key number and each receipt adds a positive amount.
* *a left child's number is even* (a node row): an odd one makes the row take one node twice, and the old root then needs a BLAKE3 collision, unless both siblings held the same record, when nothing changes.

**Packed words.** Every tuple on the bus, and every word that holds several values (*checked by reading the circuit*):

| Where | Layout | What bounds each part |
| :--- | :--- | :--- |
| account state tuple | kind 1 · account (32 bits) + time (32) at 32 · cold digest (2 words) · balance · meta | sent by payment rows (account sliced from the payment, time from the time chain, which checks overflow) and opening rows (account sliced, time 0) |
| tree tuple | kind 2 · node (32 bits) + level (6) at 32 · hashes before (2) · after (2) | sent by opening rows (level 0) and node rows (parent = node / 2, level + 1 with overflow checked); the root row takes the top with a constant |
| meta | asset (32) · next key number (32) at 32 · spare (64) at 64 | fixed slices of one full word; the spare is carried unchanged |
| payment words | payer · payee · key number · asset, 32 bits each; amount; memo; expiry (64) + nonce (64) | fixed slices; all of it goes into the payment's id |
| FORS addresses | pick (12 bits) · level at 24 · tree at 32 · key number (32) at 40 · use at 120 | built from slices; the key-tree walk needs key number < 1,024, which the last step's check (`key-fits-tree`) ensures |
| statement | ledger (2 words) · `now` · roots · receipts | `now` must fit 64 bits: checked in each payment row since 2026-12-23 (before that a proof at `now` held at now + 2^64 too) |

The kind used to be added into the top byte of a tuple's first word, with range checks keeping that byte free; no test noticed when they were left out. I tried to build the cheating witness: a tree row taking an account's state tuple as a child, and an account's closing row taking a tree tuple back. Each arrangement I found needs a BLAKE3 fixed point, because a closing row keeps its cold digest, so the tuple it takes must repeat two words it already holds where a tree tuple holds hashes of them. That is a reading, not a proof. So the kind is now a coordinate of its own: a constant with its own random weight, so tuples of two kinds differ in a coordinate whatever their words hold. It costs nothing measurable (621 against 633 ms at 256 payments). The range checks are then implied and were taken out: every sending row builds its first word from bounded slices, so a receiving row whose word has other bits set matches no tuple at all.

**A fixed verification key.** The verifier now rebuilds the circuit from the batch's counts: 5.8 s at 256 payments and 8.4 s at 1,024 on one desktop core, 4 s of it compiling the gate kinds. It takes the depth from the ledger's config and works out the layout itself; the sender has no say in either. The shape depends only on six counts (payments, touched accounts, tree rows of two kinds, depth, signed). It should be one fixed shape per size class: counts padded to the class's bounds with rows the circuit forces to be no-ops, the shape built once, hashed, and named by that hash in the domain's config. Not built.

**The verifier in WebAssembly** (*measured* on the desktop, one thread, 5 runs, median, cooled, load 3–7; two sessions; 256 payments, 527 KiB proof; `scripts/verify-bench.sh`):

| | check | circuit rebuilt |
| :--- | :--- | :--- |
| native | 40–42 ms | 5.8–6.7 s |
| Node 24, WebAssembly | 167–169 ms | 12.0–12.6 s |
| Chromium 158 headless, WebAssembly | 163–165 ms | 8.7–9.7 s |

It needs a small patch to our copy of Flock (`spikes/proven/patches/flock-wasm32.patch`, reasons inside, not sent upstream): two numbers packed into one `usize` with a 32-bit shift; a thread pool wasm32 cannot start; and the carry-less multiply. Without the instruction Flock multiplied field elements bit by bit, which made checking 1,170 ms in WebAssembly and 1,094 ms natively with the instruction switched off. The patch multiplies every fourth bit with ordinary 64-bit products (checked against the old loop on a million pairs): 7 times faster, 4 times native. Module 6.5 MB, 1.3 MB compressed; it still holds the prover's code.
What is still missing:
* *The rebuild.* 9–12 s of the time is rebuilding the circuit; a fixed verification key per size class removes it (above). Then a phone checks 256 payments in perhaps 0.3–0.5 s (*guess*: phones run WebAssembly 2–3 times slower than this desktop).
* *Larger proofs.* At 512 and 1,024 payments the WebAssembly verifier stops: Flock counts bit addresses in `usize`, and a proof of 2^31 bits or more needs an address space past 2^32 (`flock-core/src/schedule.rs:505` and about 50 more places). They must become `u64`: a mechanical change of perhaps two days, not done. Parts of 256 payments (section on memory) avoid it.

**One proof over several batches.** A proof covers headers a to b: the state before batch a to the state before batch b+1. Each batch adds its `now` and its entries root (about 2 compressions a payment and 10 a batch, *computed*). The tree is updated once for all, so tree work per payment falls (25.4 → 17.8 compressions from 256 to 1,024 payments); signatures and rules add up.

**Where the memory goes** (256 payments, from the circuit's own table sizes): 59,710 BLAKE3 rows of 16,384 committed bits (2 KiB) each, 117 MiB, are nine tenths of the 130 MiB witness; all other rows together are 13 MiB. A payment is 233 compressions, 210 of them its signature: 0.5 MB of witness. The prover's peak grows 5.5 MB a payment, about 11 times its witness; Ligerito's code at rate 1/2 explains 2 of those 11, the rest (the prover's tables for the sum-checks, the Merkle tree, the rows kept as words) is not traced yet. Two ways out:
* *Fewer bytes a payment.* The compression's width is BLAKE3's (every 32-bit addition commits its carries), so only fewer compressions help: FORS with 9 trees of height 16 checks in about 166 instead of 210 (−20 %, but keys about 10 times slower to make). A prover that keeps about 4 times its witness, not 11 (encoding in pieces, rows dropped once packed), would bring 4,096 payments to about 9 GB (*computed*). This is the larger gain and needs no new cryptography.
* *Parts, then joined.* Prove 256 payments at a time, each part from the root the last one ended at. Chaining alone needs nothing new: 4,096 payments are 16 proofs, 8.5 MB, checked in 16 × 19 ms. Recursion (a proof that checks the 16) shrinks that to one proof, but checking a Flock proof inside Flock means GF(2^128) arithmetic as Boolean constraints; its cost is unknown here.
Recommendation: first a leaner prover, then chained parts; recursion only if a phone must check long stretches.

**A soundness question in Flock, answered from the verifier's side.** Flock `d5050a6`'s generic packer may leave padding rows of a slot unwritten when the prover reuses buffers, and the honest prover then fails (the spike works round it in `pack()`). Could a dishonest prover use stale padding rows instead? From reading `flock-core/src/circuit/bus.rs`: bus contributions are weighted by a live-row indicator, and wiring reads only live cells, so rows past a slot's count enter neither the bus nor the public statement. It looks like a completeness bug only. That is a reading, not a proof; the bus itself is marked in Flock's own documents as needing a soundness review, and Flock has an open soundness issue (#75). Not reported upstream: that is the owner's choice.

## 6. GPU

Flock's CUDA prover (*measured* on the card, one run each): 256 BLAKE3 compressions proven in 29 ms, checked in 16 ms; 262,144 in 0.382 s (about 686,000 compressions/s; 7.8 GB, the largest that fits), first run 0.60 s. The desktop's CPU does 162,000/s with 6 threads. So a card proves about 4× faster than that CPU.

It only proves the BLAKE3 table today. Generic in the CUDA code: the field, NTT, Merkle commitment, zerocheck rounds, lincheck over sparse matrices, Ligerito, challenger and proof of work. BLAKE3-only: witness generation and the `prove_ffi` entry (one table, no wiring, no bus, no union of gate kinds). To run the spike's circuit on the card it needs: a union of several gate kinds, the wiring product, the tuple bus, and uploading a witness the CPU made. That is the circuit layer's work, perhaps 3–6 weeks (*guess*), not new cryptography. With it, a batch of 1,024 payments (2^32 bits, about what the 8 GB card holds) would take about 0.4 s on that card (*computed* from 686,000 compressions/s), against 7 s on one desktop core and 2.4 s on six.

## 7. Checkable, not private; what hiding would take

A batch proof shows the rules were kept. It hides nothing: Flock is not zero-knowledge. Whoever gets a proof of a private L2 learns both roots, `now`, the receipts root, the counts, and whatever the openings reveal: Ligerito opens about 220 columns of the encoded witness, and each holds bits of records, amounts and key numbers. So today a proof of a private L2 goes only to those already allowed to see its state, and the prover is a member's own device, never a stranger's server in the clear. That is enough for members, followers and newcomers of the L2; it is not enough to show an outsider (another log importing from it, an auditor) that the L2 kept its rules.

What hiding takes in this proof system (none of it built or measured here):
* *The commitment:* Ligero-style codes hide when each encoded row carries as many random symbols as columns are opened, so the opened columns are uniformly random (Ames, Hazay, Ishai, Venkitasubramaniam, CCS 2017). About 220 more symbols a row: a few percent at Ligerito's row lengths (*computed*, not checked in its code).
* *The sum-checks* (zerocheck, lincheck, the bus's grand product): each needs a masking polynomial, committed and opened once (Chiesa, Forbes, Spooner 2017; Libra, Xie et al., CRYPTO 2019). Small next to the witness.
* *Evaluations sent in the clear* at the end of each sum-check must be masked too; this is where binary-field systems have had trouble: Binius64's hiding was being reworked when last looked at (claimed by its authors). Whether Flock's packing of GF(2) bits into GF(2^128) words lets masks stay cheap is **unknown**.
* *Cost:* published hiding versions of hash-based systems pay little in size; in a FRI system measured here (Plonky3, small proof) hiding cost 2.3× the time and 15 % in size. For Flock nobody has a figure.
* *Review:* a hiding argument is a proof of its own; nothing may rely on it before outside review.

The other way: prove the batch with a system that hides already (Plonky3's hiding FRI) at roughly 40–70× Flock's time (*computed* on one desktop core: 1.24 ms a compression in the hidden membership run of 256 compressions, against 0.018 ms in Flock's BLAKE3 table and 0.03 ms in the whole batch circuit), or check a Flock proof inside it (about 95 s and 12 GB in WASM, *computed*). Neither is good. Recommendation: add hiding to Flock's commitment and sum-checks as one reviewed change, after the batch proof itself is reviewed.

**Hidden roles: a separate small proof.** To show "I hold a role in this log" without saying which member: secret → commitment → item of the `unnamed/<role>` list → path to the root → a tag for this use. Plonky3 with hiding FRI, measured on the desktop, one thread: depth 32, 78 ms native, 347 ms in WASM, 426 KB, 51 MB, checked in 4–5 ms; depth 20, 32 / 181 ms. 100 bits proven, 109 conjectured.
* 426 KB once is fine, too much a request. A session follows: the proof is bound to a short-lived pass (a key the prover chose, named in the proof's tag input); requests then carry the pass's signature. The pass links a session's requests to one another, not to a member.
* Depth is a choice: 29 or 30 levels (half a billion members) take about half the time of 32. The list is numbered, so members never collide; a tree placed by a shortened hash of the commitment would collide after about 2^(depth/2) members and must not be used.
* Hidden: which member. Still visible: the group's size, the time, the network address, and which root was used (a root a minority saw narrows the set). Use a recent, widely seen root.
* Needs outside review before any product relies on it: the AIR (constraints) and the hiding argument. Mutation tests as in section 5 for this AIR too. Real browsers and phones: later.

## 8. Order of work

1. **The Rust core without proofs.** `tree` (Chronolog's), `codec`, `sig` (ML-DSA-65 verify, FORS), `ledger` (plain payments, allowances, then escrow with predicates kept as bytes), `answer`; native and WASM; Chronolog's reducer takes a batch through it. Rule changes come with mutation tests and Lean proofs from the start. `bv_decide` is for the circuit only: in Lean 4.36 it rests on an axiom of its own for each use (*checked*), and the ledger's library allows only Lean's usual three. Replaces the QuickJS kernel in one step.
2. **Accounts and keys.** Numbered accounts, a signer record per device and allowance, FORS keys with ML-DSA registration and rekeying.
3. **The prover** behind the same `ledger` crate: payments, allowances, then escrow. Fixed verification keys per size class; `u64` bit addresses in Flock, so that WebAssembly checks proofs past 256 payments. Proofs as evidence beside headers.
4. **Joining proofs** for batches past one machine's memory; the circuit layer on the GPU.
5. **Hiding**, after review.

## 9. Biggest risk, and what I would not do

**Risk:** soundness of young provers. Flock's bus needs review, and an open issue concerns its soundness; the spike's own circuit has had only mutation tests. A missing constraint makes a proof faster and still verify. Until reviewed, a proof is a second opinion beside the committee, not a replacement for it.

**I would not:** use W-OTS for payments; prove ML-DSA inside batch proofs; verify Flock proofs inside a hiding system; use a zkVM for the kernel (RISC Zero 18.6 s and Miden 18.2 s for one small statement, claimed); keep SHA-256 in the tree; run old and new kernels side by side.
