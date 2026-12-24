# 02 — Temporal Semantics

**Status:** Active foundational specification (Pass 4, 2026-12-14).
**Upstream baseline:** [00 — Chronolog Integration](00-CHRONOLOG-REFACTORS.md): sovereign domains on Chronolog 0.3.3.
**Companion specifications:** [01 — Computation and Evidence](01-COMPUTATION-AND-EVIDENCE.md) · [03 — Resources and Authority](03-RESOURCES-AND-AUTHORITY.md) · [05 — Authenticated State and Witnesses](05-AUTHENTICATED-STATE-AND-WITNESSES.md) · [06 — Composition and Minimal Core](06-COMPOSITION-AND-MINIMAL-CORE.md)
**Upstream references:** `peer-session/src/log-anchors.ts` (`AnchorStatement`, `AnchorBook`, `decideDomain`) · `peer-session/src/log-entries.ts` (`compareAuthored`) · `peer-session/src/log-session.ts` (`queryFinal`, `factStatus`, `refusalOf`, `interruptedFolds`) · `peer-session/src/log-session-checkpoint-format.ts` (`chronolog-checkpoint/v4`) · `kernel/src/domain-fold.ts` (`FoldInterruptedError`, `ProgramRejectedError`)

> **Ownership ([Spec 00 §2.1](00-CHRONOLOG-REFACTORS.md)):** this document owns the shared types of §2, says what the ledger's rules are told for each fact, and how the ledger uses the ordering lanes of a domain. Specs 01, 03, 05 and 06 import that.

---

## 0. Scope

Distributed applications go wrong when they conflate different notions of time:

1. **Receipt time used as order.** Two replicas that received facts in different orders disagree on the result.
2. **An unbounded client clock drives deadlines.** An author backdates a release past an escrow expiry.
3. **Order taken for result.** That a prefix is final says which entries count, and not what they add up to.
4. **What a device did outside decides validity.** Two replicas with the same facts that called different webhooks disagree on what is final.

A domain folds in one of two orders ([§3](#3-ordering-lanes)): by its facts' own times `(authorTime, factId)`, final by Chronolog's anchors (`decideDomain`, [Spec 00 §3.3](00-CHRONOLOG-REFACTORS.md)), or as its members agreed, final by their batch certificates ([Spec 00 §3.4](00-CHRONOLOG-REFACTORS.md)). There is no receipt-time order. The ledger has no fold engine of its own: Chronolog's fold runs each domain's pinned reducer, and results are authoritative through `queryFinal` and `factStatus` ([Spec 00 §3.2](00-CHRONOLOG-REFACTORS.md)).

This specification defines six temporal facts, what the ledger's rules are told for each fact, the ordering lanes as the ledger uses them, domain isolation, and the checkpoint and device-fault rules.

---

## 1. Six Distinct Temporal Facts

| # | Temporal fact | Canonical field(s) | Producer | Trust and meaning |
|---|---|---|---|---|
| **1** | **Authored time** | `authorTime` (`U64`); the reducer sees it as `tx.authorTimestampMs` | Fact author | Signed wall-clock time. Untrusted on its own. Once the fact is final, it is no earlier than the last closing before the signers listed it. With `DomainPrivacy.authorTime = 'sealed'` it travels inside the envelope: blind signers list the envelope with no time, and readers decide with the real time. |
| **2** | **Receipt time** | `receivedAtMs` (`U64`) | Receiving replica or relay | Observation time at one host. Not canonical across peers, never part of order or finality, never turned into a final cut. |
| **3** | **Final position** | Position in authored order `(authorTime, factId)` at or below the domain's final cut `finalThroughMs` (`LogSession.finality(domain)`, the cut of a `queryFinal` result); on the `settled-sequence` lane, batch height and place in the batch | The domain's finality verifier: `anchor-quorum` through `decideDomain`, or a chain of batch certificates | Fixes which inputs are final and their order. Says nothing about execution or validity. |
| **4** | **Execution position** | Index of the fact in the domain's fold | Chronolog's fold | Equals the final position for final facts. Above the cut it can shift when a fact with an earlier `authorTime` arrives or, on the `settled-sequence` lane, when a batch settles others first. |
| **5** | **Effective application time** | `effectiveTimeMs` (`BatchContext.effectiveTimeMs`) / SQL `op_time()` (`U64`) | The fold | `effectiveTimeMs = authorTime`. The only clock reducers, contracts and SQL (`datetime('now')`, `op_time()`) see, so all replicas compute the same deadlines, expiries and timelocks. |
| **6** | **Stability** | `factStatus`: `provisional`, `final` or refused | The domain's finality verifier, as this replica sees it | Not a timestamp. Says whether a fact's place, and so its outcome, can still change. |

### 1.1 Separation rules

1. **Receipt time is never order or finality.** A receipt timestamp or arrival cursor is never made into a final cut.
2. **Only the finality verifier refuses a late fact.** A fact leaves the final prefix only when the verifier refuses it. That is `late`: enough signers had closed its date before they listed it. Its author's device then writes it again under a new date. Or, on the `settled-sequence` lane, more than the window before a batch that left it out. The fold never drops a final fact because of its `authorTime`, and a refusal never changes once decided.
3. **One time decides what has begun or run out, and it never goes back.** `effectiveTimeMs` is given to the rules by whoever runs them, and is never a field of a transaction. On the `settled-sequence` lane it is the one `now` of the batch, so an old date brings nothing back that has run out. In timestamp order it is the fact's own signed time. A fact dated in a time that the signers have closed is refused as `late` there, and one dated more than `maxFutureSkewMs` ahead is held. Signers close no windows by the clock: they close through the latest date they know, `quietMs` after the last entry they heard of. So its author can date it back to the last closing, and on a quiet log that may be long ago. An escrow's expiry, an auction's end or a hash lock is therefore only safe in an ordered domain, or where whoever gains by the end enters something once it has come, so that a closing passes it. That a payment ran out is certain once a closing at or after its `validUntil` is final and the payment is not before it.
4. **Only the final cut closes authored time.** Seeing or receiving facts closes nothing. Authored time is closed through `finalThroughMs` once the verifier decides every fact up to it (§3.1). With finality `none` nothing is ever closed.
5. **Input finality never implies execution validity.** A final fact may fold to a deterministic rejection or fuel exhaustion without changing its final position.
6. **What a device does outside never decides what counts.** What is to happen in the world stands in a thing's state (Spec 00 §3.2), and whoever acts on it reads the final state. Whether a device has done so is its own affair, and never affects a decision of a verifier or a fold.
7. **Stability is never inferred from elapsed time.** Time passing makes nothing final without signatures that say so.

---

## 2. What the Reducer Receives

### 2.0 Shared types and what the reducer receives per fact

```ts
/** 32-byte digest, CBOR bstr(32). */
export type Digest32 = Uint8Array

/** SHA-256("chronolog/principal/v2" || CBOR(["ml-dsa-65", mldsa65PubKey[1952]])). */
export type PrincipalId = Digest32

/** Unsigned 64-bit integer (0n .. 2n**64n - 1n); never coerced to a JS number by decoders. */
export type U64 = bigint
```

The ledger's rules are one WebAssembly module ([Spec 11](11-BATCH-PROGRAMS.md)). Chronolog orders the domain's facts and gives them to it, one after another or many at once, and how they are cut makes no difference. For each it is told:

* **`atMs`, the time that counts** (§1.1 rule 3), and never another. A contract is told the same one, as `atMs` in its question ([Spec 04 §3](04-PROGRAMS.md)).
* the fact's id, who signed it, and its payload: the transaction with all statements and imports, and the evidence for its findings.
* the binding's config ([Spec 05 §5](05-AUTHENTICATED-STATE-AND-WITNESSES.md)) and the topics it can touch, by their roots.

It isn't told a height, a place in a batch, a final cut, or anything of the log's authority. It runs the same way for provisional and for final facts, and whether something is final is read outside it (`factStatus`, `queryFinal`). A refusal changes no state, and Chronolog records it.

**One transaction is one fact**, so all of it happens or nothing. A batch is an order and no transaction.

*§2.1 to §2.5 described `InputFrontier`, `ExecutionFrontier` and `CertifiedFrontier`. They are gone with the system they served; [Spec 01 §4](01-COMPUTATION-AND-EVIDENCE.md) says what does their work.* A committee signs an `Attestation` ([Spec 06 §2](06-COMPOSITION-AND-MINIMAL-CORE.md)), which names the final cut and the state it gives.

---

## 3. Ordering Lanes

A domain's lane comes from its declaration ([Spec 00 §3.1](00-CHRONOLOG-REFACTORS.md)): `'authored-order'` or `'settled-sequence'`. A ledger can be on either; the presets that choose, and what each guarantees, are in [Spec 00 §3.4](00-CHRONOLOG-REFACTORS.md).

### 3.1 `'authored-order'`

Collaborative documents, notes and chat use this lane, the authority domain always does, and a ledger may.

* **Sort key** (Chronolog's `compareAuthored`): `orderKey(fact) = (fact.authorTime, factId)`, where `factId = SHA-256(payload ‖ signature)`. The author plays no part.
* **Late-arriving facts.** When a fact arrives that sorts before already-folded facts above the final cut, the fold re-runs only the provisional suffix after it. The final prefix is never re-run. A fact authored at or before the cut that the signers did not list in time is refused with code `late` (`refusalOf(factId)`).
* **Closure.** Seeing or receiving facts closes nothing, because an offline device can still submit a valid fact with an earlier `authorTime`. Receipt alone never gives `'prefix'` stability. Under anchor finality a signer accepts a fact if it listed it no later than the first vote with which it closed the fact's date, and vetoes it if it closed that date without listing it. On main a fact is accepted once `q` signers accept and refused (`late`) once `n − q + 1` veto, and decisions never change. The final cut `finalThroughMs` stops before the first undecided fact. On main it can move back: a listing of a fact the replica does not hold blocks the cut until the fact is fetched, even when the fact is already refused (§6.2). The ledger does not ratchet the cut itself; `readFinal` returns whatever `queryFinal` reports. With finality `none` nothing closes and the domain stays provisional.
* **Stability ceiling:**
  * `'provisional'` if the fact is not final, the finality is `none`, or `authorTime > finalThroughMs`;
  * `'membership'` if it is accepted at or below `finalThroughMs` while execution is unverified or `closedEnvironment` dependencies are not final;
  * `'prefix'` only once it is accepted at or below `finalThroughMs`, its computation is verified, and every required `closedEnvironment` dependency is final and verified.
* **Economic domains.** A ledger result counts once it is final: `queryFinal` returns `{kind: 'final', ...}` or `factStatus` reports the fact final. A replica runs the same facts provisionally, so a user sees a transfer or escrow step at once; finality confirms or refuses it later, and nothing in a normal path waits. With finality `none` no settlement is possible, and no other ledger can import from the domain. Chronolog's authority domain decides who may bind its program and config (§4.2).

### 3.2 `'settled-sequence'`

Here the order comes from evidence: batches of fact ids, one a height, each naming the one before it by digest and certified by the domain's orderer or committee. The settled prefix is batches `1..H` one after another. Nothing in it is reordered or dropped.

* **Above it**, local and received writes apply at once as a provisional tail in authored order. A batch that settles others first can change what they come to, as with two spends of one balance: every replica then has the same one accepted and the other refused, whichever it had shown.
* **Late facts.** A fact dated more than `windowMs` before a batch that left it out is refused (`late`). One dated later than that is simply settled by the next batch, after what is already there.
* **Under the authority of its time.** A batch names the authority domain's final cut it was made under, and holds only facts dated at or before it.
* **Stability** is as in §3.1, with "in a settled batch" for "at or below `finalThroughMs`".
* **Two histories** can only come from a third or more of the committee's weight lying. A replica that sees both stops settling and says so (`waiting: {kind: 'conflict'}`, `LedgerSession.dispute`, [Spec 00 §3.4](00-CHRONOLOG-REFACTORS.md)).

### 3.3 Lane comparison

| Property | `'authored-order'` | `'settled-sequence'` |
|---|---|---|
| **Order** | `(authorTime, factId)` | batch order through height `H`, then the authored-order tail |
| **Finality** | final cut `finalThroughMs` from `decideDomain` | settled height `H` from the bound verifier |
| **Late-authored offline fact** | shown at once; refused (`late`) if the signers closed its date before they listed it, otherwise folded at its authored position | refused (`late`) outside the batch-time window |
| **`effectiveTimeMs`** | `authorTime`, no earlier than the last closing | `authorTime`, bounded by the window |
| **Re-runs final facts?** | never; provisional suffix only | never; provisional tail only |
| **A payment is final** | about `quietMs` after it, once every fact before it is decided | with the batch it is in: a batch takes only facts dated up to the authority's final cut |
| **Workloads** | collaboration, authority, ledgers of people who know each other | ledgers where many pay at once, and L2s |

---

## 4. Domain Isolation and Authority

### 4.1 Domain as the execution and commitment boundary

1. **Disjoint folds.** Every domain of a page log (the authority domain, a document domain such as `collab`, the ledger domain, or an encrypted key-group domain) has its own fold and its own final cut.
2. **Single-domain writes.** A fact writes topics of one domain; Chronolog refuses one whose parts touch topics of more than one domain (`CROSS_DOMAIN_WRITE`).
3. **Read isolation.** A non-default domain reads only its own topics; an ambient read of another domain raises Chronolog's `FlowRuleViolationError`. Cross-domain reliance is explicit and pinned by digest inside the fact payload (for example a document's digest, §4.3).

### 4.2 Authority

The log's authority decides who may write into the ledger's domain and which program and config it has. *It decides nothing inside the ledger*, and the program is told nothing of it, neither roles nor members:

1. **Keys prove themselves.** A signer's principal id is the hash of the ML-DSA-65 key that comes with the transaction, so no key directory is read.
2. **Who may do what stands in the ledger's state:** the rules of an `account`, the rights it gave, whoever has the unit of a key ([Spec 04 §7](04-PROGRAMS.md)). It changes by transactions, and so in the same order as everything it governs.
3. **No retroactive change.** A rebind is a later fact. Chronolog never re-runs the final prefix, so a final fact keeps the outcome it had under the config it was folded with. How rules change is [Spec 12](12-CHANGING-THE-PROGRAM.md).

### 4.3 Collaborative and economic domains together (document-digest invariance)

In `examples/escrow-demo` Alice and Bob draft a purchase agreement, pay into an escrow for just that wording, and keep editing the draft.

```text
Page log L
 ├── domain "authority"  (Chronolog's: roles, binds, seals)
 ├── domain "collab"     (edits shown at once)
 │     └── doc_v1 (digest D1) ──[later edit]──► doc_v2 (D2)
 └── domain "escrow"     (the ledger)
       └── an account of the two, with rights to pay out or back, and the note document = D1
```

1. A transaction never reads a topic of `collab`.
2. To tie money to a document that goes on changing, a transaction names the digest of the version that was meant: in a note of the account that is the escrow (`escrow` in `packages/kit/src/account.ts`), or in a statement both sign (Spec 03 §2.1).
3. A later edit in `collab`, or one that arrives late, changes only `collab`. The ledger's state stays the same byte for byte (`TS-05`).

---

## 5. Checkpoints and Device Faults

### 5.1 Checkpoints

**Format.** The ledger has no checkpoint format of its own. It uses Chronolog's `chronolog-checkpoint/v4` (a final fold through `throughMs`).

**One commitment chain.** A checkpoint's `stateRoot` commits the ledger topic's JSON (through its header), the JSON names the tables root, and the tables root commits every entry: checkpoint `stateRoot` → topic state → tables root → entry. So whoever holds the checkpoint's root can check a single row (`examples/committee-demo`).

**Flow** (`packages/runtime/src/{ledger-session,replica}.ts`). `LedgerSession.exportCheckpoint()` returns Chronolog's checkpoint bundle of the ledger domain's final fold. `installLedgerCheckpoint(source, target, signer)` has an owner or admin sign the claim over its root (`signCheckpointClaim`: `logId`, `domain`, `throughMs`, `stateRoot`), hands the target the authority domain's facts and anchors, and calls `installCheckpoints`, which verifies the claim and the signer's role at the cut. A claim signed by a writer is refused (`CHECKPOINT_CLAIMER_UNTRUSTED`). Later facts reach the new replica by `reconcilePeerSessions`; it folds only the tail. The replica needs no host. The bundle names the content its state references by root, and `installLedgerCheckpoint` copies that content once the claim is accepted, each node checked against its hash ([Spec 00 §3.2](00-CHRONOLOG-REFACTORS.md)).

**Rules the ledger relies on:**

1. **A checkpoint is somebody's word.** Whoever starts from it believes the owner or admin who signed it, for everything before it, and an app says so. Whoever wants more runs the ledger's record ([Spec 01 §2](01-COMPUTATION-AND-EVIDENCE.md)). `LedgerSession` itself reports no such class; evidence per domain is Chronolog's `evidenceForDomain`, on application sessions.
2. **Clean tail.** Every tail fact after a checkpoint at final cut `T` has `authorTime > T`: a fact authored at or before `T` is either in the checkpointed prefix or refused (`late`).
3. **Full replay is opt-in.** Chronolog's application sessions start from an owner- or admin-claimed checkpoint by default and replay from genesis only with `checkpoints.trust = 'none'`. `LedgerSession` installs checkpoints only through `installLedgerCheckpoint`.

### 5.2 Device fault isolation

A device fault never becomes a committed rejection; otherwise replicas with different caches or networks would disagree on the ledger state. Chronolog's fold makes the split (`kernel/src/domain-fold.ts`):

* **Outcomes, the same on every device.** The rules refuse with a code: those of the kernel ([Spec 03 §2.2](03-RESOURCES-AND-AUTHORITY.md)), `codec:invalid_cbor` for what isn't a transaction, and those of contracts (`ask:no(<number>)`, `ask:no_answer` when a contract trapped or ran out of work or memory). `ledger:unknown_command` is one too. Chronolog adds its own, such as `CROSS_DOMAIN_WRITE`, `program:work_limit` ([Spec 11 §5](11-BATCH-PROGRAMS.md)) and `late`, which finality decides before the fold.
* **Faults of a device: the fold stops and nothing is recorded.** Chronolog raises `FoldInterruptedError` with `reason: 'missing-content'` (a node or a program that this replica doesn't have; `missing` names it) or `reason: 'host-fault'` (any other error, and every `fault` of the ledger's module).
* **Resumption.** The interrupted fact has no outcome and changes no state, and nothing after it is folded; `LogSession.interruptedFolds` reports the domain. Every sync and the next open retry, and a replica that gets past the fault decides the fact as every other replica does.

---

## 6. Formal Properties and Acceptance Tests

### 6.1 What is proved

About the ledger's rules in Lean ([Spec 03 §6](03-RESOURCES-AND-AUTHORITY.md)): an accepted transition names the ledger it is applied to (`transition_stays_home`), and nothing counts whose time is over (`once_until`). That the fold keeps the final prefix, keeps domains apart and goes on from a checkpoint as if from the genesis is Chronolog's part, and is tested there.

### 6.2 TLA+ models

Anchor finality itself is model-checked upstream in Chronolog's `specs/tla/AnchorFinality.tla` (unweighted signers): decisions agree across replicas and are stable at or below the cut, and accepted facts at or below the cut are held. It does not check that the cut never moves back. The ledger's model of it (`formal/tla`) is this one. `MixedDomainIsolation.tla` is gone: each of its actions said itself which variables stay as they are, so what it checked couldn't fail, and it was about an authority cut that transactions no longer name.

* **`AnchorConsumption.tla`.** A bounded model of ledger replicas consuming anchor finality with a weighted committee (`[4,1,1,1]`, `W = 7`, `q = 5`), equivocating signers of total weight at most `f`, and each replica folding the final prefix. It shows that the refusal rule must be "refuse once vetoing weight exceeds `W − q + f`" (the `CR-7` rule `W − q` fails under one equivocating signer, `AnchorConsumption-mutant.cfg`), and that Chronolog's `decideDomain` cut is not monotone, so a consumer must ratchet it to `max(last cut, FT)` (`AnchorConsumption-rawcut.cfg` fails `CutMonotone`). Both findings went to Chronolog main for batch5.

### 6.3 Acceptance tests

Acceptance targets. The last column names the test that covers each today; a target with "none" has no test. IDs TS-06, TS-08 and TS-09 are not used.

| ID | Scenario | Required assertion | Test |
|---|---|---|---|
| **TS-01** | **Late-authored fact in an economic domain** | Anchor policy; fact `F` with `authorTime = 100`. (a) Signers list `F` before or in the vote with which they close 100: `F` is shown provisionally before the cut reaches it, is accepted, folds at its authored position and sees 100 as its time. (b) `n − q + 1` signers close 100 without it, and hear of it only then: `F` is refused with code `late`, never enters the final prefix, and its provisional effect is withdrawn as an ordinary rejection. | none |
| **TS-02** | **Authored order** | Two transitions on one escrow, `F_later` (`authorTime = 500`) and `F_earlier` (`authorTime = 100`), received in either order: `F_earlier` folds first on every replica; equal times tie-break by `factId`. | partial: `examples/escrow-demo/escrow-demo.test.ts` (concurrent double spend converges on the earlier spend) |
| **TS-03** | **Client clock manipulation bounded on economic expiry** | Escrow deadline `t = 1000`. The signers have closed 1000. A release signed at real time `1100` but backdated to `authorTime = 900` is refused with code `late` and the escrow is not released. On a log where nothing was closed since 900 it would count: whoever gets the money back at the end enters something then, or the domain is an ordered one. A release with honest `authorTime = 1050` folds and is refused, since the right to it has ended. | partial: `examples/escrow-demo/escrow-demo.test.ts` (a release at the deadline is refused); the `late` half has none |
| **TS-05** | **Mixed-domain document-digest invariance** | In one page log (`collab`, `ledger`), pay into an escrow whose note names `doc_v1`. Inject a backdated offline edit into `collab` above its final cut. `collab`'s document changes; the ledger's state is the same byte for byte. | partial: `examples/escrow-demo/escrow-demo.test.ts` via `runEscrowDemo` (a later, not backdated, edit leaves the ledger state unchanged) |
| **TS-07** | **Checkpoint cold boot** | Install a Chronolog checkpoint of the ledger domain at final cut `T`, then fold tail facts. (a) The new replica's final state equals the source's and full replay's. (b) A claim signed by a writer is refused (`CHECKPOINT_CLAIMER_UNTRUSTED`). (c) The new replica holds no history before `T`. | partial: `examples/escrow-demo/escrow-demo.test.ts` (`checkpoints`: (a) against the source, (b), (c)); comparison with full replay has none |
| **TS-10** | **Receipt vs. anchor closure** | Every peer receives the facts while the signers publish nothing: stability stays `'provisional'` and writes still show at once. Let the signers move the cut to `finalThroughMs`, then inject a backdated edit `<= finalThroughMs`: it is refused with code `late` (`refusalOf`), and facts below the cut turn final. With finality `none`, nothing ever becomes final. | partial: `examples/escrow-demo/escrow-demo.test.ts` and `examples/committee-demo/committee-demo.test.ts` (provisional until enough signers anchor, then final); the `late` and `none` halves have none |
