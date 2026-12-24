# 06 — Between Ledgers

**Central question:** *How does one ledger act on what stands in another, and what has it to believe for that?*  
**Owns:** `LedgerImport` and `importId` (§1), what a committee signs and how it is checked (`Attestation`, `Certificate`, `Certified`, the committee's hash; §2), and the bridge (§3). Code: `crates/ledger/src/{imports,quorum}.rs`; `crates/contracts/{bridge,vault,claims,passage}`; `packages/kit/src/bridge.ts`. In Lean: `Imports.lean`, `SettlementQc.lean`.

> **What replaces the certificate.** With Chronolog 0.4.0 there is one way between logs, for the ledger and everything else: an entry shows rows under a root of another log, and Chronolog checks it by that log's own signers and their steps. Then §2 goes, and §1 keeps the row, its name and the mark. The bridge keeps its rules and loses whom it believes, which becomes a record of Chronolog's in the reader's own state.

## 1. Imports

An entry can bring something of another ledger: a row, and what convinces this one of it.

```ts
interface LedgerImport {
  certified: Certified     // a state its committee signed (§2)
  row:
    | { kind: 'state'; thing: Bytes32; rowKey: Uint8Array; value: Uint8Array }     // a row of a thing's state; under no key, which program it has
    | { kind: 'account'; principalId: Bytes32; resourceId: Bytes32; balance: U256 }
    | { kind: 'unused'; actor: Bytes32; importId: Bytes32 }                        // that thing never used that import
  proof: Uint8Array        // the way from the state's root to the row, or to where it would be
}
importId = SHA-256("chronolog-ledger/import/v3" || CBOR({ row's name, logId, domainId }))
```

* **It is for one ask of the entry** (`{ id, ask }`), and that thing's program is told of it: the row, the ledger, the committee, the root and its time. The kernel checks that the committee it is shown did sign, and that the row is in that state (`qc:*`, `import:not_in_state`).
* **Whom to believe is up to the thing.** Anybody can form a committee and sign with it. So a program compares the committee with the one in its own state, and one that doesn't compare believes anybody. The ledger's config has no list of ledgers to trust.
* **Once for each thing.** A mark in the thing's account says it was used, and it is set only if the thing said yes. So nobody can spoil what is meant for somebody else, and two things can go by one row independently. A program must refuse an import that it does nothing with.
* **The name says what, not who proved it.** Another committee, another state or another way there gives the same `importId`. A row of a thing's state is named by thing, key and value, so it counts once, whenever it is shown. A balance and an absence change, so they are named with the time of the state.
* **Anybody may carry it.** It needs no trust in whoever does.
* **A laid row** can't be shown yet. That comes with 0.4.0, where any row can.

**Trust.** A thing that believes a committee believes that more than two thirds of its weight sign only what they worked out themselves. If they sign a false state, the thing acts on it, and the damage ends with the things that name that committee. Who must not rely on that has the steps checked ([Spec 07](07-DISPUTES.md)).

**What a committee signs of its own ledger's genesis and rules** it takes from its log. Whoever deposits on another ledger's word looks at both first.

## 2. What a committee signs

```ts
interface Attestation { logId: Bytes32; domainId: string; contractHash: Bytes32; domainStateRoot: Bytes32; executedThroughMs: U64; committeeConfigHash: Bytes32 }
interface Certified   { committee: { principalId: Bytes32; weight: U64 }[]; attestation: Attestation; certificate: { signerBitmap: Uint8Array; signatures: Uint8Array[] } }
signed        = SHA-256("chronolog-ledger/qc-exec/v2" || CBOR(Attestation))                       with ML-DSA-65
committeeHash = SHA-256("chronolog-ledger/committee/v3" || id || uint64be(weight) || …)             members in the order of their ids
```

`contractHash` is the program the ledger was bound to, `executedThroughMs` the time up to which its entries were final, `domainStateRoot` the root of its state there ([Spec 05 §2](05-AUTHENTICATED-STATE-AND-WITNESSES.md)). Members need no protocol among themselves: at one final cut all work out the same bytes. The bitmap is not signed, so it does not matter which of them did.

It holds if, in this order:

| | Else |
|---|---|
| there are 1 to 58 members, in the order of their ids, each once, with a weight, which add up to less than 2^64 | `qc:invalid_config`, `qc:too_many_members`, `qc:weight_overflow` |
| the attestation names this committee | `qc:context_mismatch` |
| the bitmap has a bit for each member and no more, and there is a signature for each that is set | `qc:bitmap_length`, `qc:nonzero_bitmap_padding`, `qc:sig_count_mismatch` |
| those who signed have **more than two thirds** of the weight: `3 × signed > 2 × total` | `qc:insufficient_weight` |
| each signature is good | `qc:invalid_signature` |

* It is evidence for others and **never decides what is final** in its own ledger. That do the anchors or batches of the log (Spec 00 §3).
* Two such majorities always share a third of the weight and more (`weighted_quorum_intersection`).
* A signature takes 3,309 bytes: some 10 KB with 3 of 4 members, 16 KB with 5 of 7, 30 KB with 9 of 13. How a ledger with thousands of members shows a root is [Spec 10 §6](10-MEMBER-CONSENSUS.md).

## 3. The bridge: an asset of one ledger, used on another

At *home* a `vault` keeps what people deposit. *Away*, on the other ledger, a `claims` lets as much of a claim go, and takes it back when somebody leaves. Each writes what happened into a row of its state, and the other goes by that row once it is shown. This is how a private ledger holds public money.

* **In.** `deposit` pays into the vault and writes `in/<name>`: to whom, how much, and who gets it back should it never arrive. Shown away, `enter` pays exactly that to exactly that person.
* **Out.** `leave` gives claims back and writes `out/<name>`. Shown at home, `pay` pays whom it names.
* **All claims there can ever be are made once,** when `claims` begins, of an asset that nobody can make more of, and lie with it. So more than was let in is never about, and nobody has to be trusted not to make some.
* **Opening.** Neither ledger has to be new. The vault begins first. Then `claims`, which names the vault. Then the vault's founder says once whose claims it answers for (`answer`). Before that it takes no deposit. Whoever deposits first reads both and compares them (`isBridge`).
* **The limit** is what the vault holds at most. It bounds what a dishonest committee can take.
* **Selling an exit.** An exit can name an account at home whose member is its holder. Whoever holds it sells it by changing its members.

### 3.1 Whom each believes

`Peer` says it: a ledger, and by whose word.

* **A committee's** (`signed`): it knows its hash, and as `keeper` the account *over there* that says who signs next. That account writes a note `committee`. Shown under a state that the present committee signed, `follow` makes the next one count. Anybody can carry it.
  * From then on nothing else counts that the old one signed, but for that very state (`counts_says`). So its leaked keys are worth nothing here. An exit it had proved is proved again, and still paid once, since its name says what it is and not who proved it.
  * It may not be older than a state the vault was shown already.
  * Without a keeper the committee can never change.
* **A thing's** (`thing`): one on this same ledger that says which state stands. That is the `watch` of [Spec 07](07-DISPUTES.md), for whoever doesn't want to believe a committee. Nothing else in a bridge is different.

### 3.2 When the other ledger goes silent

Anybody can start closing the vault. For `waitMs` anybody can show it a later state than it knows.

* One from after closing began shows that the other ledger is alive, and the vault is open again.
* Otherwise it is closed for good, and the latest state it was shown is the last. Then `leave` pays whoever has claims in that state, on their word; `pay` whoever had left in it; `return` gives back a deposit that hadn't arrived in it. If it never was shown a state, all deposits go back.
* **Whatever is paid from a state shows that one too.** So the last is never older than any it paid from, and there is enough for everybody (`enough_for_all`).
* Nobody needs the other ledger for this, only a copy of its last state. So everybody keeps the last one, with the ways to what is theirs.

**What that asks for, and what it can't do**

* Somebody looks at home once every `waitMs`, or an old state can win.
* What happened over there after the last state is undone.
* Claims that lie with a thing over there can't be taken out like this, since its program runs only there. An `account` can: its members speak for it at home.
* It is for a ledger that stopped. A committee that goes on signing can keep the vault open while it leaves out somebody's exit. Against that, too, there is the `watch`: a request.
* A committee that lost its keys can't name the next one, and nobody can in its place. A way around it would be a way to take the vault. What is left is the way out.

### 3.3 What one person can do alone

| Who | Can | Cannot |
|---|---|---|
| Members of the other ledger's committee with two thirds of the weight or less | Nothing | Sign a state: not with their weight written larger, their name listed twice, others left out, or signatures from another ledger |
| Any role on either log | Nothing | Say who signs next. No program here asks for a role |
| The keeper's members | Name the next committee, as far as their ledger lets them and the present committee signs it | Do so past the present committee |
| Whoever opened a vault | Say once whose claims it answers for, which depositors compare | Say it again, or change anything |
| Whoever issued the asset | Nothing | Pay out |
| Whoever makes a thing that looks like a vault or a claims | Nothing | Have it believed: each names the other by its id |
| The owner of a ledger without voters | Bind its program anew. Away: write a state that says what they like, which an honest committee then signs, and empty a vault that believes that committee. At home: replace the rules | Have a vault that goes by a `watch` follow other rules than it was opened with (Spec 07 §8) |
| One orderer, or one who ends the ledger away | Stop it, or leave somebody out | Keep anyone from the way out |

### 3.4 What is proved

About the Rust that decides (`passage`, `proof/PassageProof.lean`), for all histories:

| Theorem | Says |
|---|---|
| `last_word` | Once closed, nothing it is shown changes that, or which state is the last |
| `alive_opens` | A state from after closing began opens it again |
| `counts_says` | After a change of the committee, of the old one's states only the one it handed over with counts |
| `enough_for_all` | If the other ledger keeps its rules, what lies in the vault is exactly the deposits that hadn't arrived in the last state, the claims about in it, and the exits not yet paid |
| `all_goes_back` | If it was never shown a state, it paid nothing and has all deposits |

And about the kernel for whatever program: `imports_attested`, `import_judged`, `import_used_once`, `answered_by_its_program` (Spec 03 §6). *Not proved:* that `vault` and `claims` put the right things into `passage`. `bridge.test.ts` tests it, on Rust, and Lean's kernel comes to the same on each of its steps.

### 3.5 When the other log changes its signers by steps

[09-LEAST-WORK.md](09-LEAST-WORK.md) §4; Chronolog's `docs/ORDER_RECOVERY.md`. *Design; it comes with Chronolog's way between logs.* The keeper then goes. The vault keeps the last step it was shown, and goes over to another by the same rule as a device. A claim rests on a batch, and these are its rules (`formal/tla/ClaimWaits.tla`):

1. **The paying log counts by the dates of its own batches** since when it has held that batch, and never by the other log's dates. Whoever has a stolen ordering key can date a batch hours before it was made. The claim waits for as long as the vault says.
2. *A step that changes who orders begins the wait anew.* One that keeps the orderer changes nothing.
3. *But only a step that is shown within the other log's waiting time,* 7 days by default, as its list had it when the vault was opened. So a claim is settled after that time and one wait at the latest. Otherwise an owner could hold it up for ever by naming another orderer every few days.
4. *The claim ends if somebody shows that the batch isn't in:* by a chain under the last step taken that has another batch in that place, or by a stronger step in place of the one the batch was made under. It can be made anew once the entry is in the chain again.
5. *A new claim is shown under the last step the vault has taken.*
6. *Somebody has to look at the claims,* and the wait has to be longer than they need. A branch that a thief shows only to the paying log is seen by nobody else.
* **What stays open:** a claim can't be safer than the entry it rests on. If the other log goes silent, a claim already made is paid if nobody shows another chain. If it is stopped by two batches for one place, new claims wait for its next step.

**Following a stronger step is the default for whoever reads another log. A vault's own default is to stop**, because money leaves it for good.

## 4. Kinds of trust between ledgers

| | Who decides in the end | Where its data is | What another ledger recognizes |
|---|---|---|---|
| **A ledger of its own** | its own members | with them. Who reads it needs the row and the way to it, and nothing of its history | each thing names whom it believes |
| **A private ledger beside a public one** | its members | with them, and the last state for the way out | public money through a vault. It discloses the rows it shows |
| **One that is checked** ([Spec 07](07-DISPUTES.md)) | the ledger where its vault is, by its rules | with somebody who looks | states that stood |
| **A fork** | whoever began it | up to the fork, the shared history | nothing by itself ([Spec 03 §4.4](03-RESOURCES-AND-AUTHORITY.md)) |
| **A replica** | the same log, the same rules | the whole, or a checkpoint and what came after | it is the same ledger |

**Why one row and not the other ledger's state.** If a program could read another log, it would have to run that log's program, disclose whatever it looks at, and go by something that changes after it decided. A row that comes with the entry is fixed bytes, shows only itself, and names whose word it rests on.

## 5. How this is checked, and what else stood here

* **Three ways to one result.** The Rust rules, in the log's sandbox and on their own, and the rules in Lean have to agree in each code, count and root (`conformance/`). Bytes, ids and hashes are compared in `ids.test.ts`, `genesis.test.ts`, `state-tree.test.ts` and `entry-seals.test.ts`; whole transitions in `transition-parity.test.ts`, `rust-parity.test.ts` and, for every run of the kit's tests, `kit-parity.test.ts`; evidence between ledgers in `judge-parity.test.ts`; the bounds in `work.test.ts`. The golden vectors of the first kernel went with it. What they fixed is in these.
* **The demonstrations** are in `examples`: an escrow on a log without a host, a committee whose state a stranger checks offline, and a bridge.
* **The order of the work** isn't kept here any more. The phases and the milestones `FM-1` to `FM-8` described a kernel, a language and a checker that are gone. What was a milestone is a theorem now, or stands under "not proved" (Spec 03 §6, Spec 04 §7, Spec 07 §11).
* **Before a proof system may move value** it needs an independent review of one fixed set of parameters: the error of the interactive proof; of making it non-interactive, classically and against a quantum adversary (QROM); of finding collisions with a quantum computer (BHT); of proofs about proofs; and, where something is hidden, that it stays hidden. No system is called stronger than its own documents say. What gets proved, and how the state is laid out for it, is Chronolog's `docs/PROOFS_BY_DESIGN.md`.
