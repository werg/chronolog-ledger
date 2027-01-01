# 06 — Between Ledgers

**Central question:** *How does one ledger act on what stands in another, and what has it to believe for that?*  
**Owns:** how the ledger reads what Chronolog shows it of another log (§1), and the bridge (§2). Code: `crates/book/src/imports.rs`, `packages/core/src/imports.ts`; `crates/contracts/{bridge,vault,claims,passage}`; `packages/kit/src/bridge.ts`. In Lean: `Shown.lean`.

## 1. Rows of another ledger

An entry can bring rows of another log. **Chronolog checks them before the ledger's program runs** (its `docs/SHOWN.md`): that log's signers and their steps, their votes for the state, the way from its root to each row, and what may be taken only once. The ledger has no certificate, committee or signature check of its own for it. It gets what was found:

```ts
interface ShownPart {
  of: { kind: 'source'; name: string }                       // a source that this domain has set
    | { kind: 'log'; logId: Bytes32; domainId: string }      // a log that introduced itself. Nobody here said to believe it
    | { kind: 'none' }                                       // nobody's word: whoever reads it knows the root already
  root: Bytes32
  throughMs: U64 | null                                      // up to when that state has everything; null where it is nobody's word
  rows: { path: PathStep[]; value: Uint8Array | null; taken: PathStep[] | null }[]     // null: nothing stands there, which is shown as well
}
```

* **Whom to believe is set in the reading log,** once, as a *source*: which log and domain, how many of its signers, how old a state may be, and what happens when the signers change (`LedgerSession.setSource`). It is an act of the log's authority and takes whoever decides about the program: where voters govern the ledger, they agree to it like to another program (`propose` with `sourceAct`).
* **What it means is up to the program.** Every program that the entry asks is shown the parts. It compares the source with the one in its own state. One that doesn't compare believes anybody. On a ledger that others check, only rows of its home's contracts can be shown ([07 §7](07-DISPUTES.md)).
* **Any row can be shown,** by its place in the other state: `['tree', <topic>, <table>, <key>]`, without the key where a topic has just one such row (`stateRowPath`, `balanceRowPath`) ([Spec 05 §1](05-AUTHENTICATED-STATE-AND-WITNESSES.md)). A row that isn't there can be shown too.
* **Once.** What a contract pays for a row it notes in its own state, under the name that the row has. So the row counts once, whoever shows it, under whichever state. Chronolog can keep the mark as well (`taken`).
* **Anybody may carry it.** It needs no trust in whoever does.
* **The transaction says how much it shows at most** (`shows`), since each program that is asked is given all of it. That is part of what it counts (Spec 03 §2.2).

**Trust.** Whoever goes by a source believes that as many of the other log's signers as the source asks for sign only what they worked out themselves. If they sign a false state, the contract acts on it, and the damage ends with the contracts that go by that source. Who must not rely on that has the steps checked ([Spec 07](07-DISPUTES.md)).

**Two votes for different states of one place** are evidence against whoever gave both. A vote is evidence for others and decides what is final in its own ledger only as that log's finality says (Spec 00 §3).

## 2. The bridge: an asset of one ledger, used on another

At *home* a `vault` keeps what people deposit. *Away*, on the other ledger, a `claims` lets as much of a claim go, and takes it back when somebody leaves. Each writes what happened into a row of its state, and the other goes by that row once it is shown. This is how a private ledger holds public money.

* **In.** `deposit` pays into the vault and writes `in/<name>`: to whom, how much, and who gets it back should it never arrive. Shown away, `enter` pays exactly that to exactly that person.
* **Out.** `leave` gives claims back and writes `out/<name>`. Shown at home, `pay` pays whom it names.
* **Rows shrink to a 1-byte mark once they are taken.** Whoever takes one leaves a mark under its name, which stays for good. Shown to the ledger that wrote the row, the mark lets anybody shrink the row there to a 1-byte tombstone (`arrived`, `exitPaid`) instead of dropping the key. So neither side grows by more than a mark for each crossing, nothing is ever taken twice, and a name can never be reused on either side.
* **All claims there can ever be are made once,** when `claims` begins, of an asset that nobody can make more of, and lie with it. So more than was let in is never about, and nobody has to be trusted not to make some.
* **Opening.** Neither ledger has to be new. The vault begins first. Then `claims`, which names the vault. Then the vault's founder says once whose claims it answers for (`answer`). Before that it takes no deposit. Whoever deposits first reads both and compares them (`isBridge`).
* **The limit** is what the vault holds at most. It bounds what dishonest signers can take.
* **Selling an exit.** An exit can name an account at home whose member is its holder. Whoever holds it sells it by changing its members.

### 2.1 Whom each believes

`Peer` says it: a ledger, and by whose word.

* **A source's** (`source`): the name of one that this domain has set (§1). When the other log changes its signers by steps, the source follows them, and nobody has to tell the vault. *A stronger step,* with which somebody replaces signers that are lost or stolen, is different: `bridgeSource` and `LedgerSession.setSource` have the source stop there, though Chronolog's own default is to follow, because money leaves a vault for good. A vault whose source stopped closes by the last state it was shown, or goes on once those who govern this log set the source anew: that act names the step it goes on from, so everybody who is asked sees it.
* **An account's** (`account`): a contract on this same ledger that says which state stands. That is the `watch` of [Spec 07](07-DISPUTES.md), for whoever doesn't want to believe the signers. Nothing else in a bridge is different.

### 2.2 When the other ledger goes silent

Anybody can start closing the vault. For `waitMs` anybody can show it a later state than it knows.

* One from after closing began shows that the other ledger is alive, and the vault is open again.
* Otherwise it is closed for good, and the latest state it was shown is the last. Then `leave` pays whoever has claims in that state, on their signature; `pay` whoever had left in it; `return` gives back a deposit that hadn't arrived in it. If it never was shown a state, all deposits go back.
* **Whatever is paid from a state shows that one too.** So the last is never older than any it paid from, and there is enough for everybody (`enough_for_all`).
* Nobody needs the other ledger for this, only a copy of its last state. So everybody keeps the last one, with the ways to what is theirs.

**What that asks for, and what it can't do**

* Somebody looks at home once every `waitMs`, or an old state can win.
* What happened over there after the last state is undone.
* **`leave` is on the word of whoever has the claims in the last state.** A key signs. An account under `account` names what it began with, which its id says, and the members who sign are counted by the rules that the last state has for it, or, where that state shows that it never began, by those it began with. So a member who was removed over there has no word here. Only members who are keys count: an account that only other accounts or a unit of an asset speak for can't leave, and neither can one under another program, such as what was set aside. The vault is told at its opening which `account` program it reads.
* It is for a ledger that stopped. A committee that goes on signing can keep the vault open while it leaves out somebody's exit. Against that, too, there is the `watch`: a request.
* If those who sign over there lost their keys, only a stronger step names others, and the source stops at it. What is left is the way out, or setting the source anew.

### 2.3 What one person can do alone

| Who | Can | Cannot |
|---|---|---|
| Fewer of the other ledger's signers than the source asks for | Nothing | Sign a state: not with their weight written larger, their name listed twice, others left out, or signatures from another ledger |
| Any other role on either log | Nothing | Say who is believed. No program here asks for a role |
| Whoever may set a source in the vault's log | Set it to signers of their own, and empty the vault. In a ledger that its voters govern that takes more than two thirds of them. Where an owner governs alone, only a vault that goes by a `watch` is safe from them | Change which source the vault goes by |
| Whoever opened a vault | Say once whose claims it answers for, which depositors compare | Say it again, or change anything |
| Whoever issued the asset | Nothing | Pay out |
| Whoever makes a contract that looks like a vault or a claims | Nothing | Have it believed: each names the other by its id |
| The owner of a ledger without voters | Bind its program anew. Away: write a state that says what they like, which honest signers then sign, and empty a vault that goes by them. At home: replace the rules | Have a vault that goes by a `watch` follow other rules than it was opened with (Spec 07 §8) |
| One orderer, or one who ends the ledger away | Stop it, or leave somebody out | Keep anyone from the way out |

### 2.4 What is proved

About the Rust that decides (`passage`, `proof/PassageProof.lean`), for all histories:

| Theorem | Says |
|---|---|
| `last_word` | Once closed, nothing it is shown changes that, or which state is the last |
| `alive_opens` | A state from after closing began opens it again |
| `enough_for_all` | If the other ledger keeps its rules, what lies in the vault is exactly the deposits that hadn't arrived in the last state, the claims about in it, and the exits not yet paid |
| `all_goes_back` | If it was never shown a state, it paid nothing and has all deposits |

And about the kernel for whatever program: `answered_by_its_program` (Spec 03 §6). That a row stands in the state it is shown under, and that the signers signed that state, is Chronolog's to check and to prove. *Not proved:* that `vault` and `claims` put the right things into `passage`. `bridge.test.ts` tests it, on Rust, and Lean's kernel comes to the same on each of its steps.

### 2.5 When the other log changes its signers by steps

[09-LEAST-WORK.md](09-LEAST-WORK.md) §4; Chronolog's `docs/ORDER_RECOVERY.md`. *Design.* The vault keeps the last step it was shown, and goes over to another by the same rule as a device. A claim rests on a batch, and these are its rules (`formal/tla/ClaimWaits.tla`):

1. **The paying log counts by the dates of its own batches** since when it has held that batch, and never by the other log's dates. Whoever has a stolen ordering key can date a batch hours before it was made. The claim waits for as long as the vault says.
2. *A step that changes who orders begins the wait anew.* One that keeps the orderer changes nothing.
3. *But only a step that is shown within the other log's waiting time,* 7 days by default, as its list had it when the vault was opened. So a claim is settled after that time and one wait at the latest. Otherwise an owner could hold it up for ever by naming another orderer every few days.
4. *The claim ends if somebody shows that the batch isn't in:* by a chain under the last step taken that has another batch in that place, or by a stronger step in place of the one the batch was made under. It can be made anew once the entry is in the chain again.
5. *A new claim is shown under the last step the vault has taken.*
6. *Somebody has to look at the claims,* and the wait has to be longer than they need. A branch that a thief shows only to the paying log is seen by nobody else.
* **What stays open:** a claim can't be safer than the entry it rests on. If the other log goes silent, a claim already made is paid if nobody shows another chain. If it is stopped by two batches for one place, new claims wait for its next step.

**A vault's own default is to stop at a stronger step** (§2.1).

## 3. Kinds of trust between ledgers

| | Who decides in the end | Where its data is | What another ledger recognizes |
|---|---|---|---|
| **A ledger of its own** | its own members | with them. Who reads it needs the row and the way to it, and nothing of its history | each contract names whom it believes |
| **A private ledger beside a public one** | its members | with them, and the last state for the way out | public money through a vault. It discloses the rows it shows |
| **One that is checked** ([Spec 07](07-DISPUTES.md)) | the ledger where its vault is, by its rules | with somebody who looks | states that stood |
| **A fork** | whoever began it | up to the fork, the shared history | nothing by itself ([Spec 03 §4.4](03-RESOURCES-AND-AUTHORITY.md)) |
| **A replica** | the same log, the same rules | the whole, or a checkpoint and what came after | it is the same ledger |

**Why one row and not the other ledger's state.** If a program could read another log, it would have to run that log's program, disclose whatever it looks at, and go by something that changes after it decided. A row that comes with the entry is fixed bytes, shows only itself, and names whose word it rests on.

## 4. How this is checked, and what else stood here

* **Three ways to one result.** The Rust modules in Chronolog's runner, the same Rust built for this machine, and Lean have to agree in each code, count and root (`conformance/`). Bytes, ids and hashes are compared in `ids.test.ts`, `genesis.test.ts` and `state-tree.test.ts`; whole transitions in `transition-parity.test.ts`, `rust-parity.test.ts` and, for every run of the kit's tests, `kit-parity.test.ts`; steps shown between ledgers in `judge-parity.test.ts`; the bounds in `work.test.ts`. The golden vectors of the first kernel went with it. What they fixed is in these.
* **The demonstrations** are in `examples`: an escrow on a log without a host, a committee whose payout a stranger checks offline, and a bridge.
* **The order of the work** isn't kept here any more. The phases and the milestones `FM-1` to `FM-8` described a kernel, a language and a checker that are gone. What was a milestone is a theorem now, or stands under "not proved" (Spec 03 §6, Spec 04 §7, Spec 07 §11).
* **Before a proof system may move value** it needs an independent review of one fixed set of parameters: the error of the interactive proof; of making it non-interactive, classically and against a quantum adversary (QROM); of finding collisions with a quantum computer (BHT); of proofs about proofs; and, where something is hidden, that it stays hidden. No system is called stronger than its own documents say. What gets proved, and how the state is laid out for it, is Chronolog's `docs/PROOFS_BY_DESIGN.md`.
