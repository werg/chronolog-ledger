# What is still bolted on, and what takes its place

Status: 23 December 2026. A list to work from. Each part goes in the commit that brings what replaces it; nothing is kept beside it.

The ledger is meant to be a topic of a log like any other, with rules that are content of the log. Where it has a way of its own for something every topic needs, that way goes, and what is missing is built in Chronolog or Tendriller.

| | Bolted on today | Instead | Waits for |
| :-- | :-- | :-- | :-- |
| 1 | A page declares the ledger with `module: null`; the owner then calls `register` and `setUp` | Declared in `domain.mjs` with its genesis, like other topics (§1) | Batch programs (spec 11) |
| 2 | 14 calls of its own for a page, no live updates, an index in memory | Live queries and SQL over what the program shows; paying is a command (§2) | Batch programs, Tendriller's SDK |
| 3 | A certificate format for other ledgers (`LedgerImport`, `ExecutionSignable`, `SettlementQC`, `attest.ts`), its signatures collected by hand | An answer from a source, as for every log (§3) | Chronolog's headers and answers |
| 4 | `CertifiedExport`, `ClaimBundle`, `AcceptancePolicy`, `LedgerProofBackendRegistry`: no source outside the tests uses them | Nothing (§3) | Only `lean-tree`, which touches the same files |
| 5 | Taking a seat works in Node only | A seat in a page's Worker or any device, with a key of its own (§4) | Chronolog 0.4.0, and a seat key apart from the session's |
| 6 | The members who order and the voters who govern are two lists | One vote an account ([10-MEMBER-CONSENSUS.md](specs/10-MEMBER-CONSENSUS.md) §2) | A row in Chronolog's authority |
| 7 | Revoked keys, roles of the log and `authorityCutMs` are copied into the ledger's config, so whoever runs the log can stop somebody's money | A table `people` in the rules: each person's devices and helpers, which only they change. The kit's `person` contract and its proofs are where it starts from. The `office` contract goes with the roles: a treasury does the same with members it names itself, and can change them and keep its address | Batch programs |
| 8 | A payment is signed twice: the intent, and the fact around it | An entry that no carrier signs. The program says from its bytes which signatures make it valid | Batch programs |
| 9 | A replica compares the ledger's program with the one its own code brings | Any program its log has bound runs (spec 12 §7) | Batch programs |

**What stays of its own, and why.** The contracts' language (CRL): small, bounded, and what the Lean proofs rest on. The intent, since several people can sign one, and a vault elsewhere must be able to judge it without the log. The question period of checked vaults, which becomes one kind of evidence for everybody (`stood`).

## 1. Declared like any topic

A page cannot bind the ledger today because its genesis and config name the log, which does not exist yet when the page is written. So:

- **The host tells the module where it runs**: log id, domain and the log's creator come with `start` and `run`, and are never in the binding. Then the same binding is right in every log. Identities stay different from log to log, since the module puts the log id into them itself.
- **A genesis can say "the creator" or "the account of genesis object *i*"** wherever it names a principal: owner, issuer, grantor. The module fills both in at `start`. The second is for an asset that no single key can mint: its issuer is the account of a treasury that is itself in the genesis, and that account's number depends on the log. Nothing is circular, since a genesis object's id follows from log, domain and *i* alone (Spec 03 §1.2), and not from what the object holds.
- The page's `domain.mjs` then has all of it, and creating the page creates the ledger:

```js
export const topics = {
  names: { module: 'app/names' },
  money: ledgerTopic({ assets: [{ name: 'Hours', decimals: 0, minter: CREATOR }] }),
};
```

`register`, `setUp`, `bind` and `ledgerPageTopics` go. Lane, committee and privacy are said where a page says them for its other domains.

## 2. Read and used like any topic

**Reading.** No rule of the ledger can list a table, so lists are not the program's to answer. For every batch program a device keeps a local table that follows the state by `changes` (spec 11 §4): it gets each row that differs between two roots and nothing else. A program says once how its rows are filed, for the ledger by owner, by contract, by grantor and by asset. That is what `object-index.ts` does by hand today, and it goes. On top of the local table come:

- live queries, `balances`, `objects`, `history`, which tell the page when their result changes, and say of each row whether it is final;
- SQL to read, in the same database as the page's other tables, so that "who paid for lunch" is a join of names and payments. The tables are made from the state and can be made again at any time. Nothing is decided by them.

**What `ledger/read/1` answers.** Collected from what the page, the session, the kit and Namlu read today. Every question takes a list, so that a screen is one call, and is asked on a root that the host chooses: the final one, or the view with this device's own pending writes.

| Question, by | Answer for each | Who asks today |
| :-- | :-- | :-- |
| object id | the live object, or none | wallet, review, every contract of the kit |
| object id and version | whether it was consumed | Namlu: is this hold still open |
| owner and resource | balance, zero if there is no row | page, Namlu |
| resource | definition and supply | asset lists, review |
| capability's object id | its grant, those of its ancestors, and what can still be spent of it at a given time | allowances. Namlu adds this up by hand |
| signers and command id | the transaction id, or none | Namlu: was this paid |
| transaction id | its receipt | history |
| actor and import id | whether it was used | bridge, vaults |
| program hash | whether it is there, and its bytes | review, before an output names it |
| effect id | the intention | Chronolog's effects |
| resource and unit | whether it was ever minted | nobody yet. It belongs here, as units have a table |
| nothing | the interfaces it speaks and the limits a transaction must keep | every client, before it writes one |

**Lists come as named rows, `ledger/rows/1`.** `changes` gives raw rows, and a client that decodes those depends on the layout again. So the module turns each changed row into a named one: which table, the key's parts, the value decoded, and the labels it is filed under. The labels are owner, contract, grantor, asset, and *named*: each 32-byte value in the data of an object that a contract holds. The last one finds all open holds and offers that concern a person, for any contract, also one the module has never seen. It may find too much, and the client reads the terms anyway.

**Paying** is a command of the topic with one step in between: the Worker makes the intent, runs it on the present state, and shows the person what would change. Only their yes signs it. The key stays in the Worker, and no option of a page skips the question. A page that wants no question for small sums uses an allowance the person has granted, which has a limit the ledger itself keeps.

## 3. One way between logs

It is designed: Chronolog's `docs/PROVEN_LOGS.md` (branch `proven-logs`), with one tree a domain, one chain of headers a log, a source that says what the reader accepts, and an answer that is a path. Nothing further is invented here. For the ledger it means:

| Today | Then |
| :-- | :-- |
| `ExecutionSignable`, signed by the committee beside its batches | The header, which names the state before the batch. One signature. After the last payment one more batch without facts names the last state |
| `CommitteeConfig`, `committeeConfigHash` | The log's signers, as its authority state names them, with a link for each change since the point the reader believes |
| `LedgerImport`: a row of an object, an account, or a gap | `get` with the path `topic/ledger/objects/…` and so on. "Unused" is a gap, as now |
| `ImportSource` in the config | A source. The ledger's config or a vault's terms hold its hash |
| Which import was used (`consumed`) | `once` at the source |
| Claims, steps, findings (spec 07) | Kept. A claim that stood is the evidence `stood` |

**The ledger's root is the digest at its topic's place in the domain's tree** (Spec 05). An answer goes from the domain's root over `topic/<name>` and the table to the row, and nothing is copied or hashed twice. Evidence for a disputed step starts at the ledger's root, so the size of a step (Spec 07 §7.2) stays as it is. The two maps above it make an answer longer, and an answer is part of the transaction that brings it, so its bytes count there.

**A log without batches** has a place in it too. A header says for each domain through which time its facts are decided. Where the authors' order counts, that is all the signers agree on, and the state root is then signed by a member's device, or by the signers if they fold. So an anchor is a header that says `through` and orders nothing. A reader sees one form, and the source says whose signature on the root is enough. Until such a root exists there is no answer, only a wait.

**What goes from this repository.** Now, since nobody uses it: `packages/core/src/evidence.ts` without `settlementQC`, `local-claim.ts`, `final-cut.ts`, `packages/runtime/src/proof-backend.ts` and `witness.ts`; about 1,250 lines, their vectors and tests, `Evidence.lean`, and the chapters in specs 01, 02, 03 and 06. Later, with the answers: `core/src/imports.ts`, `settlementQC`, `runtime/src/attest.ts`, `ledger-program/src/imports.ts`, `SettlementQc.lean`; the kit's vaults and bridge then take an answer. Lists for Chronolog are in `PROVEN_LOGS.md` §6.

A proof system, when there is one, is a verifier in Chronolog and the evidence kind `proof`. The ledger needs no registry for that.

## 4. A seat on a member's own device

Chronolog 0.4.0 can run the committee's engine where there is no file system (`createCommitteeEngine`). What is left is one danger: a member that forgets what it voted can vote twice at one height, and that is what a cheat does.

- **The seat key is made in the store that keeps the journal, and is nowhere else.** It is not the person's key and not the session's. If the browser throws its store away, the key is gone with the journal, so nobody is left who could vote twice. The seat is empty until the person takes a new one, which is an ordinary change of seats.
- **One tab votes.** The journal already shuts out all but the last process that opened it. In a browser a lock held by one tab decides it before that.
- **A vote is written down for good before it is sent** (IndexedDB with `durability: 'strict'`), and the page asks the browser to keep the store. A browser that refuses gets a warning before the seat is taken.
- **What this does not cover:** a device put back to an older copy of itself, by a backup or a copied profile, has the key and an old journal. It can then vote twice without wanting to. The other members can prove it, and it counts among the third that may cheat. So whoever makes backups leaves this store out, and the interface says so.
- **A tab that is closed does not vote.** More than two thirds must be awake for anything to become final. A ledger whose seats are all browsers settles when people look at it. That is fine for a club and not for a shop, and the page says how many seats are awake. The usual seat stays a small process on a machine that is always on.

Chronolog has to let `joinCommittee` sign with a key other than the session's, and give its frames a way through the page's connection. `takeSeat` then takes the engine and the store from outside, and works in Node and in a Worker alike.

## Order

1. Delete what nobody uses (row 4), when `lean-tree` is on `main`.
2. Chronolog 0.4.0. Seats on devices (row 5) with it, as soon as the seat key is apart.
3. Batch programs: rows 1, 2, 7, 8 and 9 in one move, with the part in Tendriller's SDK.
4. Headers and answers: row 3.
