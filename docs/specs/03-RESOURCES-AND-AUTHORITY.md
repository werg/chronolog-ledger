# 03 — Resources and Authority

**Central question:** *Who has what, who may take it from them, and what does each entry change?*  
**Sole owner of** (per [Spec 00 §2.1](00-CHRONOLOG-REFACTORS.md)): `ResourceId`, `ResourceDescriptor`, `SupplyRecord`, `Mark`, `RowTerms`, `LaidRow`, `StatementCore`, `SignedStatement`, what the ledger's tables hold ([Spec 05](05-AUTHENTICATED-STATE-AND-WITNESSES.md) owns their layout), `IntentBody`, `TransitionIntent` and the six stages. `Ask` and what a program says are [Spec 04](04-PROGRAMS.md)'s. Code: `crates/ledger/src`; types in TypeScript: `packages/core/src/transition.ts`; in Lean: `formal/lean/ChronologLedger/{Types,Kernel}.lean`. No format is frozen before the first public release.

> **Will change with [Spec 13](13-people.md)** (persons and their devices, a plain payment, its price, freezing by asset): its §16 lists what in this page.

---

## 1. What there is

### 1.1 Rows and things

| | What it is | Where it lies |
|---|---|---|
| **Asset** | A kind of thing somebody can have: a currency, a share, a collection. Its definition never changes | `asset/<id>`, and how much of it there is under `supply/<id>` |
| **Row** | So much of an asset that belongs to somebody. **All value lies in rows, and nowhere else.** A balance is a row with nothing attached; one that was laid says how it may leave its owner without them | a balance with its owner, `account/<id>`; a laid row in a topic of its own, `row/<id>` |
| **Thing** | An account whose word is its program's: a contract, a pool, an account that several share. It has balances like anybody, and a small state that only its program writes | `account/<id>` |
| **Program** | A function from a question to an answer ([Spec 04](04-PROGRAMS.md)) | `program/<id>` |

And one thing about the past: a **mark** says that something which can happen once has happened (§1.3).

An entry names all that it touches, so whoever orders entries knows from their bytes which of them can go side by side ([Spec 14](14-TOPICS.md)). Each ledger is one `(logId, domainId)`; a transition that names another is refused (`intent:wrong_domain`). Value moves between ledgers when a thing acts on a row of another ledger that is shown to it ([Spec 06](06-COMPOSITION-AND-MINIMAL-CORE.md)).

### 1.2 Encoding, principals and assets

All structures use **Strict Ledger CBOR** ([Spec 00 §2.3](00-CHRONOLOG-REFACTORS.md)): definite lengths, shortest integers, sorted map keys, depth at most 32, no floats, one spelling for each value. A decoder refuses a missing, extra or malformed field.

* **Amounts** are `U256` on the wire, `bstr(32)`, big-endian. There is never 2^128 or more of an asset, so what lies in a row is below that. A stored balance is 16 bytes, the lowest first.
* **Ids** and digests are `bstr(32)`, ML-DSA-65 keys `bstr(1952)`, signatures `bstr(3309)`. Times are `U64` milliseconds, days are counted from 1970 in UTC.

#### Who somebody is
```text
principalId     = SHA-256("chronolog/principal/v2" || CBOR(["ml-dsa-65", key[1952]]))        a key
thingId         = SHA-256("chronolog-ledger/thing/v1" || txId || uint32be(i))                 a thing that began with ask i
assetPrincipal  = SHA-256("chronolog-ledger/asset-principal/v2" || resourceId)                an asset, where some is made of it
```
A key proves itself, since its id is its hash, and needs no directory. The other two are hashes of something else, so nobody has a key for them. A person with several devices, or a group, is a thing under the program `account`.

The binding's config says how much a transition may count (`maxFuel`), whether transitions may add programs (`programs: 'open' | 'genesis'`), and whether steps can be shown elsewhere (`checkable`, [Spec 07](07-DISPUTES.md)). Changing it is an act of the log's authority. Which other ledgers to believe is no matter of the config: whoever relies on one says so in their own state.

#### Assets
```ts
interface ResourceDescriptor {
  kind: 'fungible' | 'non-fungible'
  originLogId: Bytes32; originDomainId: string
  issuerPrincipalId: Bytes32
  freezer: Bytes32 | null                       // who can freeze what others have of it (Spec 13 §12)
  salt: Bytes32
  displayDecimals: number                       // display only; 0 for a collection
  mintedBy: 'nobody' | 'issuer'                 // who may make more of it later
  maxSupply: U256 | null                        // the most there may be at a time
  metadataDigest: Bytes32
}
resourceId = SHA-256("chronolog-ledger/asset/v1" || CBOR(ResourceDescriptor))    // its last bit: whether there is a freezer
unitAsset  = SHA-256("chronolog-ledger/unit/v1" || resourceId || unit)             // its last bit: that of the collection
```

**An asset is called by all that is said of it**, so nobody can put another definition under its id. It is defined by the genesis or by a transition in which its issuer has a say, as a signer or as a thing that is asked (`resource:issuer_unsigned`), once (`resource:already_defined`), and for this ledger.

* **Some of it is made** by a take from its supply (§2.3), by its issuer's word: a signer's, or a thing's whose program answers with that very take (`supply:not_allowed`). So who may make how much, and on what conditions, is up to the issuer's program, and an `account` gives others rights to. Of an asset that is `mintedBy` nobody, only the transition that defines it makes some (`supply:fixed`).
* **Some of it is destroyed** by a take that goes back to the supply. Whoever has something may destroy it, and needs no other right.
* **A unit of a collection** is an asset by itself, `unitAsset`, of which there is one. So rows, takes and terms need no second form for units. A mark says that a unit was made, and one that was destroyed is never made again.

### 1.3 The state: topics, tables, marks

The state is a tree over topics, each with a tree of its own over the rows of its tables ([Spec 05 §1](05-AUTHENTICATED-STATE-AND-WITNESSES.md)). Its root commits to everything in it.

| Table | In the topic of | Key | Holds |
| :--- | :--- | :--- | :--- |
| `balances` | an account | asset | what its owner has free of it, above zero |
| `state` | a thing's account | what the program chose; empty for which program it has | what the program wrote |
| `seat` | an account | its one row | which seat of the log its key has, and until when that counts ([Spec 20 §2.5](20-FOUNDATION-COMPLETENESS.md)) |
| `agreed` | an account | its one row | which numbers of fees it signed for entries of other keys were used (Spec 20 §2.5) |
| `work` | a member of the log | its one row | what is used of their share |
| `marks`, `marks/even`, `marks/odd` | an account or a supply | the mark | `{ txId }` |
| `rows` | a row | its one row | `LaidRow` |
| `definitions` | an asset | its one row | the descriptor |
| `supply` | a supply | its one row | `{ totalMinted, totalBurned, circulating }` |
| `programs` | a program | its one row | its bytes |

#### Marks
Everything that can happen once has one kind of mark:

| Mark | What has happened | Where |
|---|---|---|
| `once { onceId }` | an intention was carried out in this account's name (§2.1) | the account that `once.at` names |
| `unit { unit }` | this unit of the collection was made | the collection's supply |

A mark stays for good. The one exception is a `once` that could be tried only until some minute: it goes into `marks/even` or `marks/odd` by the period of that minute, and the whole table is emptied once nothing in it could be tried any more.

#### Accounts
There is nothing to open. An account exists while something lies in it. A person's and a thing's are the same.

* **In:** anybody can pay anybody. That is an *add*: nothing rests on what was there, so payments to one account don't wait for each other.
* **Out:** only by the owner's word, or for a thing by its program's, in an answer with that very take.
* What a transition pays in can't be spent in the same one, since every take is from what was there before.
* When a thing is over, nobody can take out what is left in its account.

#### Programs
A ledger runs only the programs it has: those of its genesis and, if the config says `open`, those a transition brings (`program:closed` otherwise). A thing whose program the ledger lacks can't begin (`ask:unknown_program`).

---

## 2. The transition

### 2.1 What is signed

The ids of the rows it lays and the things it begins depend on `txId`, so what is signed names them by position and never by id:

```text
txId       = SHA-256("chronolog-ledger/tx/v2" || CBOR(IntentBody))
sigPayload = SHA-256("chronolog-ledger/tx-sig/v1" || logId || encodeUtf8LenPrefixed(domainId) || txId)
planId     = SHA-256("chronolog-ledger/plan/v1" || CBOR(IntentBody without its signers and statements, and with shows 0))
```

A statement cannot name the `txId` of a transition that relies on it, since the body names the statement. It can name the `planId`, which programs are shown. So people can agree to one exact transition, each on their own device and before it is known who else will. An `account` counts such approvals like signatures. It counts a word left in it beforehand the same way, by the same `planId` (`say`, Spec 04): that is for people who agree on different days, and a statement for those who bring everything along in one entry.

```ts
type Named = { kind: 'one'; principalId } | { kind: 'layer' } | { kind: 'ask'; index }   // whoever lays it; the thing that begins with ask `index`
interface RowTerms {
  by: Named | null                    // who may let it go, besides the owner. null: anybody
  of: Bytes32; least: U256; per: U256 | null   // at least `least` of `of` for each begun `per`, never 0. null: the whole row is one piece
  only: Named | null                  // to whom alone, besides the owner
  from: U64; until: { kind: 'day' | 'days'; number: U64 }   // days: 1 to 36,525, from the one on which it is laid
  bound: boolean                      // whether the owner has to wait for `until` too
}
interface Laying { terms: RowTerms; form: RowTerms | null }              // form: how the owner takes what they are paid. null: free
interface LaidRow { owner: Bytes32; resourceId: Bytes32; amount: U256; laid: Laying }

type SupplyOf  = { resourceId: Bytes32; unit: Bytes32 | null }
type RowSource = { kind: 'balance'; owner; resourceId } | { kind: 'row'; rowId } | { kind: 'supply' } & SupplyOf
type Goes      = { kind: 'one'; principalId } | { kind: 'ask'; index } | { kind: 'supply' } & SupplyOf
interface RowTake { row: number; amount: U256; by: Bytes32; to: Goes; laid: Laying | null }
interface RowWant { to: Bytes32; of: Bytes32; amount: U256; form: RowTerms | null }

interface ImportRef { id: Bytes32; ask: number }                         // for the thing that this ask is for (Spec 06)
interface IntentBody {
  once: { at: Bytes32; id: Bytes32 }  // below
  logId: Bytes32; domainId: string
  rules: Bytes32 | null         // good under these rules alone (Spec 12 §6)
  validFromMs: U64 | null; validUntilMs: U64 | null
  signers: Bytes32[]                  // sorted, unique
  rows: RowSource[]                   // what the takes take from, each once
  takes: RowTake[]                    // what the signers let go
  wants: RowWant[]                    // what somebody has to get from others in all, beside what their rows say
  freezes: Freeze[]                   // whom it freezes in an asset or releases (Spec 13 §12)
  holders: Holder[]                   // whose the laid rows are that it takes from, where that can be frozen
  asks: Ask[]                         // the things whose word it needs (Spec 04 §2)
  shows: number                       // how many bytes of other logs it shows at most (§2.2, Spec 06 §1). 0 for most
  admissions: AdmissionAct[]          // letting a program in under a law, or stopping it (Spec 17 §5, §6)
  statements: Bytes32[]               // by their digests
  programs: Uint8Array[]; definitions: ResourceDescriptor[]
}
interface TransitionIntent { body: IntentBody; signatures: (Uint8Array | null)[] }   // one place for each signer, in order
```

**One signature where one is enough.** The entry's id covers the log, the domain, the author, the date and the whole transaction, and the author signs it. So if the author is one of `signers`, that signature counts for the body too: their place in `signatures` is `null`, and has to be (`auth:signed_twice`), so there is one way to write it. In any other place `null` is refused (`auth:not_signed`). Whoever signs beside them signs the body. So does whoever lets somebody else enter it, and the one who enters it then need not be a signer.

- **Everybody is named by their id, and no key is in a transaction.** The log keeps each key once, and a replica holds an entry only when it has the keys of all who signed something in it. Whoever signs here for the first time brings theirs beside the entry, or under its seal in a private ledger, so that nobody else sees who pays.
- The kernel asks the host whether a signature is one of this id's, and takes who the author is from it too (Spec 11 §2). In a private domain that is the author inside the envelope. A step that is shown elsewhere shows its entry, from which the judge tells the same ([Spec 07 §3.1.1](07-DISPUTES.md)).
- **To enter a transaction that names one as a signer is to agree to it.** The entry says so in a part of its own that names the command (`approved`). So whatever enters entries for a person shows them this one before, as `Wallet.send` does, and puts in nothing but what was shown.

**What is to happen once.** `once` names an intention and the account where its mark lies: one of the signers, or a thing that is asked and *whose answer takes it* (`once:not_by_its_account`), so nobody can use up what somebody else may want to carry out. An id made from a bill's number can be guessed, and whoever has some small right at an account must not be able to block that bill ([Spec 14](14-TOPICS.md) §3). An `account` takes it for what its members or helpers decided, and no other contract of the kit takes any. Where nobody has to sign, such as when anybody closes something that ran out, whoever enters the transaction is named as its signer. Their signature on the entry counts for that, so it costs nothing. A second try is refused (`once:done`), whoever signs it, with whichever statements and other change. The first four bytes of `once.id` are the minute until which it can be tried, or `ff ff ff ff` for ever. With a minute, `validUntilMs` is no later than that (`once:window`), and it lies no further ahead than a period (`once:too_far`).

| Per transition | At most | Per transition | At most |
| :--- | ---: | :--- | ---: |
| rows, takes | 32 each | asks (Spec 04 §2) | 16 |
| wants, signers, statements | 16 each | definitions | 8 |
| programs, admissions | 4 each | topics | 512 |
| a statement's payload | 4,096 bytes | freezes, holders | 8, 32 |

#### Signed statements
A statement is something principals signed outside the transaction: an agreement, a vote, a quote.

```ts
interface StatementCore { logId: Bytes32; domainId: string; typeId: Bytes32; signers: Bytes32[]; payload: Uint8Array }
interface SignedStatement { core: StatementCore; signatures: Uint8Array[] }
```
```text
typeId = SHA-256("chronolog-ledger/statement-type/v1" || encodeUtf8LenPrefixed(name))
digest = SHA-256("chronolog-ledger/statement/v1" || CBOR(StatementCore))      // signed by every signer
```

The entry carries statements and the intent names each by digest, so the transaction's signers commit to them. The kernel verifies log, domain and every signature. What a type means is up to the program that goes by it. A statement is not used up: a program that must count one only once writes that into its state.

One type has no signer: a **finding** (`chronolog-ledger/finding/v1`), which the ledger establishes itself on evidence that comes beside it (Spec 07 §3).

### 2.2 Whose word is needed, and the six stages

#### Nobody is passed over
Whoever something is taken from has a say, and the kernel derives who that is from the rows. A person says it by signing. A thing says it by its program's answer to an ask, and a take in its name comes from there and from nowhere else. An ask for a thing that isn't needed does no harm: its program can still refuse.

#### The six stages
`transition(state, intent, call, host)` (`crates/ledger/src/kernel.rs`) is the kernel. The first check that fails decides the code; it is reported with its stage, and the state stays as it was, but for what the entry paid. The kernel knows no module.

```text
Stage 0  Bytes
  no more than maxFuel, before anything is decoded                    bounds:exceeded
  the intent, the statements, what is shown and the evidence decode   codec:invalid_cbor
Stage 1  Form
  where work costs something (Spec 20 §2.5), it says how it pays        fee:not_taken | fee:not_offered | fee:not_by_author |
                                                                      fee:right_not_shown
  in a checkable ledger, nothing of its home that isn't so there, and
  the size of its step (Spec 07 §7)                                   import:not_checkable | bounds:not_checkable
  this ledger                                                         intent:wrong_domain
  under the only rules it names, if it names any (Spec 12 §6)         intent:other_rules
  validFromMs <= time <= validUntilMs                                 bounds:not_yet | bounds:over
  the time in once.id                                                 once:window | once:too_far
  counts, and what it counts                                          bounds:exceeded
  it shows no more of other logs than it says                         bounds:shown
  lists sorted and unique, a place for each signer's signature        intent:malformed_inputs
  rows unique, takes and wants above zero and below 2^128, each take
  from a row that is named and to something that can have it          row:malformed
  nobody frozen twice, and no holder named without need               freeze:malformed
  asks within their bounds, each thing once                           ask:malformed
  whose balance is named, and with whom the mark lies, signs or is
  asked                                                               intent:no_say
  it was not carried out before                                       once:done
  it is paid for, no dearer than its author signed, or whoever pays
  instead. From here on a refusal leaves the payment                  fee:not_agreed | fee:right_not_shown | fee:not_a_member |
                                                                      fee:above_most | fee:not_covered | fee:other_number
Stage 2  Signatures
  each signer signed the body or else the entry, and never both       auth:not_signed | auth:signed_twice | auth:invalid_signature
  each named statement: digest, ledger, shape, and every signature    statement:mismatch | statement:wrong_domain | statement:malformed
Stage 3  Reads
  each thing is there and has the program its asker agreed to         ask:absent | ask:other_program
  new programs and definitions                                        program:closed | program:invalid | resource:*
  rows that were laid are there; what is taken from or goes to a
  supply is of that asset                                             row:absent | supply:unknown_resource | supply:wrong_kind |
                                                                      supply:wrong_asset
  who says each take of the signers', and who issues what is made     row:not_signed | supply:fixed | supply:not_allowed
Stage 4  What the things answer (Spec 04)
  every program is known                                              ask:unknown_program
  each answers, says yes, and keeps to what its ask named             ask:no_answer | ask:no(<number>) | ask:beyond | supply:*
  a thing with which `once` lies takes it, by its answer              once:not_by_its_account
Stage 5  The deal: what the signers said and the things answered (§2.3)
  each take in order: its sayer owns the row and is not bound, or its
  terms allow it; enough is left                                      row:not_allowed | row:too_little
  everybody is paid what their rows and wants say                     row:underpaid
  nothing leaves whoever is frozen in it (Spec 13 §12)                freeze:holder_not_named | asset:frozen
  who freezes and releases is the asset's freezer                     freeze:not_freezable | freeze:not_allowed | freeze:not_frozen
  supplies                                                            supply:too_large
  each finding, by its evidence                                       finding:mismatch | finding:not_found
Stage 6  What is written: balances, rows, supplies, freezes, definitions, programs, what the things wrote, and the marks
```

* Every program of a transition is told the same. There are no calls and no writes, so there is no reentrancy.
* The kernel reads rows only through what was counted before. A row that was forgotten is a fault, and never a silent read. A fault is no refusal: nothing was decided.
* What it counts is reported on refusal too.
* **Whether a refusal is for good is reported with it** (`lasts`). It is, when it came in stages 0 to 3 and its reason can't change: the form, a signature, something done before, a time that is over. What may still change is a state that lacks something (`ask:absent`, `ask:other_program`, `row:absent`, `supply:unknown_resource`, `supply:wrong_asset`, `bounds:not_checkable`) or whoever pays (`fee:above_most`, `fee:not_covered`), and a time that hasn't come (`bounds:not_yet`, `once:too_far`). So may all that the programs answer and what lies in the rows. An entry that is refused for good is refused by every later state, however late it is, as long as the ledger has the same program and config (`refused_for_good` in Lean, for any programs). One that has paid is never reported so, since its payment rests on where it stands. So nobody who votes has to wait for it.

#### What a transition counts
Everything whose size the sender chooses costs replicas work, not only programs. So all of it has a price, in *units* of 500 instructions, and the binding's `maxFuel` bounds the sum (`crates/ledger/src/work.rs`, `formal/lean/ChronologLedger/Work.lean`):

| What | Price |
|---|---:|
| An entry, also one that cannot be read | 5,000 |
| Showing that its author is a member of the log (Spec 20 §2.5) | 20,000 |
| Each byte of the intent and the statements, and each byte of other logs that it says it shows (`shows`), once and then once more for each ask. Every signature brings 3,309 of them | 1 |
| Each byte of evidence | 3 |
| Each row, take, want and definition, each row that an ask reads, may pay or may lay, and each that an admission writes | 1,000 |
| Each ask, and each program added | 40,000 |
| Each unit that an ask names, used or not | 1 |
| Evidence that shows a step or a refusal of another ledger ([Spec 07](07-DISPUTES.md)) | 4,000,000 |

* **All of it is known from the bytes** (`fuel_counted`), before anything is looked up. So whoever orders knows it, and keeps the sum in bounds for each batch and each author. That decides when something gets in, and never what comes out. What costs too much by its bytes alone is not read, and what can't be read counts them and the entry. Nothing past stage 1 counts more than the binding allows (`fuel_bounded`).
* **A shown step always costs the same.** This ledger cannot count a transaction whose form it need not know, and must not believe another program's count.
* **How much memory it takes** is told from the bytes too (`size.rs`, `room`): 16 MiB, 8 bytes for each byte, those it shows too, and 256 KiB for each row it can reach.
* **What a unit is worth** is measured, not proved: `conformance/work.test.ts` runs the transitions of `bad-transactions.ts`, made to take as much as they can for what they count, through the metered module.
* The default is 10,000,000, and 4,000,000 at most for a checkable ledger.
* **What it shows of other logs, it names itself.** Those rows lie beside the payload, and every thing that is asked is given all of them. So the body says in `shows` how many bytes that is at most, measured as the program is given them (`shownSize`; `showsOf` tells it of what `showRows` gave). That counts, whether it shows so much or not (`shown_counted`), and what shows more is refused. Thus whoever orders, whoever runs it and whoever judges the step later count the same, though the first and the last don't have the rows from the author. `planId` leaves it out, like the signers and statements.

### 2.3 Rows, takes and supplies

A deal is a list of takes. All are carried out, or none. [Spec 17 §2](17-LAWS.md) says why it is built like this; the rules are these (`crates/ledger/src/rows.rs`, `formal/lean/ChronologLedger/Rows.lean`):

1. **Whose word it is.** A signer's, a thing's by its answer, or the asset's, by its issuer's word, for what is made of it (`row:not_signed`).
2. **Whether they may.** The owner may take from a row at any time, or once `until` has come if it is `bound`. Anybody else only as its terms say: `by`, `only`, from the day `from` on and before `until`. Only the owner attaches something to what they take. Whoever is named in `by` may also hand it back. A balance has no terms, so nobody but its owner takes from it (`row:not_allowed`).
3. **Enough is there** (`row:too_little`).
4. **Everybody is paid.** What is due to somebody for all their rows in this entry, and what their wants say, has to come to them from others in this entry, in the form they wrote down, or free where they wrote none (`row:underpaid`). The price is rounded up once for each row.
5. **What lands.** A take without terms adds to the receiver's balance. One with terms lays a new row, `rowId = SHA-256("chronolog-ledger/row/v1" || txId || uint32be(i))`, where *i* is the place of the signers' take, or 32 + 16 × ask + the how manyth row that thing lays. In it "whoever lays it" becomes their name and "so many days" becomes the day. A row with nothing left is gone, and never comes back.

**A supply is a row too:** what there isn't yet of an asset. A take from it makes some, a take to it destroys some. So making, destroying and paying are one mechanism under one check.

* A counted asset's supply row has 2^128 − 1 less what there is; that of a unit has 1 until the unit was made (`supply:wrong_kind` if `unit` doesn't fit the asset).
* Who may make some: §1.2.
* Afterwards `circulating = totalMinted − totalBurned`, below 2^128 and at most `maxSupply` (`supply:too_large`).

### 2.4 Where the earlier forms went

Value once lay in objects too, and each kind of thing had rules of its own. Every ability is still there:

| Before | Now |
|---|---|
| Resources inside objects, coins, change, consolidation | balances. A thing's value lies in its account |
| Withdrawals and payments into accounts | takes from and to balances |
| `resourceDeltas`, `BurnCap` | takes from and to a supply. Whoever has something may destroy it |
| Lists of units in an entry | each unit is an asset of its own |
| Objects, with owners, versions and programs over them; capabilities; redeemers; the roles of the log | [Spec 04 §9](04-PROGRAMS.md) |
| `SpendCap` | a row laid for whoever may spend, taken back at any time; or a right in an `account` |
| Its list of recipients | one row for each, or a right for each |
| Holds, offers and orders as contracts | rows with terms: `bound`, or a price in `of`, `least`, `per` |
| `supplyPolicy`, an asset's program | `mintedBy` and `maxSupply`; the issuer can be a thing, whose program decides |
| `consumed`, `units`, `requests`, `receipts` | marks. Which entry or time it was stands in the log, by `txId` |
| `commandId`, `requestKey`, a mark for each plan | `once` |
| `declaredBounds`, `authorityCutMs` | `validFromMs` and `validUntilMs`. The rest are limits of the ledger. A key that is lost or stolen is taken out of its `account` |
| `sources` in the config, ledgers whose word counts | whoever relies on a ledger names whom they believe in their own state |
| Release of effects by `chronolog/effects` | what a thing has written, in the final state |

---

## 3. Order

Transitions apply in the order in which Chronolog runs them and count once, by the finality that the domain declares ([Spec 02 §3](02-TEMPORAL-SEMANTICS.md), [Spec 10](10-MEMBER-CONSENSUS.md)). Two that name no common topic, or only add to one, can go side by side with the same outcome ([Spec 14](14-TOPICS.md)). The one time a transition compares with anything is the time that counts for its entry. It is never a field of the transaction, or an old date would bring back what has run out.

---

## 4. Economic Interpretation of Forks, Issuance & Authorized Migration

### 4.1 Preserving Unrestricted Forkability Without Corrupting External Claims

Chronolog's fork model (`docs/FORKS.md`) guarantees that any participant can fork any log (`branchId ≠ parentId`) with an authenticated fork origin and perform an unrestricted genesis rewrite. That property is vital for local-first sovereignty, software evolution, forensic auditing, and escape hatches—and **must remain unrestricted**.

However, **general-purpose forkability and preservation of externally redeemable economic claims are separate guarantees.** Reproducing a balance sheet on a child branch never automatically entitles holders of child balances to redeem collateral, fiat, goods, or bridge escrows controlled by the parent log's redemption authority.

---

### 4.2 Five Distinct Economic Identities

| Identity | Normative Definition | Where It Lives | Changes on Unrestricted Fork? |
| :--- | :--- | :--- | :--- |
| **1. `ResourceId`** | The hash of all that its definition says, its origin log and domain among it (§1.2) | `asset/<id>` (§1.3) | **No** for copied descriptors; **Yes** (`originLogId = branchId`) for newly minted child assets |
| **2. `ResourceRepresentation`** | The balances and rows that hold it, committed to by the state root (§1.3) | The state of `(logId, domainId)` | **Yes** — child branch holds a separate representation under `branchId` |
| **3. `IssuanceAuthority`** | The asset's issuer, a key or a thing, who makes some and signs `MigrationDirective`s | The definition, and the issuer's state | Controlled by the issuer's word, independent of third-party forks |
| **4. `RedemptionAuthority`** | Off-log custodian, legal issuer, parent settlement vault, or counterparty honoring `ResourceRepresentation` for external value | External policy, parent vault, or what a counterparty accepts | **Never** automatically transfers to a child fork |
| **5. `RecognizedSettlementHistory`** | Exact `(logId, domainId, genesisHash, domain declaration)` recognized by a `RedemptionAuthority` or verifier | The pins of whoever relies on it ([Spec 01 §3](01-COMPUTATION-AND-EVIDENCE.md)) | Remains pinned to `parentId` unless updated by an **Authorized Migration** |

Identities 1 and 2 are in code (§1.2, §1.3). Identities 3–5 are roles a verifier's policy names; they have no code type, and `MigrationDirective` (§4.3) is a design.

---

### 4.3 Four-Way Classification of Fork & Continuity Operations

| Operation | `branchId` vs `parentId` | Purpose | Effect on Parent `RedemptionAuthority` | Required Authorization |
| :--- | :--- | :--- | :--- | :--- |
| **1. Application Fork** | `branchId ≠ parentId` | Independent software/reducer evolution, feature branching, private customization | **None.** Child representations carry zero claim on parent redemption. | Anyone (unrestricted Chronolog fork) |
| **2. Audit Fork** | `branchId ≠ parentId` | Reproducing historical state, regulatory audit, dry-running upgrades or counterfactuals | **None.** Simulation / inspection only; non-redeemable. | Anyone (unrestricted Chronolog fork) |
| **3. Economic Fork** | `branchId ≠ parentId` | Deliberate community split creating independently valued successor assets | **None** on parent's `RedemptionAuthority`. Parent and child trade solely under voluntary counterparty recognition. | Anyone (economic value determined solely by voluntary recognition) |
| **4. Authorized Migration** | `branchId ≠ parentId` | Planned transition of canonical economic recognition to a successor log (e.g., cryptographic suite upgrade or domain consolidation) | **Transfers recognition** cleanly at the exact cut `cutoff`, carrying over consumed-claim tombstones, honored redemptions, and open obligations while terminating post-cutoff `parentId` recognition. | Authenticated **`MigrationDirective`** signed by `IssuanceAuthority` / `RedemptionAuthority` and accepted by whoever relies on it |

#### Working Schema for `MigrationDirective` & Consumed-Claim Continuity (`§4.4`)

An Authorized Migration needs more than a cut: if previously honored redemptions, marks, open escrows or effects were dropped at migration, historical claims could be replayed on the successor log or open obligations silently orphaned. Therefore `MigrationDirective` explicitly commits **consumed-claim and obligation continuity**:

```ts
// Design (Phase 1–2): no code type
interface MigrationDirective {
  resourceIds: Bytes32[];
  fromLogId: Bytes32;
  fromDomainId: string;
  cutoff: { throughMs: U64; stateRoot: Bytes32 }; // The final cut and the state there, where parent recognition freezes
  toLogId: Bytes32;
  toDomainId: string;
  toGenesisHash: Bytes32;                     // Must match a fork origin that commits the cutoff and the carried state below
  carriedState: {
    stateRoot: Bytes32;                       // The state root at the cutoff (§1.3): balances, rows, things,
                                              // marks, definitions, supplies
  };
  effectiveAtMs: U64;
  authoritySignatures: Array<{ principalId: Bytes32; mldsa65Sig: Bytes }>;
}
```

**Continuity Invariant:** A `RedemptionAuthority` accepts `MigrationDirective` ONLY if:
1. `toGenesisHash` initializes `toDomainId`'s genesis ledger topic state with `carriedState.stateRoot`, equal to `cutoff.stateRoot`;
2. No redemption marked under `carriedState.stateRoot` can be honored again on `toLogId`;
3. Rows and things at `cutoff` remain live and enforceable on `toLogId`;
4. Recognition of any transition on `fromLogId` strictly after `cutoff` is permanently terminated.

### 4.4 Normative Fork Non-Redemption Rule

> **Rule (Fork Non-Redemption):** An unrestricted Chronolog fork (`branchId ≠ parentId`) may reproduce any parent balance sheet for auditing, experimentation, or independent community continuation, but **never** automatically mints externally redeemable claims against `parentId`'s `RedemptionAuthority`. Every row shown of another log ([Spec 06](06-COMPOSITION-AND-MINIMAL-CORE.md)) comes under a source that names the log and the domain; a `RedemptionAuthority` compares them with its `RecognizedSettlementHistory` and accepts a different `branchId` **only** upon verifying an explicit `MigrationDirective` that simultaneously bounds recognition of `parentId` at `cutoff` and preserves consumed-claim, redemption, and obligation continuity in `toGenesisHash`.

---

## 5. What a wallet shows

There are no coins to select. What somebody has is their balances, the rows that are theirs, and what lies in things they are part of.

* **Free:** the balance. Final and not yet final are shown apart ([Spec 01](01-COMPUTATION-AND-EVIDENCE.md)).
* **Set aside, offered, pledged:** rows of theirs with terms, each with what it may leave for and until when.
* **Before somebody signs,** they see what the whole transaction does to them, worked out from the transaction and the rows it names (`packages/kit/src/review.ts`): what leaves them, what comes, what can still leave later and by whose word.
* `Wallet.send` runs the transaction on the state that is there before it enters it, so a refusal is known before anything is signed.

---

### What a program asks for

A program that has no key, such as one in a Chronolog OS, asks a person to pay: it leaves a request of the kind `ledger.pay` with the body `{ to, asset, amount }`, the ids as hex and the amount as a decimal number in a string (`packages/kit/src/requests.ts`; `packages/kit/python/chronolog_ledger.py` for Python).

- **The person signs the ledger's review of the transaction, not the program's words.** `payAsked` opens the approval window with it. A request that says anything else than one payment is refused whole, so nothing in it goes unseen.
- **It is paid once at most.** The transaction carries the request's own `once`, however often and on however many devices it is answered. Two equal requests have two ids and are two payments.
- **The program goes by the ledger, not by the answer.** It is shown the row of the mark and compares its `txId` with that of the transaction its request describes (`paidBy`, in Python `Ledger.paid`). A mark alone says only that *something* was carried out under that id: whoever answers could have used the id for another transaction.
- **No mark means "not paid so far".** Once the request's time is over nobody can pay it any more, and later the ledger forgets the mark (§1.3), so a program notes for itself what was paid.

## 6. What is proved, and about what

### 6.1 What the theorems speak of

Lean 4.36, no Mathlib. The model is the kernel's six stages with the same order of checks and the same refusals (`Kernel.lean`), written from this page. On scenarios, bad transactions, random ones and every run of the kit's tests it is compared with the Rust rules in outcome, stage, count and root, and in what each program was asked (`conformance/transition-parity.test.ts`, `kit-parity.test.ts`). The proofs are about that model, whatever a program answers: in Lean a program is a given function. "Proved" means Lean checked it without `sorry`. `CheckAxioms.lean` goes through everything in the library and fails if anything uses more than `propext`, `Classical.choice` and `Quot.sound`, or if a main theorem is gone. A theorem can also be true and say nothing, because nothing meets what it assumes. So `formal/lean/Checks` applies each main theorem to an example with real hashes that meets all it asks for.

What replicas and committees do together is modelled in TLA+ ([Spec 02](02-TEMPORAL-SEMANTICS.md), [Spec 09](09-LEAST-WORK.md), [Spec 10](10-MEMBER-CONSENSUS.md)).

### 6.2 What is not proved yet

* **The contracts**, but for the bases of those that pool or choose ([Spec 04 §7](04-PROGRAMS.md)).
* **That a finding is true** (`Findings.holds` is given in Lean, Spec 07).
* **The Rust rules themselves.** They are compared with the model, not proved equal to it.

### 6.3 What is proved

| | Lean |
|---|---|
| **Value.** What lies in accounts and rows after a run, with everything it destroyed, is what lay there before with everything it made; of a unit too | `state_conservation`, `run_conservation` |
| Accounts move by what the takes say, no other moves, and no payment is spent in the transition that makes it | `accounts_exact` |
| What the kernel lets through is a deal as the laws of rows speak of it | `deal_is_ok` |
| In a deal nothing is made; nobody gets less than their rows say, each row its own price; whoever is not named loses nothing; the owner can always leave, at once or from the day they wrote themselves; only the owner attaches terms; the order of takes makes no difference; pieces cost what the whole costs, and lanes are rows | `Rows.nothing_is_made`, `nobody_loses`, `each_row_is_paid`, `untouched`, `always_leave`, `only_owner_binds`, `no_order`, `never_both`, `price_covers`, `lanes_are_rows` |
| There is never more than `maxSupply` of an asset; what nobody may mint changes only downwards after its definition; a definition never changes | `never_too_much`, `fixed_in_run`, `definition_stays` |
| **Once.** No intention is carried out twice, marks stay | `carried_out_once`, `once_until`, `marks_stay` |
| **Leave.** Every signer signed the body or the entry and never both; every statement was signed by all it names. A mark lies only with a signer, or with a thing whose program took it | `signers_signed`, `author_unsigned`, `statements_signed`, `once_by_leave` |
| Everybody in whose name something is taken gave leave for that very take, by signing or by an answer that has it. A balance falls only by its owner's leave | `takes_by_leave`, `account_by_owner`, `balance_falls_by_leave` |
| **What was shown.** No more leaves somebody in a transaction than the approval window showed, and over any history no more than it showed in all they said yes to, each once, beside what they agreed to pay for entries of their own ([Spec 18](18-END-TO-END.md)) | `Review.no_more_leaves`, `just_what_was_shown`, `nothing_hidden`, `Window.never_more_than_shown` |
| Nothing is made of an asset but as its definition lets it be, and by its issuer's leave; nobody defines one in another's name; how much there is changes only by a take | `made_by_leave`, `defined_by_leave`, `issuer_decides_supply`, `supply_moved` |
| **Freezing.** What a frozen account has doesn't get less, and what is taken from any row of theirs that isn't bound comes back to them free; only the asset's freezer freezes and releases; an asset whose id says that nobody can freeze it is never frozen for anybody | `frozen_keeps`, `frozen_stays`, `frozen_by_freezer`, `frozen_is_marked`, `canFreeze_marked` |
| **Things.** What counted as a thing's word is what the program it has answered to a question about this very transition. There is one exception (`WayOut`): once that program is convicted under the thing's laws, what the way out answered that these laws name ([17](17-LAWS.md) §6). What it has written, and which program it has, changes by that word alone. What it goes over to was let in under the laws it is under from then on, which the entry names, and no thing gets rid of its laws ([17](17-LAWS.md) §8) | `answered_by_its_program`, `state_by_its_word`, `goes_over_to_what_was_let_in`, `laws_stay` |
| **Bounds.** Nothing counts more than its bound, nor past stage 1 more than the ledger allows | `fuel_counted`, `fuel_bounded`, `bound_holds` |
| **States.** Every genesis that is accepted gives a state that meets what the theorems over runs ask for, and each transition keeps that; a refusal changes nothing; a transition is for one ledger | `start_sound`, `good_run`, `refused_unchanged`, `transition_stays_home` |
| **The tree.** What a witness shows is what the state holds; an edit through one gives the root the whole state would get; one root, one state; a private state is the public one with a blind over each part | `StateTree.*` ([Spec 05](05-AUTHENTICATED-STATE-AND-WITNESSES.md)) |

Assumed, not proved:

* **Hashes.** That the rows one transition can lay have ids of their own, that no two assets there are have one (`NoCollision`), and that no two different strings hashed for the states in question have one hash. No theorem assumes that a hash has no collisions at all: every hash has some. The tree writes an empty part as 32 zero bytes, and assumes that nothing hashed there gives those.
* **Signatures.** The verifier is a parameter, so a theorem says that a signature verified, not that it cannot be forged.
* **Time.** `once_until` assumes that the time that counts never goes back.
* **What is shown of another ledger.** Chronolog checks the signers and the way to each row before the program runs. The theorems here take what it hands over as given.
* **Whether a witness is large enough.** Whoever makes one records what a run reads. That this is enough for the one who checks is compared, not proved. If it were not, a true step would be answered with `missing`, and never a false one accepted.

---

## 7. Other pages

* **[00](00-CHRONOLOG-REFACTORS.md):** encoding, the registry of hashes, what is Chronolog's.
* **[02](02-TEMPORAL-SEMANTICS.md), [10](10-MEMBER-CONSENSUS.md), [14](14-TOPICS.md):** order, finality, and what can go side by side.
* **[04](04-PROGRAMS.md), [17](17-LAWS.md):** programs, what they see, and what is proved about them.
* **[05](05-AUTHENTICATED-STATE-AND-WITNESSES.md):** how the state is stored and shown.
* **[06](06-COMPOSITION-AND-MINIMAL-CORE.md), [07](07-DISPUTES.md):** rows of other ledgers, vaults, and checking another ledger's steps.
* **[13](13-people.md):** persons, devices, payments, freezing.
