# People, their devices, and the transaction they sign

Status: design for review, 23 December 2026. Nothing here is built. It belongs in the first release, together with the module of [11-BATCH-PROGRAMS.md](11-BATCH-PROGRAMS.md).

It rests on Spec 03 (what is owned, and the kernel), Spec 05 (the tables), Spec 07 (vaults) and Spec 12 (changing the program). It replaces the kit's `person` and `office` contracts, the roles of the log, the list of revoked keys and `authorityCutMs`. Section 16 lists what changes in the other pages.

> **[Spec 14](14-TOPICS.md) changes this page:** each person is a topic with all their currencies and devices in it, everything stands under hashes instead of numbers, and the plain payment names the asset and the payee in full, and every entry names the one before it from the same device. A price needs windows that close and no longer an agreed order. Where the two differ, Spec 14 holds. Its §8 lists the places here.

## 1. The idea

- **A person is an id, and the ledger knows which devices speak for it.** The id is the hash of their first key and stays the same for good. Money, objects and permissions belong to the id, never to a device.
- **Only the person changes their devices**, with the helpers they chose. Whoever runs the log has no say in it.
- **A transaction names persons, and each signature names a device.** So the same request from the phone and from the laptop is the same request.
- **One signature is enough for an ordinary payment.** Nobody signs a fact around it. The everyday payment has a form of its own, 128 fixed bytes, which a machine can check and prove quickly (§6.6).
- **Whoever wants work done can be made to pay for it**, also when the work ends in a refusal.

**Words.** A *change device* is one with the right to change devices. A *slow change* waits; the waiting time is the person's own. The *payer* pays the fee and signs the whole transaction. *Now* is the time of the batch in an ordered domain, and the entry's own date where the order of the authors counts.

`H(tag, a, b …)` is SHA-256 over the UTF-8 bytes of the tag and then the parts, as they are. CBOR is the ledger's strict CBOR. An id has 32 bytes, an amount 32 bytes with the highest first. Numbers in the fixed records of §2 and §6.6 stand with the lowest byte first, as in the tree. All lists that are called sorted are sorted by bytes or by number, and nothing is in them twice.

**An agreed order** is one that somebody closes with their signature, and whose batches have times that never go back. **One key is enough for that**: an owner's device, Namlu or another service, or a committee. Nothing on this page counts signatures or asks how many there are, and no rule needs a committee where one key would do. What differs is only whom one trusts. A single orderer who lies can leave entries out and date batches as they like, within what Spec 12 §4 says, so they could shorten a waiting time or open a new day early. They can never sign for a person, change a person's devices or move money. The opposite is the *order of the authors*, where everybody dates their own entries (§3). A host that only closes what the authors have dated, as on an ordinary page, does not make an agreed order. A ledger for money there lets the host or an owner's device order its domain, and one key does that too.

## 2. The tables

Six tables join the twelve, and `accounts` becomes a list. The six are empty at the genesis, but for the numbers of what the genesis defines and holds.

| Table | What it is | Key | Row, greatest size | Who can change a row | Can its keys be guessed? |
|---|---|---|---:|---|---|
| `people` | map | person id | CBOR, 1,367 | the person, their helpers, or whoever finishes a change that is due | yes, by whoever knows the person |
| `devices` | **list** | device number, from 0 | record, 64 | the device by paying, the person by changing it | yes, they are counted |
| `accounts` | **list** | account number, from 0 | record, 64 | anyone can pay in | yes, they are counted |
| `numbers` | map | owner ‖ resource id | CBOR, 54 | the freezer, for the reason in it | yes, by whoever knows both |
| `assets` | **list** | asset number, from 0 | record, 64 | nobody, once there | yes, they are counted |
| `charges0`, `charges1` | map | hash of an entry, or the one byte `00` | CBOR, 78 and 9 | nobody once there, but they are dropped (§8.5) | only by whoever has the entry |

The path in a list has at most 32 levels, because nobody can crowd a place that is given out in order. **No number is ever given out twice.** A list ends at 2^32 − 1.

**Who gets which number.** A number is the length of its list. They are given out in the order of the transactions, and within one:

- **accounts**: first, in `pay`, the one that fees go to, if it has to be opened. Then, at the commit, the others in the order of `proofs.accounts` (§6.3), which is sorted by owner and then by asset. The order of the outputs plays no part;
- **assets** in the order of `definitions` in the body; **devices** in the order of `add`;
- in a genesis, assets and accounts in the order in which it lists them.

**A refusal in stage two gives back every number that stage two gave out**, since the length of the list is part of what it undoes. What `pay` opened stays.

### 2.1 `people`

```text
{ devices:   [ { change: bool, number: u32 } ],        1 to 16, sorted by number
  helpers:   [ { who: Id, weight: 1..65535 } ],        0 to 16, sorted by who, never the person
  threshold: u32,                                      0 if there are no helpers, else 1 to the sum of the weights
  waitMs:    0..34,560,000,000,                        at most 400 days
  secret:    null | Id,                                which secret is the current one (§10)
  pending:   null | { digest: Id, remove: [ u32 ], readyAtMs: u64 } }
```

- **No row** means: this person has one device, the first key, with all rights and no limit. They have no helpers. That holds for every id, so nobody has to register.
- **Some way to change must remain.** At least one entry in `devices` has `change: true`, or `threshold` is above 0. This holds after every change.
- `pending` holds the digest of the waiting change and not its content. The content is in the entry that proposed it. `remove` is there because §4.4 needs it.

### 2.2 `devices`

A device has a **card**, which seldom changes, and a **record**, which changes with every payment. The state holds the record. The card travels with each signature.

| Bytes of the card, 128 | What they hold |
|---|---|
| 0–31 | the person's id |
| 32–47, 48–63 | the daily key: `p`, then the root of its key tree (Spec 08). All 32 are zero if there is none |
| 64–95 | the principal id of the device's ML-DSA-65 key |
| 96–99, 100–111 | the first limit: asset number, and amount for a day |
| 112–115, 116–127 | the second limit |

| Bytes of the record, 64 | What they hold |
|---|---|
| 0–31 | the card's hash: BLAKE3 `keyed_hash` of its 128 bytes. The key is the hash of the text `chronolog-ledger/device/v1`, as the tree makes its keys |
| 32–43 | used today of the first limit |
| 44–45 | next daily key number, 0 to 1,024 |
| 46–47 | which of the 16 numbers before it are used: the lowest bit is the one just before |
| 48–59 | used today of the second limit |
| 60–62 | the day that `used` counts for |
| 63 | the rights: the sum of 1 pay, 2 grant, 4 act, 8 change; and 16 if the device has limits |

- **Limits:** without the 16 there is no limit, and the bytes for limits in the card are zero. With it, the card names 0 to 2 assets, the lower number first. A place that names none has the asset number 2^32 − 1 and the amount 0. No limit at all can thus not be mistaken for a limit of nothing. This page writes `limits: []` for a device with the 16 that names no asset: it spends nothing.
- Where a transaction gives a device its card (§4.1), it names card and rights: `{ card: bytes[128], rights: 1..31 }`.
- A new device gets the next free number, which is the length of the list. The record of a device that was removed is 64 zero bytes, for good.
- At 2^32 − 1 numbers the list is full, and a new one is refused (`person:no_more_devices`). Everybody who has a device goes on.
- **The rules check that a card is well formed:** a device with limits may not `grant`, since a permission could be larger than its limit. a daily key needs `pay`. An asset that the limits do not name cannot be spent by this device at all.
- A record that is not zero belongs to a device that counts now. So a payment reads one record and not the row in `people`.
- The person's own devices keep each other's cards (§10). A lost card of a removed device is no loss, since removing needs only the number.

### 2.3 Accounts and assets have numbers

| Bytes of the record of an account, 64 | What they hold |
|---|---|
| 0–31 | the owner: a person's id, or that of an object's account |
| 32–47 | the balance |
| 48–51 | the asset's number |
| 52–55 | the minute since when it is frozen, 0 if it is not (§12) |
| 56–63 | zeros. The place is kept for a list with running totals (Chronolog's `PROOFS_BY_DESIGN.md` §3.4) |

- **`numbers`** leads from owner and asset to the account: `{ number: u32, reason: null | Id }`. `reason` belongs to a freeze.
- **An asset gets its number when it is defined**, and keeps it for good, since no definition ever goes. Two rows are written then, and never again:
  - in `definitions`, `{ definition, number }`, 600 bytes at most. It leads from the id to the number;
  - in `assets`, the record with this number: the resource id in bytes 0–31, then zeros. It leads from the number to the id. The rules need it for the fee (§6.6, §7.1). When the list is full, a definition is refused (`resource:too_many`).

  `assets` is always as long as `definitions` has rows. Both change only at the commit, in the same order, and a refusal in stage two undoes both.
- **An account opens by itself** with the first thing paid into it, or when it is frozen before that. It never closes, also not at 0.
- **An account's number stays with its owner and its asset for good.** The owner is a person or an object and never a device, so new devices change nothing. No act moves a number to somebody else. So nobody who is paid by number can be another than the one who was meant (§6.6).
- **What circulates of an asset stays below 2^128.** A mint beyond that is refused (`resource:too_many`). So no balance can grow too large for its 16 bytes, and no payment can fail on the side of whoever gets it.
- **Opening an account can cost something of its own**, `opening` in the config (§8.2). The number is never given back, so without it whoever pays one unit each to made-up ids fills the list and everybody's disk.
- When the numbers run out (`account:no_more_numbers`), all accounts that exist go on. **Money for somebody without an account then goes out as an object** of theirs, so that no exit and no refund gets stuck. For a contract that is no difference, since it sees a payment into an account as a new object of that person anyway. The kit's payouts do this by themselves.
- Everywhere but in §6.6 a transaction names owner and resource id, as today, and contracts see no numbers. The numbers come beside the body, as a help to find the record (§6.3).

### 2.4 The rights

| Right | Needed by a signer who |
|---|---|
| `pay` | withdraws from their account; consumes an object of their own that holds resources and nothing else (no data, no capability); uses a permission they hold to spend or withdraw; pays a fee above 0 |
| `grant` | makes a capability in their name, revokes one, or hands on an object that carries one; defines, mints or burns as an issuer |
| `act` | consumes an object of their own that has data, such as a deed or a membership; signs a transaction in which any contract runs; signs a statement; uses a permission to act; publishes a program; signs as a helper; or signs without any of the other needs. `stop` and `renew` need no right |
| `change` | is a device making or proposing a change (§4) |

- **Why `act` wherever a contract runs:** a contract sees that a person signed and not what for. A phone that may only pay could otherwise add its signature to a payment and release somebody's deposit with it.
- **Why data needs `act`:** a limit counts resources only, so a deed would cost a stolen phone nothing to give away.
- A signer needs each right that applies. A missing one is `person:not_allowed`.
- A contract sees persons (`tx.signers`). It never sees devices, and a person counts once.
- **The daily key can only `pay`.** If the signer needs any other right, the main key signs. So everything that gives or takes power has an ML-DSA-65 signature.

## 3. The first key

`personId = principalId(firstKey) = H("chronolog/principal/v1", public key)`.

A signature can say that it is the first key's (`kind: "first"`, §6.2). It counts only if **both** hold: the key's hash is the person's id, and `people` has no row for the person.

**How a removed first key stays powerless:**

1. The first change of a person writes the row (§4.2). From then on `kind: "first"` is refused for them (`person:not_a_device`), whatever the row says. The first key goes on counting only if the person gave it a card like any other device.
2. **No rule takes a row out of `people`.** The table has no delete: its writes are "put", in all implementations. A row always has a device or helpers (§2.1), so there is no empty person to clean up.
3. "There is no row" has to be shown. A row that a witness or a device lacks is `missing`, which is never an outcome (Spec 05 §6). Nobody can pass a hidden row off as none.
4. Taking over the state under a new program checks and proves that it keeps all rows of `people` and `devices` (Spec 12 §5), empty records and the length of the list included.
5. A row is made in one way only: by the first key, while there is none. An object's account (`objectPrincipal`) has no key, so it can never have one.
6. Emptying a table (§8.5) exists for the two charge tables only.

**This promise, and all others about a removed device, are made for an agreed order.** Where the order of the authors counts, everybody dates their own entries. Then a removed key can date one before its removal, as far back as the domain takes late entries, and it counts. **A ledger for money needs an agreed order.** The runtime refuses a price without one (§8.2), and without a price it warns whoever binds such a ledger (`LEDGER_WITHOUT_ORDER`), and says it to everybody who opens it.

**One gap no rule here can close: another ledger.** There the person has no row, so their first key still is that person. A device therefore uses a fresh first key for each ledger. If somebody uses one key in several, the client writes their row in each, and removes a lost device in each. It says so where a person looks at their devices. This matters most for vaults: a vault that closes pays at home to the id that had the money away. So whoever holds something away has their row written at home too, before the first deposit.

## 4. Changing a person

### 4.1 The acts

A body has at most one act in the field `people` (§6.1):

```text
{ kind: "change",  person, change }       takes effect at once
{ kind: "propose", person, change }       starts to wait
{ kind: "stop",    person, digest }
{ kind: "finish",  person, change }
{ kind: "renew",   device: u32, card, rights }

change = { add: [ { card, rights } ], remove: [ u32 ], recovery: null | { helpers, threshold, waitMs }, secret: null | Id }
digest = H("chronolog-ledger/change/v1", person, CBOR(change))
```

`add` has at most 16 cards, in the order in which they get numbers. `remove` is sorted, at most 16. `null` leaves things as they are. A change with nothing in it is refused.

**A body with an act does nothing else.** All its lists but `requiredSigners` and `earlierIds` are empty, it brings no statement, import or evidence, and no contract runs. So no payment can hide behind a change, and there is no question of order between the two.

**Carrying out a change** takes the numbers in `remove` off the list and empties their records, gives each card a number and a new record, and replaces helpers and `secret` where they are given. Every card has to name this person. More than 16 devices is `person:too_many`, and no way left to change is `person:no_way_back`.

### 4.2 Who may do what, and when it holds

| Act | Who signs | From when |
|---|---|---|
| The first change, while there is no row | the first key | At once, whatever it says. It is the only device, so there is nobody to ask |
| Add devices that may **not** change others, within the signer's own rights (below) | one change device | At once |
| Remove devices that may **not** change others | one change device | At once. No waiting, no helpers |
| A change device removes itself | itself | At once, if a way to change remains |
| Set `secret` | one change device | At once |
| **Everything else**: add or remove another change device; change helpers, threshold or waiting time; give more than the signer has | one change device **and** helpers who reach the threshold | At once |
| The same | one change device, **or** helpers who reach the threshold | Slowly: `propose`, then `finish` |
| `stop` | one device of the person, whatever its rights, with its main key (but see §4.4) | At once |
| `finish` | nobody but the payer, who can be anybody | When `pending.readyAtMs` has come |
| `renew` | the device itself, with its main key | At once |

- **Within the signer's own rights:** its rights are among the signer's. If the signing device has limits, each card it adds has `limits: []`. Otherwise a stolen phone with a limit of 100 could add 15 more with 100 each.
- **Helpers** are persons. Each signs as themselves, in `requiredSigners`, with a device that may `act`. The weights of those who signed are added up, and not all who are named have to sign (§6.5).
- **Two devices that agree are not enough to act at once.** A person signs a transaction once, with one device. A thief with one change device would add a second and agree with themselves.
- **No administrator, issuer or voter of the log can change a person**, stop a change or speed it up. There is no act for it.

### 4.3 A slow change

1. `propose` puts the digest, the list `remove` and `readyAtMs = now + waitMs` in the row, with the `waitMs` that holds now. The change has to be possible at this moment, or it is refused.
2. **One change waits at a time.** A new proposal takes the place of the one that waits, with the whole waiting time again, also if it is the same change.
3. `finish` brings the change once more. Its digest must be the one in the row (`person:other_change`), and the time must have come (`person:too_soon`). Any person can send it, so a recovery does not depend on the lost device.
4. Something may have been changed at once in between. Then `finish` works on the person as they are now: a number in `remove` that is gone already is passed over. If the result breaks a rule of §2.1 the finish is refused, and the change goes on waiting until somebody stops or replaces it.
5. **A change at once by a change device together with helpers who reach the threshold drops the waiting one**, whatever it says. So when the owner and the helpers put a thief out, the thief's proposal goes too. A change at once that one device makes alone leaves the waiting one as it is, or a thief could drop a recovery by adding a device.

**A client shows a waiting change on every device of the person, unasked**, with who gains and who loses, and offers `stop` there. The waiting time protects only somebody who hears of it.

**All of this needs an agreed order** (§3). Where the order of the authors counts, a device that was removed can date an entry before its removal, and a proposal can be dated earlier than it was made, so the wait gets shorter by as much as the domain takes late entries.

### 4.4 Stopping

Every device can stop a slow change, also one that may only pay. `stop` names the digest, so it never hits another change that came in between.

**The one exception: a device without the right to change cannot stop a change that removes this very device** (`person:not_yours_to_stop`). Without it a thief with a stolen pay-only phone could stop every recovery for good, once the owner has lost their change devices. A change device can stop any change, also its own removal.

### 4.5 Renewing a device

`renew` replaces a device's own card: a new daily key after the old one's numbers are used up, or lower limits. Main key, person and the rights stay. Limits may only fall: each new one names an asset that the old card named, with no higher amount; a device that had none may get any. The record keeps its number and its day, and what was used of each asset stays used. So nobody gets a second day's limit by renewing.

**The key numbers start at 0 only with a new daily key.** If bytes 32–63 of the new card are those of the old one, `next` and the marks stay as they are. Otherwise the numbers of one key would be used a second time, and after more than 8 signatures with one number others could begin to forge. For the same reason a client makes each daily key for one device number in one ledger, and never goes back to an earlier one.

### 4.6 What a thief can do

| The thief has | They can | They cannot | What ends it |
|---|---|---|---|
| A device that may only `pay` | spend its limit each day; stop changes that do not remove it | shut the owner out, sign for a contract, give a permission, add a device | A change device removes it at once. Or the helpers do, after the waiting time |
| The same without a limit | spend everything the person has in accounts and own objects | the same | the same. **A client gives new devices a limit unless the person says otherwise** |
| A change device | spend within its rights; remove the devices that may not change others, add such devices within its rights; propose and stop | get helpers or other change devices removed without the waiting time | Another change device and the helpers, at once. **Without helpers the two can stop each other for good** |
| One helper | sign one weight | anything alone, if the threshold is higher | the owner replaces the helper |
| Helpers who reach the threshold | propose a take-over | hurry it past a change device | A change device stops it. If the owner only has devices that may not change others, and the change removes them all, nobody can |

So a client asks each person to have two change devices, such as a phone and a printed key, and at least one helper.

## 5. The daily limit

A limit is an amount of one asset for one day and one device. The rules keep it. It holds for whatever this device signs.

**What counts.** For each asset, for a signer whose device has limits:

```text
out  =  withdrawals from the person's accounts
      + what the person's own consumed objects held
      + what is taken by permissions the person uses as their holder
      − what goes back to the person: outputs of this transaction to their accounts, or owned by them alone
        without a capability and not allocated to an input
```

- If the sum is below 0 it counts as 0. Then the fee is added, if the person is the payer: nothing that comes back makes up for it. Of units that are not interchangeable, each counts 1.
- `used + out` may not be over the limit (`person:over_limit`). An asset with `out > 0` that the card does not name is refused with the same code.
- **Each asset has a limit of its own.** Nothing is converted, because the ledger knows no exchange rates. A device can have limits in two assets. Whoever wants it to spend a third gives it a permission (a `SpendCap`) for that, or changes the limits.
- Where there is a price (§8), one of the two should be the asset fees are paid in. Without it the device can sign, but not as the payer.
- **Fees count, also for a refused transaction.** Otherwise a stolen device could empty the account through refusals.
- What a contract pays out because this device signed does not count. That needs `act`. **The promise "at most its limit a day" is made for devices that have `pay` alone.**

**The day** is `floor(now / 86,400,000)`, a day in UTC, for everybody alike. A person's time zone would be one more thing somebody could change. If the day is later than the one in the record, `used` starts at 0. If it is earlier, which can happen where the order of the authors counts, it counts toward the day in the record. So a day never opens twice. Around midnight a thief can spend two days' limits in a row, and a client says so.

## 6. The transaction

### 6.1 The body

`IntentBody` (Spec 03) changes as follows. The fields not named stay as they are.

| Field | |
|---|---|
| `authorityCutMs` | gone |
| `rules` | new. `H("chronolog-ledger/rules/v1", module hash, SHA-256(config bytes))`. A price stands in the config, so it is part of what is signed |
| `atMs` | new. `null` in an ordered domain, where the batch's time counts. The entry's date where the order of the authors counts, since no fact brings one |
| `commandId` | 32 bytes, may no longer be `null` |
| `earlierIds` | new. 0 to 4 other command ids under which the same request may have been made before (§10), sorted |
| `people` | new. `null`, or one act (§4.1) |
| `freezes` | new. 0 to 8 acts of freezing or releasing (§12), sorted by owner and asset |
| `requiredSigners` | 0 to 16 **persons**, sorted. A body without a signer has an input, as today, or is a `finish`, or has `freezes`. In a body with an act on a person: 0 to 17 persons who **may** sign (§6.5) |

`txId = H("chronolog-ledger/tx/v3", CBOR(body))`. `planId` is made as today, with the new fields in it. So is `requestKey`, but for a body with an act (§6.5). None of the three says which device signed. If a body names no signer, its `requestKey` belongs to nobody, and only the plan's receipt makes sure that it happens once. So a client never takes such a key as a sign that something was paid.

A `StatementCore` loses `authorityCutMs`, and its `signers` are persons. A capability loses `expiresAtAuthorityCutMs` and `minAuthorityCutMs`; its other time bounds stay.

### 6.2 A signature

```text
{ kind: "first", key: bytes[1952], signature: bytes[3309] }
{ kind: "main",  card, device: u32, key: bytes[1952], signature: bytes[3309] }
{ kind: "daily", card, device: u32, number: 0..1023, salt: bytes[8], signature: bytes[3280] }
```

**The message** is 32 bytes. It names the person and the device, so a key that serves two people signs for one of them only. `device` is 4 bytes, and `ff ff ff ff` for the first key.

| Signature for | Message |
|---|---|
| the body | `H("chronolog-ledger/tx-sig/v2", person, device, txId)` |
| a statement | `H("chronolog-ledger/statement-sig/v1", person, device, digest)` |
| the whole transaction, by the payer | `H("chronolog-ledger/payer/v1", person, device, entry)`, and with a daily key `H("chronolog-ledger/payer-daily/v1", person, device, entry, salt)` |

`card` is its 128 bytes. The salt is random. A daily signature depends on only 180 bits of its message, and somebody who has a say in the content could otherwise look beforehand for two contents that agree in them.

**A signature is right** if:

- `first`: §3 holds, and the ML-DSA-65 signature is right;
- `main`: the card names the person and the hash of `key`, the record with this number starts with the card's hash, and the ML-DSA-65 signature is right;
- `daily`: the same for card and record; the signature opens to the root in the card; and `number` is unused, so not below `next − 16`, and not marked. After it the number is marked. FORS is as in Spec 08: 15 trees of height 12, 1,024 numbers a key, the 15 values each with its path from below, then the path to the root. The rules check it themselves in about 215 compressions, and the host is not asked.

Numbers may arrive out of order within 16. For something new a device always takes the next number, also if the one before was shown in a transaction that never happened. **If it signs the same payment again, it takes the same number again**, up to 8 times: then at most one of them can ever be carried out, and a number is still safe (Spec 08 §3). A statement is never signed with the daily key.

### 6.3 The whole

```text
Payload     = { evidence: [ bytes ], transaction: bytes }                       at most 16 pieces of evidence
Transaction = { body,
                payer:  { person: Id, evidence: Id, seen, signature },
                proofs: { accounts: [ { number: null | u32, owner: Id, resourceId: Id } ],
                          imports: [ LedgerImport ], signatures: [ null | signature ], statements: [ SignedStatement ] } }
seen        = null | { recovery: u32, height: u64, digest: Id }
```

- **`entry = H("chronolog-ledger/entry/v1", CBOR(Transaction with payer.signature = null))`.** It is the entry's id in the log. The payer's own signature is not in it, so nobody gets a second id for the same entry by changing that.
- `payer.evidence` is `SHA-256(CBOR(evidence))`. So the payer signs the evidence as well, and `transaction` alone still is what a step commits to. Whoever judges a step takes the hash as it stands and needs no evidence. A checkable ledger takes no findings, so there the list is empty and the hash is that of the empty list (`finding:not_checkable`). Thus evidence that does not fit can never make a step mean two things.
- `seen` is the last batch the payer's device had seen (Spec 09 §2). `null` where there are no batches.
- The separate list of keys is gone: each signature brings its key.
- **`accounts` says where to find each account**, sorted by owner and asset, each once, at most 128. It has every account that the body names: those paid out of and into, those in `freezes`, and with a price the payer's and the one that fees go to. If one is missing, the form is wrong (`account:malformed`). It may have more, such as the account of an object's holder (§12.3). The body still names at most 64 accounts, as in Spec 03, so there is room for the two of the fee and for 62 holders.
  - With a number, the rules read that record and check that it has this owner and this asset (`account:other_number`). `numbers` is not read, except for an account in `freezes`, whose reason is written there.
  - With `null`, they look in `numbers`, and open the account if there is none and something is paid into it or it is frozen. Whoever writes `null` pays for an opening, whether it was needed or not.
  - The payer signs the entry, so no carrier can change a number. The body does not have them, so nobody else has to sign anew if one changes.
- `signatures` has one place for each of `requiredSigners`, in that order.

**One signature where one is enough.** If the payer is one of `requiredSigners`, their place in `signatures` is `null`, and their signature on the whole counts for the body too. It must be `null` then, so there is one way to write it. In any other place `null` is refused, but for a body with an act on a person (§6.5). This gives nothing away:

- `entry` covers the body with its `requiredSigners`, so the payer has signed that they are a signer, and what they agree to;
- the messages have different tags. Nobody can take this signature out and present it as one for the body, for a statement, or under another payer;
- the device needs the rights for both, the fee and the body.

**The payer need not be one of `requiredSigners`.** Then they only pay. They need `pay`, and only if the fee is above 0; contracts do not see them, and the plan is the same whoever pays. So a shop can pay its customers' fees without its signature counting as a yes in some contract. The others sign the body first, and the payer signs last.

**Nobody is charged for something they did not sign**, since only `payer.person` is ever charged, and their signature covers everything in the entry.

### 6.4 `admit`: how the program says what is valid

No carrier signs an entry. The program says from the bytes alone what makes it one. This is a message beside `bound`:

```text
admit  { config, place, payload }
 → entry { id, by, request, atMs, fromMs, untilMs, seen, fuel, signatures }    or    refused { code }
```

- `id` is `entry`, `by` the payer's id, `request` the 32 bytes of `requestKey`. `run` and `judge` get them as `fact.id` and `fact.request`, and `fact.author` is left out. `fuel` is what `bound` says.
- `signatures` has at most one item, the payer's `{ key, message, signature }`. A daily signature is checked by the module, and the list is then empty.
- **An entry is valid if `admit` takes it and that one signature is right.** Every member comes to the same from the same bytes. Whether the key belongs to a device of the person depends on the state, so that is part of the outcome.
- `admit` refuses: a payload that does not decode or breaks a limit on its parts; another log or domain (`intent:wrong_domain`); evidence that does not fit its hash; `null` in a place where it may not be; an `atMs` that does not fit the domain's order.
- **The other signatures are judged in the second stage** (§7), at the payer's cost. If a wrong one made the entry invalid, somebody could have 16 signatures checked for nothing.

An accepted entry does not say who passed it on, and nobody can tell. That is right: carrying is a service and gives no power.

Private domains keep their sealed envelope, which has a carrier. The payload in it is the same, and the carrier's signature plays no part in the rules.

### 6.5 An act names all who may sign

With five helpers of whom three are enough, nobody knows beforehand which three will. So **in a body with an act on a person, `requiredSigners` names all who may sign, and `null` for anybody but the payer means "did not sign"**. The payer's `null` still means that they signed the whole, and nobody can mistake it, since the entry says who the payer is.

- Each signs the same body, wherever they are and in any order. A device gathers the signatures, and the payer signs last. The weights of the helpers who signed are added, and of nobody else.
- If the person's own place is `null` and they are not the payer, no device of theirs has signed. Then only the helpers count, and only `propose` is possible.
- The person and 16 helpers make 17 names, one more than elsewhere.
- **The plan is the same whoever joins**, since it leaves out the signers. So the act happens once.
- **A `change` that names anybody beside the person needs helpers who reach the threshold**, also if one device could make it alone. Otherwise somebody could take the helpers' signatures out and pay for the rest: the change would go through as that of one device, the waiting change of a thief would stay (§4.3), and the plan would be used up. A change that one device makes alone, a `stop` and a `renew` name only the person.
- So if somebody takes signatures out, the act is refused at their own cost and the plan stays free, or it is still exactly the act that the others signed for.
- `finish` needs nobody's signature but the payer's, and its `requiredSigners` is empty. In every other act somebody named has to have signed (`person:not_agreed`).

**Nothing else takes a name for a signature.** `requiredSigners` is read in these places, and none is reached by such a body with a name that did not sign:

| Who reads it | In a body with an act |
|---|---|
| Contracts, as `tx.signers` | None runs. The list they get is that of the persons who signed, and in all other bodies that is everybody named |
| Owners, holders, grantors, revokers, issuers (Spec 03, stage 3) | All those lists are empty |
| `requestKey` | **Would have been wrong.** Somebody could name a stranger who never signed and use up a `commandId` under that stranger's name, so that their payment looks as if it had been made. So an act has a key of its own: `H("chronolog-ledger/act-request/v1", log id, framed(domain id), person, the kind as framed text, commandId)`. For `renew`, `person` is the one in the card |
| The limit of a device, the size, the count | They go by the signatures that are there, which the form tells |
| A client that shows who signed, or asks "is my signature needed?" | It has to look at `signatures`, not at the names |

### 6.6 The plain payment

One person pays another in one asset, signed with the daily key. That is nearly all that happens in a ledger, so it has a fixed form. It is small, and quick to prove in a batch (Chronolog's `PROOFS_BY_DESIGN.md` §3.5). The 2.4 ms for each payment that Spec 08 §5 measured are for a simpler one: there the key stands in the account, and there are no devices, daily limits, fees or `commandId`. What these add is not measured yet (§18).

```text
transaction = 01 ‖ payment (128) ‖ card (128) ‖ signature (3,280)          3,537 bytes, no more and no less
```

| Bytes of the payment | What they hold |
|---|---|
| 0–3 | the payer's account number |
| 4–7 | the payee's account number |
| 8–11 | the asset's number |
| 12–15 | the number of the payer's device |
| 16–31 | the amount, above 0 |
| 32–35 | the daily key number, 0 to 1,023 |
| 36–39 | the last minute (since 1970) in which it may be carried out, above 0 |
| 40–43 | the number of the account that fees go to. 2^32 − 1 if there is no price |
| 44–47 | a random salt (§6.2) |
| 48–63 | the first 16 bytes of the payee's id |
| 64–95 | a memo or a claim: 32 bytes that the rules do not read. As a rule the hash of what is paid for |
| 96–127 | `commandId`, or 32 zeros |

It stands in `Payload.transaction`, like any other, and `evidence` is the empty list, since nothing in the payment names it (`payment:malformed` otherwise).

**What is signed** is `id`, the BLAKE3 `keyed_hash` of the 128 bytes, which is two steps. Its key is `H("chronolog-ledger/plain/v1", log id, framed(domain id), rules)`. FORS signs `id`. It is also the entry's id. `admit` (§6.4) answers for a plain payment:

- `id` as here, `by` the person in the card, `untilMs = (minute + 1) × 60,000 − 1`, `atMs`, `fromMs` and `seen` `null`, and no signature for the host to check, since the module checks FORS itself;
- `request` is the `requestKey`, or 32 zeros if there is no `commandId`.

Under other rules the same bytes have another id and the signature is wrong, so they are no entry. The device then signs the payment again, with the same key number.

- **Ledger, rules and fee are in that key.** Log and domain are in it, so nothing can be repeated on another ledger. `rules` is in it, and with it the config and its price. The count of a plain payment depends on one thing only, whether it has a `commandId` (§9.2). So the payer has agreed to the fee.
- **The salt has one use:** whoever has a say in the content, such as a payee who names the claim, cannot prepare two payments that one signature fits, because they don't know the salt beforehand. **It hides nothing**, since four bytes are guessed in seconds. If the id of a payment in a private ledger is shown outside, a `commandId` made with the secret (§10) keeps its content from being guessed, or a claim that has a random part.
- **No transaction can be read in both forms.** The general form is a CBOR map, whose first byte is never `01`. In CBOR `01` is a whole number that ends there. Nor does a signature for one serve the other: the messages are made with different hashes, tags and keys. That the BLAKE3 id of a plain payment never equals the SHA-256 id of an entry in the general form is assumed, as it is of each hash by itself, and the theorems name it.

**It is carried out if all of this holds, and otherwise refused for free, with nothing written.** There is one stage and no charge that remains. **The order counts, from top to bottom and within a row from left to right**, so that everybody refuses with the same code.

| | Check | Refused with |
|---|---|---|
| 1 | The form, already in `admit`: the length; the ledger has an agreed order; amount and last minute above 0; key number at most 1,023; payer's and payee's account not the same; 2^32 − 1 at 40–43 exactly if there is no price; no evidence | `payment:malformed` |
| 2 | Its count is within the ledger's `maxFuel` | `bounds:exceeded` |
| 3 | `now < (minute + 1) × 60,000`. The window of §8.5 does not apply, since there is no charge | `bounds:invalid_window` |
| 4 | The device's record has the card's hash; the number is not used (§6.2); the right `pay`; the signature opens to the root in the card | `person:not_a_device`, `person:key_number`, `person:not_allowed`, `auth:invalid_signature` |
| 5 | The payer's account exists; it belongs to the person in the card and is in this asset | `account:not_open`, `account:other_number` |
| 6 | The payee's account exists; it is in this asset, and its owner begins with the 16 bytes named | `account:not_open`, `payment:other_payee` |
| 7 | With a price: the record in `assets` with the number at 8–11 has the id of the asset that fees are paid in; the account at 40–43 exists, belongs to `to` and is in this asset | `payment:other_fee` |
| 8 | The payer's account is not frozen; it has amount and fee together; the device's limit allows both together | `asset:frozen`, `account:insufficient`, `person:over_limit` |
| 9 | With a `commandId`: `requests` does not have it | `intent:command_id_conflict` |

- Amount and fee are added exactly, without cutting anything off, since a fee can be larger than 16 bytes. A sum of 2^128 or more is more than any account has, so it is `account:insufficient`.
- The account that fees go to may be the payer's or the payee's own. Then amount and fee are booked one after the other on the same record. The payer needs both together all the same.
- **Why row 7 reads `assets`:** the record of an account has only the asset's number, and the config names the asset by its id. Without that look somebody could open an account for `to` in a worthless asset of their own, and pay their fees in that. It is the same record for all payments of a ledger, so a proof over many shows it once and openly.
- In an asset other than the one of the fees, one pays with the general form.

Then the balances, the device's record and the fee change, and with a `commandId` a row is written in `requests`. **Nothing goes into `receipts` or the charge tables.** The key number is used up, and that is what stops a repeat.

**Nothing happens twice:**

| What is repeated | What stops it |
|---|---|
| The same bytes | the key number |
| The same payment, signed anew by the same device, for new rules or a later minute | it takes the same key number again, so only one can be carried out |
| The same request from another device, in either form | `commandId`, made as in §10. The key in `requests` is the usual `requestKey`, with the payer as the only signer, so a plain payment and a general one find each other |

**The kit sets a `commandId` unless the caller says that nobody will repeat this payment or ask for it later.** Without one, the state has no trace of a single payment but its key number, and once 16 newer ones are used nobody can tell from the state whether it was carried out or passed over. With zeros it saves a row and the search in a map. If the secret has changed since a request was first made, the device uses the general form, which has room for `earlierIds`.

**A device signs a plain payment only with numbers from the settled state**, never from its view of what is still pending. In a batch that is given up, numbers can be given out in another way the next time.

**Whom it reaches, and what the payer sees.** The person picks a payee by name or id, never by number. The device looks up the account, and shows who is paid, how much of which asset, the fee, and until when. **It makes the 16 bytes from the id that the person picked, and not from the record it found.** So a wrong number is refused, whoever got it wrong, and even a device that breaks the rule above pays no stranger. It could at most move another asset of its own person's. Sixteen bytes are enough: to find another key whose id begins with the same ones takes about 2^128 tries, and with a quantum computer about 2^64 steps one after another. The attacker also needs a device that breaks the rule above, and a batch that is given up at the right moment. Two ids of one's own that begin alike are easier to find, but gain nothing.

Everything else goes in the general form: several payees or assets, somebody else paying the fee, a payee without an account, objects, contracts, permissions, a signature by the main key, a ledger without an agreed order. So does a payment that somebody asks for by a request at home (§8.6), and `Carried` does not take a plain one.

## 7. Two stages

Every transaction in the general form runs in two stages. (A plain payment has one, §6.6.) **Stage one is `pay`. Stage two is today's transition, on the state that `pay` left.** A refusal in stage two undoes stage two and nothing else.

### 7.1 `pay`

In this order, and within a row in the order of the codes. Each of these refusals is **free**: nothing is written.

| | Check | Refused with |
|---|---|---|
| 1 | Size and form, as `admit` | as there |
| 2 | `rules` is the hash of this module and config | `intent:other_rules` |
| 3 | What it counts is within the ledger's `maxFuel` | `bounds:exceeded` |
| 4 | Time: from `validFromMs` to `validUntilMs`. With a price, also the window of §8.5 | `bounds:invalid_window`, `fee:window` |
| 5 | The numbers in `accounts` fit. On a checkable ledger: the whole size of Spec 07 §7.2, and no import or finding that it does not take | `account:other_number`, `bounds:not_checkable`, `import:not_checkable`, `finding:not_checkable` |
| 6 | With a price: this entry was not charged before | `fee:already_charged` |
| 7 | The payer's device and signature (§6.2), and the right to pay if the fee is above 0 | `person:not_a_device`, `person:key_number`, `person:not_allowed`, `auth:invalid_signature` |
| 8 | The payer's account is in the asset that fees are paid in: `assets` has its id under the number in the account's record. It has the fee, is not frozen (§12), and their device's limit allows it | `fee:not_paid`, `asset:frozen`, `person:over_limit` |

With a price, `pay` then takes the fee from the payer's account, puts it into the account that the config names, counts it toward the device's limit, marks a daily key number, and writes the charge (§8.5).

**With a price of 0, `pay` writes nothing.** A refusal then leaves the root as it was and is no step. A daily key number is marked if the transaction is accepted.

### 7.2 The rest

Spec 03's stages as they are, but for this:

1. A receipt for the plan (`intent:duplicate_already_committed`), or one in `requests` for `commandId` **or any of `earlierIds`** (`intent:command_id_conflict`). The key is always `requestKey` with that id, so the signers are in it, never the bare id.
2. The other signatures of the body that are there, in order, and then the statements'. For each its person, device and rights. The payer's signature was checked in `pay`. If they are a signer too, their device must also have the rights that the body needs (§2.4).
3. An act on a person (§4), if there is one. Then the transaction ends here.
4. Everything else as today. Owners, holders, grantors and issuers are persons who signed.
5. After conservation: each limited device's `out` (§5), with the payer's fee already in `used`.
6. The commit also writes the devices' records, and a row in `requests` for `commandId` and for each of `earlierIds`. **A record that an act on a person has emptied or made anew stays as the act left it**, or a device that pays and removes itself would get its old record back. `renew` starts from the record as `pay` left it, so the fee stays counted.

**Predicates see the balances after the fee.** The fee is in no list that a contract sees: it is not a withdrawal of the transaction, and the account it goes to does not show it as money coming in. So no contract can mistake a fee for a payment.

An accepted transaction has its receipt under the plan, as today, and with a price also its charge.

## 8. The price

### 8.1 Why

Where anybody can make keys for nothing, a limit for each author limits nobody, and a flood crowds out everyone else. So an open ledger charges for the work a transaction asks for.

### 8.2 In the config

```text
price: null | { amount, opening, asset, to, windowMs: 60,000..34,560,000,000 }
asset: Id   | ["resource", issuer, salt, freezer]
freezer: null | Id | ["creator"] | ["account", i]
issuer, to: Id | ["creator"] | ["account", i]
```

- **`null` is a price of 0.** An `amount` of 0 is refused as a config, so there is one way to say it.
- `amount` is what 1,000,000 units cost, in the smallest part of the asset. `opening` is what each account costs that may have to be opened. It may be 0.
- `asset` is any interchangeable resource of this ledger: its own unit as a rule. The names are those of a genesis (Spec 05 §4), so that a binding can be the same in every log. A resource is named by issuer, salt and freezer (§12.1) and not by its place in the genesis, because its id follows from those three and the log, and `run` is not given the genesis. If no such resource is defined, nobody can pay and nothing gets in; `trial` shows that before anybody binds it.
- `to` is an account like any other. The money is not destroyed, and whoever may spend from there can hand it out. It can be the account of a treasury.
- **Who sets it:** whoever can change the config, with its waiting time (Spec 12 §4). Everybody sees a new price coming. It is in `rules`, so nothing signed for the old price runs under the new one.
- A price needs an agreed order. Where the order of the authors counts, everybody dates their own entries, and an old entry could be charged again after its charge is gone. The runtime refuses such a binding (`PRICE_NEEDS_ORDER`).

### 8.3 What is charged

`fee = ceil(amount × declared / 1,000,000) + opening × n`, where `n` counts the entries in `accounts` whose number is `null`. `declared` is the transaction's count by Spec 03 §2.2: everything that its bytes and form tell, and for its predicates the limits it names and not the steps they take. It is what `bound` says of a valid entry. So the fee is known before anything is judged, and the device shows it before the person signs. **No highest fee is named:** `rules` fixes the price, and the payer signs every byte the fee is computed from, the evidence through its hash. Nobody can make it dearer. A product over 2^256 − 1 is refused (`fee:not_paid`).

### 8.4 Who pays, and what is free

| | Fee |
|---|---|
| Accepted | charged |
| Refused in stage two: a wrong signature of another person, a consumed object, a contract that says no, a repeated request | charged, since the work was done |
| Refused in `pay`: outside its time, other rules, a wrong account number, too large to check, an import the rules don't take, too little money, an account frozen in the fee's asset, a payer's device that was removed | free |
| No room left in the batch | neither. The entry waits for the next one (Spec 11 §5) |
| `late`: kept out for longer than the domain's window | free. It never reaches the rules. The person signs again, with the same `commandId` |
| A wrong signature of the payer, or bytes that are no transaction | free. It is no entry |
| `program:work_limit` | free. It means that a price in the table is wrong, which is not the sender's fault |

**What limits the free ones?** They cost nobody money, so they have to be cheap, and they have to stop early:

1. **Each link has a limit**, before any signature is checked: bytes and entries a second from one connection, and a number of failures after which the connection is closed. The cost falls on the neighbour who passed it on, not on the payer it names.
2. **In this order**, the cheap things first: size, form, log and domain, `rules`, expiry, whether the id is known, `bound`. All of that takes no signature check and no look at the state.
3. **A look at the member's own settled state**: is the record there with this card, is the number unused, is the money there, was it charged? This is `pay` without the signature, as the query `ledger/admit/1`. An entry that fails is not passed on.
4. Only then the signature, once for each entry. The result is kept by `entry` and the hash of the signature.

Whoever orders does 3 again on the state before the batch and leaves out what fails. Where several members order, forced inclusion (Spec 10) can demand an entry only if `pay` would take it on the state of the batch it is demanded from, which every member judges alike. So nobody is made to carry somebody's refusals.

What gets past all this comes from an account with money. A payer can still send many entries at once of which the account can pay only the first. So the orderer adds up a payer's fees within a batch and leaves out the rest.

### 8.5 The charge, and how long it stays

`pay` writes a row in one of two tables, under the key `entry`: `{ fee, txId }`. While it is there, the same entry is refused for nothing. So **an entry is charged once**. The row stays when stage two refuses, and also when it accepts.

**A charge is needed only while the entry could still run.** So with a price:

- `validUntilMs` may not be `null`, and `now ≤ validUntilMs ≤ now + windowMs`. Otherwise `fee:window`.
- The row goes into `charges0` or `charges1`: the one with the number `floor(validUntilMs / windowMs) mod 2`.
- The row under the key `00` in each table is a `u64`: the latest `validUntilMs` of any entry in it.
- **When `pay` writes into a table whose `00` row is before `now`, it empties the table first.** Everything in it has run out. Then it writes the charge, and in `00` the later of the two times.

So the ledger cleans up by itself, in the same step that adds a row, and nobody has to be asked or paid to do it. Emptying is one write: the table's digest becomes that of an empty one, whatever was in it. **Only a table with something in it is emptied**, that is one with a `00` row: emptying an empty one would write its place again, and under a new state key that gives another root. The tree does it in private states as well, and what a judge needs for it is 144 bytes, however many rows there were. With an unchanged `windowMs` each table is emptied every second window, so the state never holds more charges than two windows brought.

**Why no entry is charged twice**, also when `windowMs` changes and changes back: the config is in `rules`, and `rules` in the entry, so one entry always looks into the same table. That table is emptied only when now is later than every `validUntilMs` in it, and from then on the time window refuses the entry. Time never goes back, since a price needs an agreed order. Under another program or config the entry is refused by `rules`. And taking over the state keeps both charge tables (Spec 12 §5), or going from program A to B and back to A would charge twice.

No other table can be emptied.

*To be proved:* no entry is charged twice, in any run, also across changes of the config.

### 8.6 Private ledgers and vaults

- **A private ledger** knows its members, and its price is `null` as a rule. The carrier of the envelope is a member, and the bound for each author works.
- **A ledger that vaults check** can have a price or not. Without one, nothing changes in Spec 07.
- **With a price, a charged refusal is a step like any other.** It has an input, a root before and a root after, and a post has to list it. `Step` shows it as it shows an accepted one. The clock counts it.
- **`Refused` then means: refused for free.** That is, `pay` refuses the transaction on that state. If `pay` takes it and stage two refuses, the finding does not hold, for the ledger should have charged and listed it. **So nobody can answer a request with "we left it out because it would have been refused".** If it was carried out or charged already, the state shows that: `fee:already_charged`, which is a true `Refused`.
- **A request with a time limit.** `Carried` today takes only transactions without one, and with a price there has to be one. So `Carried` tells `untilMs`, and the request holds only if it is `null`, or at least `includeMs + 2 × closeMs` after the request. Otherwise the signers could wait until it runs out, and then truthfully show a refusal: they post nothing for `closeMs`, which is when closing can begin, and then a state from after the entry ran out, which would open the vault again. With the second `closeMs` the vault can be closed for good first. Whoever asked has to begin closing as soon as they may. A vault is opened only for a ledger whose `windowMs` is at least that long and a day for the asker.
- **The payer of a requested transaction signs with the main key.** With a daily key their own later payments could push its number out of the 16, and the refusal would be true.
- Money for the fee is the payer's business. An exit whose payer has too little is refused truthfully.

## 9. Size and count

### 9.1 The size of a step (Spec 07 §7.2)

| | Bytes |
|---|---:|
| `C`, the way to the tables: 18 instead of 12 | 2,956 (was 2,020) |
| A person's row, `9,030 + 1,367` | 10,397 |
| A device: `1,227` for a path in a list of 32 levels, `122` for the key of its place, `64` for the record. All three are on the safe side | 1,413 |
| An account by its number, or an asset by its number | 1,413 |
| An account with `null`, or not in `accounts` at all: its row in `numbers`, `9,030 + 54`, and its record | 10,497 |
| The definition of an asset, `9,030 + 600` | 9,630 |
| With a price, in the general form: two accounts, the record of the fee's asset in `assets`, the charge, and the time under `00` | 22,386 |
| With a price, for a plain payment: one account and the same record in `assets` | 2,826 |

`C` is computed from the names, as in Spec 05: 1,421 for the witness, 927 for the keys, 608 for a second secret each. A test computes it.

**Which rows count follows from the form alone**, so it is known before anything is read:

- the payer and each person whose signature is there, for the body or a statement: with `main` or `daily` their device, with `first` their row in `people`. Each once;
- for an act: the person's row, and the rows and devices of those who sign; a device for each number in `remove` and each card in `add`; for `renew` that device;
- for each entry in `freezes`: the asset's definition, and the account with its row in `numbers`, whether its number is given or not;
- `requests` for `commandId` and each of `earlierIds`;
- for a plain payment: the device, the two accounts, `requests` if it has a `commandId`, and with a price the account the fee goes to and the asset's record;
- each account in `proofs.accounts`, with or without its number;
- for each asset that is defined: its record in `assets`, beside its definition;
- with a price, in the general form: the five rows above. An account that the transaction names anyway counts once.

**One kind of row does not follow from the form:** for each consumed object, the account of its holder (§12.3) in each asset in it that can be frozen. The object alone tells which those are, since the id of an asset has the bit (§12.1), and no definition is needed for it. So it is a row of the second kind in Spec 07 §7.2, and is added with the object's others, input by input and resource by resource. The object is fixed by its version, so still nobody but the author decides whether a request fits. One object with 16 such assets adds 167,952 bytes, but only 22,608 if `accounts` has the numbers. So a client always puts them in.

| Step | Size, about |
|---|---:|
| **A plain payment, with a `commandId`** | **19,900** |
| The same without one | 10,700 |
| Either with a price | 2,800 more |
| A payment in the general form, daily key | 39,800 |
| The same with the main key | 41,800 |
| The same by a person with no row | 50,600 |
| Any of the general ones with a price | 22,400 more, or 21,000 where the asset is the same |
| Any of them, for each account without a number | 9,100 more |
| 32 payments to new people in one transaction, with a price | 408,000 |
| The largest act: 16 cards added, 16 devices removed, new helpers, 17 signers with a first key each, four earlier ids, a price | 414,000 |
| Eight freezes by a treasury, agreed by 16 statements, with a price | 393,000 at most |
| Home's committee handed over by 58 (Spec 07: 400,142), with the new form and a price | 429,000 |
| **The bound** | **524,288** |

These are calculated, not measured, apart from the 400,142.

**The worst case is not an act but statements.** 16 statements can have 16 signers each. That would be 272 signatures and 1.5 MB, which does not fit into the bound, nor into the 1 MiB of a part. Each signature by a new person takes about 6,900 bytes with its device, or 15,700 with a first key. So a checkable ledger takes about 74 of the one, or 33 of the other, in one step. More is refused by its form (`bounds:not_checkable`), and only its author decides that.

### 9.2 The count (Spec 03 §2.2)

| New price | Units |
|---|---:|
| Each byte of `transaction`. It covers cards, keys and signatures, and checking a daily one | 1 |
| Each device or person whose row is read or written, each of `earlierIds`, each entry in `freezes` | 1,000 |
| Each entry in `accounts`, with its number | 1,000 |
| The same with `null` | 3,000 |
| `pay` with a price, beside its two accounts | 3,000 |
| A plain payment, by these prices: always | 11,537 with a `commandId`, 10,537 without |

A payment in the general form counts about 20,000. The largest act counts about 160,000, and 512 KiB full of signatures about 600,000. All of it is far below 4,000,000. The whole count is known from the bytes, so `bound` answers for `pay` as for the rest.

## 10. The person's secret, and doing things once

A request that is made twice must happen once: a click repeated, or the same bill paid from the phone and from the window. `requests` sees to that if both have the same `commandId`. In a public ledger it can be made from words, such as a bill's number. **In a private ledger that would tell everybody who can guess the words whether the bill was paid.** So there it is made with a secret:

```text
commandId = HMAC-SHA-256(secret, "chronolog-ledger/command/v1" ‖ log id ‖ framed(domain id) ‖ request id)
```

The request id is the app's: at most 1,024 bytes that name the thing wanted. For a request that never has to be repeated by another device, `commandId` is 32 random bytes.

**Where the secret comes from.** It is 32 random bytes, made by the device that makes the person's first row, or that first needs one. It is never derived from a device's key, or it would go with the device. It is **one secret for the person, the same in all logs**, and the same one that proves without a name who somebody is (Chronolog's `PROOFS_BY_DESIGN.md` §3.2). Each use derives its own from it. `people.secret` holds BLAKE3 `derive_key("chronolog-ledger/secret/v1", secret ‖ log id)`. So a device can tell whether it has the current one, and nobody can see from the rows of two ledgers that they are of one person. The rules never see the secret.

**How a device gets it.** Chronolog's group of the account seals content to all devices of a person. The person's secrets are kept there, all of them in order, and with them the cards of the devices and the content of proposed changes. A device that is added is taken into that group and gets everything in it. Nobody else does, no helper and no administrator. *The ledger needs of Chronolog that this group follows the list in `people`: it takes in who is added and puts out who is removed.*

**When a device is removed** the change names a new secret in `secret`. The device that signs it makes the secret and seals it to those that stay. Every other log where the person has a commitment to it gets a new one too. The removed one keeps the old secret. With it, it can test guesses about what was requested before, which it could do anyway, and about nothing after. Helpers who recover a person cannot make a secret for them, and leave `null`; the first new change device then sets one.

**Nothing is paid twice across a change of secret.** A device that repeats a request puts the id under the current secret into `commandId`, and the ids under the secrets before it into `earlierIds`. The rules refuse it if any of them stands in `requests`, and otherwise write all of them:

| What happens | Outcome |
|---|---|
| The phone paid under secret 1. The laptop repeats under secret 2, with the id under 1 as an earlier one | refused: `requests` has the id under 1 |
| The laptop pays under secret 2 with the earlier id. The phone, which has not heard of secret 2, repeats under 1 | refused: the laptop's payment wrote the id under 1 too |
| Both at the same time | whichever is ordered first stands, and the other is refused |

- Four earlier ids are enough for the four secrets before the current one. If there have been more since the request was first made, the device looks up the older ids in the settled state before it signs (`request` in `ledger/read/1`). A transaction signed with a secret so old has run out by then, because of the next point.
- A client therefore gives every transaction of a private ledger a `validUntilMs`, a day ahead at most.
- `requestKey` contains the signers. A request that is repeated names the same signers.
- **"It is in `requests`" does not yet mean "it was paid".** A stolen device knows the secret and signs as the same person. It can put the ids of coming bills into the `earlierIds` of a tiny payment, and they stay used after it is removed. So before a client says "paid", it looks at the transaction that the row names (`txId`) and compares what it did with what was wanted. If it is another one, the client says so and takes a new request id.
- **If all devices are lost, the secrets are lost with them.** Then a new device cannot tell by an id whether an old request was carried out. It shows the person what was paid, from their account's history, and asks before it repeats anything from before.

## 11. What replaces roles, offices and the rest

| Today | Where it is used | Afterwards |
|---|---|---|
| `roles` in the config, `ctxHasCap`, `tx.hasRole`, `caps` in the context | the contract `office`; tests | Nothing about the log's authority stands in the ledger. A contract asks for a path to the role instead (below) |
| `office`: "three of the current treasurers", whoever they are | the page's worker, tests, Namlu's plans for issuing | A `treasury`. Its members are persons, with weights and a threshold, and it changes them itself and keeps its address. **Or its members follow a role**, shown by a path (below) |
| An issuer who is a role | minting by several | `issuer` is the treasury's account |
| `checkable.holders` | Spec 07: home judges who held a role away | Gone. The rules of the other ledger name no roles, so home needs none |
| `revokedPrincipals` | the log's administrator takes a key out of use | `people`: the person removes the device |
| `authorityCutMs` in intent, config and statements | ties a transaction to a state of the log's authority | `rules` in the body, for module and config. For devices the row at the transaction's place |
| Capability bounds by the cut | a permission that ends when the authority changes | Its other time bounds, its period, or revoking it |
| `sources` | whose word counts in imports | Stays, once, in the config |
| Contract `person` | a shared account with devices and helpers | `people` |

**Members who follow a role of a log.** A ledger holds *points* of other logs, and a transaction brings a path to a row under one. So a contract can ask for: "this person holds the role R in that log, under a point no older than T". A treasury can name such a role in place of members: then whoever holds it counts, with the threshold as before. The log can be the ledger's own, which is a log like any other here. The text on points, which the ecosystem session is writing, says how a point gets into a ledger, whose word it rests on and what a contract sees. This page needs of it that:

- the path stands in `transaction` and not in the evidence, so that the payer signs it, a step commits to it, and its bytes are counted;
- the row leads to the person's id in *this* ledger, since that is all a contract sees of a signer;
- nobody counts twice, whatever roles and paths are brought for them;
- the contract names T. **A role that was taken away still counts until the points from before are older than T.** Today it ends at once. A small T asks for a new point more often.

**An account for two.** A couple's account is a treasury with both as members and a threshold of 1. Paying through its contract needs `act`, which a phone may lack. So the treasury gives each of them a permission (`SpendCap`) for its account, without a limit. Using it needs only `pay`, no contract runs, and the daily key is enough. The limit of the phone still holds, since what is taken by a permission counts (§5). Only the treasury can give or take back such a permission, or change its members, and for that one of them signs with a device that may `act`.

**What nobody can do any more, on purpose:** the owner of a log can no longer keep somebody from their money. Whoever wants to be able to stop payments in an asset says so in the asset itself, where every holder sees it (§12).

**What a treasury with named members does differently from an office:** leaving a role does not end somebody's say. The members have to put them out. A client that shows roles and treasuries side by side points out who is in one and no longer in the other.

## 12. Freezing, chosen by each asset

### 12.1 Who may

A `ResourceDescriptor` gets the field **`freezer: null | Id`**. It is set when the asset is defined and never changes, as nothing in a definition does. In a genesis it can be a name, such as `["account", i]`.

- **`null` means that nobody can ever freeze this asset**: not the issuer, not the log's owner, not the voters by an act in the ledger. A new program could, as it could do anything, and it is announced beforehand (Spec 12 §4).
- Otherwise the id named there may freeze and release accounts **in this asset only**. As a rule it is the account of a treasury, so that several people have to agree, and those can change while the id stays. If it is a person whose devices and helpers are all lost, what is frozen stays frozen.
- **The id of an asset says whether it can be frozen.** Today the id is a hash over log, domain, issuer and salt alone. Now the freezer is in it as well, and the last bit of the id tells the rest:

```text
h          = H("chronolog-ledger/resource/v2", log, framed(domain), issuer, salt, CBOR(freezer))
resourceId = h with the lowest bit of its last byte set to 1 if there is a freezer, and to 0 if there is none
```

  A definition is refused unless its id is this one (`resource:invalid_descriptor`), as today. So the bit cannot lie: an id with a wrong bit can never be defined, and nobody can hold any of it. In a genesis `freezer` may not be a `resource`, like `issuer`, and is filled in before the ids of the resources are made. `start` makes those ids by this same formula, and takes none from anybody.
- **A contract sees it too**, for any id it has: `canBeFrozen(id)` is a new term of the contracts' language, from 32 bytes to true or false, for one step. It reads no row and costs nothing in the size of a step. It works for assets the transaction does not name, and for those of other ledgers with these rules. It tells whether, not who: that is in the definition. And "no" means "if this asset exists, nobody can freeze it". It does not mean that the asset exists. For a stake that is enough, since nobody can pay in an asset that is not defined.
- **A client shows it with the asset**, before somebody takes it for the first time: "can be frozen by …". `ledger/read/1` has it in the definition.
- Freezing is all it allows. The freezer cannot take, move or burn what is frozen.

### 12.2 The acts

```text
freezes: [ { owner: Id, resourceId: Id, freeze: bool, reason: Id } ]        0 to 8, sorted, each account once
```

- **Freezing and releasing are acts of their own.** A body with `freezes` has only signers, references, statements, imports, redeemers, limits and ids beside it: no inputs, outputs, withdrawals, uses, mints, definitions, programs or act on a person (`freeze:mixed`). So a freeze never comes as a side effect.
- **Who agrees:** if the freezer is a person, they sign, with a device that may `grant`. If it is an object's account, the object is among the references, and its contract accepts. It is asked once for each entry, with the new target `Freeze: i`, and it sees the list as `tx.freezes`. The kit's treasury treats it like a withdrawal: the threshold must agree, by signatures or by statements over the plan. There is no permission that hands this right on.
- `reason` is the hash of a text. The text says why, on what ground, and where to object. The ledger does not read it, and the freezer owes it to the person. In a private ledger, and wherever a guess at the reason would hurt somebody, the text begins with 32 random bytes.
- Freezing what is frozen already replaces time and reason. Releasing what is not frozen is refused (`freeze:not_frozen`). An asset without a freezer: `freeze:not_freezable`. Somebody else than the freezer: `freeze:not_allowed`.
- It holds for everything ordered after it. The minute goes into the account's record and the reason into its row in `numbers` (§2.3). An account that does not exist yet is opened by it.
- Every act is in the log with its reason's hash. In a public ledger everybody can count them.

### 12.3 What a frozen holder can still do

**One rule: in no transaction may what a frozen holder has of this asset become less** (`asset:frozen`). For units that are not interchangeable: each unit they had is still theirs after it.

**Who holds what.** What is in an account is held by the id it belongs to. What is in an object is held by its **holder**:

- if a person owns the object, that person;
- if a contract guards it, the id of the object's own account (`objectPrincipal`). That id is what one freezes to stop an object;
- if it can never be changed (`immutable`), nobody.

The rule compares, for each frozen holder and asset, all that is held before the transaction and after it: account and objects together. Each side asks anew who the holder is. So a frozen object cannot hand itself to a person with all that is in it: it keeps its id, but afterwards the person is the holder, and the object's id has less.

If an object belongs to a person already, a freeze on the object's id does not touch what is in the object; one freezes the person. But the object's *account* stays frozen under that id, whoever owns the object, until the id is released.

| | While frozen in asset A |
|---|---|
| Receive A | Yes, from anybody, also a refund or what a contract owes them. It stays there |
| Send or burn A | No, on balance. If they pay 10 and get 10 from somebody else in the same transaction, they have no less. That gives nobody a way out: the money that moved on is the other person's |
| Move A between their own account and their own objects | Yes. A cannot get out that way, and other assets in the same object are not caught with it |
| Someone uses a permission on their money | No. The money is the frozen holder's. The permission stays and works again after the release. Its periods go on |
| They use a permission on somebody else's money | Yes. That is not their money. The freezer can freeze that account too |
| Put A into a contract | No |
| A contract that holds A since before | Goes on. The money is the contract's until it pays. It can be paid to others, also with the frozen person's signature. Who wants to stop that freezes the object |
| Pay a fee in A | No, or a freeze would leak through the account that fees go to. `pay` refuses, for free. **Somebody else can be the payer** (§6.3), so the person can still change their devices, sign, and use other assets |
| Everything else: other assets, objects, devices, helpers, signing | Yes |

- **An id is frozen and not a human being.** Somebody with a second id has a second account, and what left before the freeze is gone.
- If the asset that fees are paid in has a freezer, that freezer can keep people from writing at all, unless somebody pays for them. A client that sets up a price says so.
- The daily limit is not touched by a freeze.

### 12.4 Vaults

Home's asset and the asset that stands for it away are two assets, each with a `freezer` of its own or none. A freeze in one does nothing in the other.

| | |
|---|---|
| Somebody frozen **at home** | Can bring in nothing new. An exit is paid into their frozen account: they receive it and cannot send it on. The vault's debt is settled |
| **The vault itself** frozen at home | It pays nobody until it is released. It can still take a new tip, begin closing and end it, since it has no less by that |
| Somebody frozen **away** | Cannot burn their claim, so cannot leave, and cannot be paid out by a request |
| The vault closes for good while somebody is frozen away | It pays them at home, to the same id. Nobody could release them any more, since that ledger has ended for the vault. Whether they can move it then is up to home's asset |

**What it does to the promises of Spec 07:**

- **A freeze is a transaction like any other.** It is a step, it needs the freezer's signature or contract, and a post lists it. So the signers of the other ledger cannot invent one.
- **`Refused` is then a true answer to somebody's request:** the state has their account frozen, and `pay` or the transition refuses. Without a price, the finding holds. With a price, a frozen exit is refused in stage two, so it is charged and is a step (§8.6). The signers answer by carrying it out as such a step, after which `Refused` holds because it was charged. If the fee itself is in the frozen asset, `pay` refuses, and `Refused` holds at once.
- **So a request is no promise against whoever may freeze the asset.** Spec 07 §5 says it holds for what nobody but the signers of a transaction can make refusable. The freezer can. If they work with the other ledger's signers, those hold the exit back until the freeze is in. A client says so where it shows the vault's terms, before a deposit: whether the asset *away* has a freezer, and who it is.
- **The stake is in an asset that nobody can freeze.** Questions about a post cost a stake and have to come in time. If the stake were in the vault's own asset, its freezer could freeze those who would ask, or the post itself, until a false post stands, and take what is in the vault together with the other ledger's signers. So the vault's terms name two assets: the one it keeps, and `stake`, in which `bond` and `fee` are paid. **The vault's contract refuses to be opened with a `stake` that can be frozen** (`canBeFrozen`, §12.1), so nobody has to remember to check it. A post and a question hold nothing but `stake`. Then the freezer of the vault's asset can stop neither, a false post is struck as ever, and what is left to them is what freezing means anyway: the vault pays later.
  - Both may be the same asset if it has no freezer.
  - The half that goes into the vault, to nobody (Spec 07 §6.1), is in `stake` too. If that is another asset it stays in the vault's account for good.
  - The stake has to be worth something, or it deters nobody. A home where every asset of value can be frozen has no good stake, and a client says so.
  - If the fee of home's own transactions can be frozen, somebody else can pay it for whoever asks.

### 12.5 Ku

Whether ku has a freezer is for its owner to decide, after legal advice (Namlu's design M). Until then it has none. **The decision has to be made before ku is defined on the ledger that counts**, since `freezer` can't be added later. Changing it would mean a new asset and an exchange of the old one.

## 13. Each ability of what is deleted

| Ability today | Afterwards |
|---|---|
| **`person`: pay from any device** (`usePerson`, `payAll`) | An ordinary payment. No contract runs |
| Hold money, objects and permissions in the shared account | They belong to the person's id |
| Give and revoke allowances; they outlive the device that gave them | The same, with the right `grant`. The grantor is the person |
| A device adds another device | At once for one that may not change others. A change device: slowly, or at once with helpers |
| A device may use the account in other contracts (`empower`) | The right `act`, for each device |
| Propose, stop, replace, finish a change | `propose`, `stop`, `finish`. Stopping has one exception more (§4.4) |
| A device and the helpers change things at once (`changeNow`) | The same |
| Helpers alone, with the waiting time | The same |
| Anybody can finish | The same |
| No recovery at all | No helpers, and `threshold: 0` |
| Helpers approve from elsewhere, before it is known who else will (`approve`) | They sign the body, which names all who may and needs only enough of them (§6.5). What changes: a signature is good for this one body, and a device gathers them. A body that is made anew, for other rules say, is signed anew |
| Several persons as "devices" of one account (a couple's account) | A treasury with a threshold of 1, which gives each of them a permission without a limit. So both pay from a phone that has only `pay` (§11) |
| Look up a person's devices and what waits (`readPerson`) | `ledger/read/1`: `person`, `device` |
| An account at an address of its own, apart from any key (`accountOf`) | The person's id, which is a key's hash. An address that nobody's key made is an object's account, as before |
| **`office`: members follow the log's role** | A treasury that names the role, and a path to it under a recent point (§11). What changes: a role that was taken away counts until T is over |
| Nobody counts twice; a threshold from 1 to 16 | The same in a treasury |
| An office pays, mints, gives permissions, holds objects | The same in a treasury |
| **`tx.hasRole` in contracts of one's own** | The contract asks for the same path, for any log and not only its own, or names persons |
| **Taking a key out of use in the whole ledger** | **Gone for others, on purpose.** For one's own device: `remove`. For money in one asset: a freeze, if the asset allows it (§12) |
| A transaction that is void after a change of authority | `intent:other_rules` after a change of module or config, `person:not_a_device` after a change of the device |
| Statement made under an authority from the future (`statement:future_authority`) | Gone. No statement names an authority |
| **A statement counts though its signer's key was put out later** | It counts by the devices at the place where it is **used**. A removed device's statements are void from then on, also the honest ones, and are signed again |
| Home judging roles of the other ledger | Not needed |
| Read a page's session: which key is it, and for whom | `ledger/rows/1` files `devices` under the label `person` and, as long as the card is at hand, `key` |
| One signature by two or more kinds of envelope | One signature by the payer. The others sign the body |

**What `ledger/read/1` gains:** `person` (the row, by id), `device` (the record, by number), `charge` (by entry), and in `limits` the price. `account` (the record, by number), `number` (by owner and asset). `balance` answers `{ amount, frozen, reason }`, and `request` can be asked for an act by person, kind and `commandId`. **`ledger/rows/1` gains** the number of an asset as a label of its definition, so that a device finds an asset by it, and the rows of `people`, filed under `owner` and under `helper` for each helper, so that somebody finds the people they help. `devices` rows have a number and the record.

## 14. Refusals

Free means: nothing is written and nothing charged, in `pay` or in a plain payment (§6.6), which gives the codes of `pay` too. A form error is refused by `admit` before that.

| Code | When | Stage |
|---|---|---|
| `person:malformed` | a card, a change or an act breaks a limit or rule of §2 or §4.1 | form |
| `person:mixed` | a body with an act does something else too | form |
| `person:not_a_device` | no such device now: another card, an empty record, a first key although there is a row | pay for the payer, else two |
| `person:not_allowed` | the device lacks a right, or a daily key was used where the main key is needed | the same |
| `person:key_number` | the number of a daily key was used, or is too far back | the same |
| `person:over_limit` | over the day's limit, or an asset the card does not name | pay for the fee, else two |
| `person:not_agreed` | who signed may not make this change, or not at once | two |
| `person:unknown_device` | `remove` names a number the person does not have | two |
| `person:too_many` | more than 16 devices | two |
| `person:no_way_back` | no change device and no helpers would be left | two |
| `person:no_more_devices` | the list of numbers is full | two |
| `person:nothing_waits` | `stop` or `finish` without a waiting change | two |
| `person:other_change` | the digest is not that of the waiting change | two |
| `person:too_soon` | `finish` before its time | two |
| `person:not_yours_to_stop` | §4.4 | two |
| `intent:other_rules` | another module or config | pay |
| `intent:wrong_domain` | another log or domain | form |
| `intent:command_id_conflict` | `commandId` or an earlier id was used | two |
| `finding:not_checkable` | evidence on a checkable ledger | pay |
| `account:malformed` | `accounts` is not sorted, too long, or lacks an account that the body or the fee names | form |
| `payment:malformed` | a plain payment whose form is wrong (§6.6, row 1) | form |
| `payment:other_payee` | the account belongs to somebody else than the payer named, or holds another asset | free |
| `payment:other_fee` | fees are paid in another asset, or go to another account | free |
| `account:other_number` | the record has another owner or asset, in a plain payment the payer's. The device takes the numbers from the settled state and signs the entry again | pay |
| `account:not_open` | a plain payment names a number that nobody has yet | free |
| `account:no_more_numbers`, `resource:too_many` | §2.3 | two |
| `asset:frozen` | a frozen holder would have less of the asset | pay for the fee, else two |
| `freeze:mixed` | a body with `freezes` does something else too | form |
| `freeze:not_freezable` | the asset has no freezer | two |
| `freeze:not_allowed` | neither the freezer's signature nor their contract | two |
| `freeze:not_frozen` | a release of what is not frozen | two |
| `fee:window` | with a price: no `validUntilMs`, or one too far ahead | pay |
| `fee:already_charged` | this entry was charged before | pay |
| `fee:not_paid` | the payer has too little | pay |
| `auth:invalid_signature` | the payer's: no valid entry. Another's: stage two | |

**Gone:** `auth:revoked`, `auth:unknown_principal`, `auth:authority_cut_mismatch`, `statement:future_authority`, `capability:stale_authority`, and the kit's 1321–1323 and 1331–1335.

## 15. Before it ships

**Attacks.** Each is a test through the whole ledger, and a vector for Rust and Lean where one transaction decides it.

1. **A stolen device that may only pay.** It pays up to its limit and no more: over midnight, with two assets, by refused transactions with a price, by renewing (with a new daily key and with the same one, whose used numbers must stay used), with a permission the person holds, through an own object. It tries to give away an object with data, to use up the ids of coming bills, to add a device, give a permission, sign beside a contract, sign a statement. One change device removes it at once. With no change device left, the helpers do, and it cannot stop that.
2. **A stolen change device.** It proposes to remove the others; any one of them stops it. It adds pay-only devices beyond its limit: refused. Owner and helpers remove it at once. Without helpers both can stop each other, and the test says so.
3. **A stolen helper**, alone and up to the threshold. A device stops the proposal. One helper tries to count twice, by a second device or by a place among the signers of their own: refused by the form, or counted once.
4. **A removed device's proposal** waits while owner and helpers put the device out: it is gone. **A removed device sends what it signed before**: a payment, a statement, a stop, a change, as the payer and as another signer. All refused. The same entry ordered before the removal stands.
5. **A replay**: on another ledger, in another domain, after a change of config, under another payer, with another device's number, for another person with the same key, and the same entry twice.
6. **The first key**: after its removal it pays, changes and opens; all refused, also after `adopt` and with a witness that hides the row, which is `missing`.
7. **A carrier spoils an entry**: changes evidence, an import, another's signature, the order. Each gives another `entry`, which the payer has not signed.
8. **A carrier takes a body others signed** and pays for it with a broken proof. The carrier is charged, and the plan and its `commandId` stay free.
9. **Somebody else's money**: a payer who did not sign, one whose signature stands only in the body, one whose place in `signatures` was swapped with another's.
10. **A flood**: random bytes, right form with a wrong signature, right signature by a key that is no device, a payer without money, many entries of a payer who can pay for one. How much work each costs a member is measured, and that none gets past a neighbour.
11. **A name without a signature.** A body names a stranger who never signed: in an act, whose `commandId` the stranger also uses for a payment, which has to go through; in any other body, which is refused. Three of five helpers sign, then another three, for the same body: it happens once. Signatures are taken out until one too few is left. All helpers' signatures are taken out of a change that one device could have made alone: refused.
12. **Getting round a freeze**: by a permission, an own object, a burn, a contract, a fee, a payment to oneself, an object with two assets, an incoming payment in the same transaction. By a frozen object that hands itself to a person, with its id kept. By a definition whose id has the wrong bit, or names another freezer than the id was made with. By a freezer of another asset, by the issuer, by a treasury short of one vote. Freeze and payment in one batch, in both orders.
13. **A freeze and a vault**: the vault, somebody who asks and somebody who leaves are frozen at home, while a false post is struck and a true one stands. A vault whose stake can be frozen cannot be opened; an exit away is requested and then frozen, with a price and without; a vault closes over a frozen account and pays it once.
14. **A plain payment**: each of its 128 bytes changed; read as the general form and the other way round; repeated, repeated with the same number and other content, repeated from another device in the general form; to a number that a given-up batch gave to somebody else; from an account of another person with one's own device; with a fee account of the sender's choice; over the limit by the fee alone; with the fee in a worthless asset for which the sender opened an account of `to`; with the largest fee and amount; where `to` is the payer or the payee; with every two rows of §6.6 wrong at once, for the code; on another ledger, and after a change of the price.
15. **Two secrets**: the three cases of §10, and five changes of secret between the two tries.

**Runs.**

- Two devices propose, stop and finish in every order; changes at once in between; the person who results is the same in every implementation.
- A random run against a simple model of §4, with this checked after every step: every row has a way to change, no number comes back, no row is lost, and no change device came or went without the wait or the helpers.
- The charge tables over many windows, with a changed `windowMs` and prices that come and go: nothing is charged twice, and old rows are gone. In a private state too, with a new state key while a table is empty.
- With a price, any transition cut into `pay` and the rest gives the same root as the whole. With `null`, a refusal leaves the root.
- A plain payment and the same one in the general form leave the same balances, but for the fee, and the same device's record. Two implementations give out the same numbers, also after refusals and when one transaction opens several accounts. Numbers and pairs of owner and asset match one to one after every random run, and so do `assets` and `definitions`; no number changes hands.
- The greatest row of each new table and one a byte larger; `C`; the largest act; the size of each step in §9.1. No row is read that was not counted.
- The vaults of Spec 07 against a ledger with a price: a charged refusal left out of a post, a `Refused` for one that should have been charged, a request that runs out too early. The signers are silent for `closeMs` and then post a state from after a request ran out.
- A device pays the fee for its own removal, and for its own renewal, with a price and without: its old record does not come back.

**In Lean:**

1. A device with `pay` alone and with limits costs at most its limits for each UTC day, fees included. No act it signs changes devices, helpers or the waiting change, except that it may stop a change that does not remove it, and renew itself (`person_acts` and `person_stays` of today, carried over and added to).
2. A change device comes or goes only by the wait or by the helpers, or goes by its own signature.
3. Once there is a row there always is one, and the first key does nothing beyond its card. The number of a removed device never counts again. Adopting keeps both.
4. Money leaves an account only by a device of its owner, a permission, a contract that owns it, or a fee its owner signed. Conservation holds with fees. What a frozen holder has of the asset, in their account and in all live objects they hold, never becomes less, a fee included. An asset whose id says that it cannot be frozen is never frozen in any account.
5. An entry is charged at most once, only its payer pays, and exactly what its bytes cost under the rules it names.
6. A refusal in stage two leaves exactly what `pay` left; with a price of 0, the state as it was.
7. No request happens twice under any of its ids, and no `requestKey` of an ordinary request is used up by a transaction that one of its signers did not sign. (The keys of acts are apart: a `finish` by a stranger uses one up, which harms nobody.)
8. Whoever counts as a signer has signed exactly this body, in one of the two ways of §6.3.
9. Every row always has a way to change.
10. `renew` never gives more for the day than was left.
11. What the finding `Refused` finds, `pay` refuses. For an entry that touches only the payer's own accounts and own objects, nothing that others do makes `pay` refuse it, but for time, a change of rules, a freeze, and whoever has a permission or a device of the payer's.
12. The size rule of Spec 07 §7.2 with the six new tables and the lists.
13. Asset numbers and defined assets match one to one, in `definitions` and in `assets` alike, and stay so. `assets` is as long as `definitions` has rows. Account numbers and pairs of owner and asset match one to one, and a number never changes its owner. Balances never overflow.
14. A plain payment and the general form of the same payment, with the daily key and to an account that exists, leave the same balances, the same device record and the same row in `requests`. They differ only in what the general form writes beside that: a receipt, and with a price a charge with its time. (The fee differs with the count.) A plain payment happens at most once. No bytes can be read in both forms.

Assumed, and named in the statements: no collisions in BLAKE3 for the tree, the cards and the ids of plain payments, none in SHA-256, and none between a plain id and a general one.

## 16. What has to change in the other pages

**Spec 03**
- §1: owners, holders, grantors and issuers are persons. The capability's bounds by the cut go. The use of a permission counts toward the device's limit. `ResourceDescriptor` gets `freezer`, `ResourceId` its new formula (§12.1; also in Spec 00 §2.2), `AccountRecord` becomes the record of §2.3. What circulates of an asset stays below 2^128.
- §2.1: `IntentBody`, `StatementCore`, `TransitionIntent` as in §6 here. The keys beside the intent go.
- §2.2: `pay` before the six stages; stage 2 of the kernel reads devices instead of keys; prices of §9.2; the codes of §14. The sentence that a refusal leaves the state as it was holds only without a price.
- Stage 3 and 4: `freezes`, the target `Freeze`, and that a frozen holder has no less afterwards.
- T1 and the theorems on authorization: with fees, and with devices.

**Spec 04:** `ctxHasCap`, `ctxAuthorityCutMs` and their fields in the context go. `ctxFreezes` and the target `Freeze` come, and what the text on points adds. The term `canBeFrozen : Bytes32 → Bool` comes: whether the lowest bit of the last byte is 1, for one step. It belongs in the language's table of terms, its prices, its golden vectors, both evaluators and Lean, and needs nothing in the context. `ctxSigners` has the persons who signed.

**Spec 05**
- §1: eighteen tables. `accounts`, `devices` and `assets` are lists of records, and "a table is a map" holds for the others. An account has a record also at 0, so "no row when the balance is 0" goes. The rows of §2 here in both lists. `requests` can have several rows for one transaction. The greatest row of `definitions` is 600 (was 534). A resource in a genesis has a `freezer`, whose names are filled in before the resources get their ids.
- §2: `C` is 2,956.
- §3: how a list lies in nodes, and how a table is emptied. The tree does both already.
- §5: `price` in the config; the payload of §6.3, and the plain payment of §6.6 as a second form of `transaction`; the new questions and labels of §13. "An intent names the hash of module and config" gets the formula.

**Spec 07**
- §3: `Refused` means "`pay` refuses it"; `Carried` tells `untilMs` and takes no plain payment. The rule for requests in §5 gets the time limit of §8.6, and the main key for their payer.
- §3.1 and §4: `holders`, `cut` and `revoked` go from the rules. The row "Roles" goes, and "Fact id, author, command id" becomes: the entry's id and `requestKey`, which both follow from the transaction. There is no author.
- "A step is an accepted transaction" becomes: a transaction that was accepted or charged.
- §7.2: the kinds of rows and numbers of §9.1. A row in a list counts 1,413 in all. The accounts of the holders of consumed objects, for assets with a freezer, are rows of the second kind.
- §5: what a freezer does to a request, and to whom one trusts with a vault (§12.4 here). The terms of a vault get `stake`, and `posts.ts` takes `bond` and `fee` in it. The contract refuses a `stake` that can be frozen. The order of refusal in §7.2 gets the holders' accounts, with the other rows that follow from an object. Attacks 2 and 22 fall away with the roles.

**Spec 08:** the account record and the payment's words become those of §2.3 and §6.6 here. The key root is in the device's card and no longer in the account.

**Spec 09 and 10:** the entry without a carrier; what can be demanded (§8.4); turns go by `by`.

**Spec 11**
- §2: the message `admit`; `fact.author` only where there is a carrier; the interface `ledger/admit/1`.
- §4: a table can be emptied in one write.
- §5: "An open ledger needs a price" points here.
- A device needs BLAKE3 to sign a plain payment and to make a card. TypeScript has none in the ledger today, so it comes from the module or a small WebAssembly file.
- The runtime: the refusal `PRICE_NEEDS_ORDER` and the warning `LEDGER_WITHOUT_ORDER`.

**Spec 12**
- §5: eighteen tables instead of twelve. `people`, `devices`, `accounts`, `numbers`, `assets` and the lengths of the lists belong to what must never be lost, with the two charge tables, and `freezer` and `frozen`.
- §6: `rules` as named here. `earlierIds`.
- §4: the sentence on a device that may only pay is §4.2 here.

**NATIVE.md:** rows 7 and 8 point here.

**Code that goes:** `kit/src/person.ts`, `kit/src/office.ts` and their tests, `Person.lean`, `PersonProofs.lean`, `Office.lean`, `OfficeProofs.lean`, `Vault.lean`'s `hasRole`, the wallet's option `accounts`. Namlu's money commands take a `commandId` made as in §10 on private ledgers.

## 17. Decided here

1. **A payer who is not a required signer.** The notes say "one of the signers". If they had to be, a shop that pays a fee would count as a yes in every contract that asks for it. Anybody may pay, and only signers sign.
2. **A device without the right to change cannot stop its own removal.** Two decisions contradict each other without this (§4.4).
3. **The device's card outside the state.** The notes want 64 bytes with person, rights, daily key and limit. The daily key alone takes 32, since a FORS root needs its 16 bytes `p`, and the person 32 more. So the record has the card's hash, and the card comes with the signature. A payment then needs a small list path instead of a person's row.
4. **At most two limits, each below 2^96.** That is what the record has room for: the asset people pay with, and the one fees are paid in.
5. **The waiting change is a digest.** Kept in full it would be up to 6 KB, and every step that reads the person would have to count it.
6. **An act stands alone in its transaction.** No question of what comes first, and no payment hidden behind a change.
7. **A device with a limit may not `grant`, and adds only devices that spend nothing.** Otherwise it could get round its limit.
8. **`act` wherever a contract runs.** The rules cannot know what a contract makes of a signature.
9. **Two tables for charges that empty themselves,** which costs one row more, the time under `00`. Without it charges would have to stay for ever.
10. **`earlierIds` instead of looking up first.** A look can miss what another device is sending at that moment. The rules cannot.
11. **The entry holds the evidence's hash,** so the payer signs the evidence and a step still commits to `transaction` alone.
12. **Only the payer's signature makes an entry valid.** The others are checked at the payer's cost.
13. **Daily key numbers may arrive out of order by 16.** Spec 09 speaks of 64. The rest of the record is needed for limits, and a device seldom has 16 payments under way.
14. **A day in UTC.**
15. **An act has a `requestKey` of its own**, by person and kind. Its signers' names prove nothing (§6.5).
16. **`finish` is signed by nobody but the payer.** Its content is agreed already.
17. **One rule for a freeze: the holder has no less afterwards.** A list of forbidden ways would miss one.
18. **The holder of an object is asked anew after the transaction** (§12.3). Following the object's id whoever owns it would do as well, but would cost a second row for each asset in each own object.
19. **The bit stands in the asset's id** and not in the context (§12.1). In the context it would need the definition's row, 9,606 bytes for each asset, and would say nothing of an asset the transaction does not name. As it is, it is a look at one byte in Rust and in Lean, and a proof opens nothing for it. It costs one bit of the hash.
20. **`frozen` stands in the account's record**, which every withdrawal reads anyway. The reason stands in `numbers`, since a payment does not need it.
21. **A change at once with helpers drops the waiting one**, and one made by a device alone does not (§4.3).
22. **A freeze ends for a vault with the other ledger.** Otherwise the money would be stuck for good, with nobody left who could release it.
23. **Account numbers in the ledger, but names in the body.** Contracts and people think in ids, and a proof needs numbers. The numbers come beside the body, where they save the general form a row for each account. If they stood in it, everybody would have to sign again when one changes.
24. **A plain payment has one stage.** All that can go wrong with it is as cheap to find out as what `pay` checks anyway. So there is nothing to charge for, and no charge to keep.
25. **It carries 16 bytes of the payee's id.** The number alone would be enough once a batch is final. Before that it may not be.
26. **Its fee has to be in its own asset, and it names the account the fee goes to.** Without that number each payment would need the map. A second account of the payer's would make every proof longer for a case that the general form covers.
27. **The rights stand in the device's record**, and the card is 128 fixed bytes. So the rules see the rights without the card, and a proof opens the card in two steps.
28. **Opening has a price of its own, paid for each `null`.** So the fee follows from the bytes alone. Whether an account had to be opened is known only from the state. The price replaces the deposit that Chronolog's `STATE_TREE.md` asks for: a deposit is given back when an account closes, and none does.
29. **A list `assets`, from number to id, and the fee's asset is looked up there.** Reading the definition instead costs 8,217 bytes more in each step with a price. A single record with the numbers of the config's asset and account would be a table too and as large a read. It would also have to be written anew whenever the config names another asset, for which there is no step when only the config changes. A record in `assets` is right for ever, whatever a config names. The config could name the asset by its number, but a number that is not given out yet could go to somebody's worthless asset.

## 18. Open

- Chronolog's account group has to follow the list in `people` (§10). That is a piece of work of its own, on the client's side.
- Without helpers, two change devices that disagree stop each other for good. No rule can tell the owner from the thief.
- What a plain payment costs to prove with its device, limit, fee and `commandId` has to be measured with the prototypes (`PROOFS_BY_DESIGN.md` §8). The insertion in `requests` goes into a map, which a hidden proof should not need. If that turns out dear, the request can stay outside the batch's proof and be shown openly. The bytes of the payment do not change by it.
