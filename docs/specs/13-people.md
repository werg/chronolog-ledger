# People, their devices, and the transaction they sign

Status: design for review, 23 December 2026. Nothing here is built. It belongs in the first release, together with the module of [11-BATCH-PROGRAMS.md](11-BATCH-PROGRAMS.md).

It rests on Spec 03 (what is owned, and the kernel), Spec 05 (the tables), Spec 07 (vaults) and Spec 12 (changing the program). It replaces the kit's `person` and `office` contracts, the roles of the log, the list of revoked keys and `authorityCutMs`. Section 15 lists what changes in the other pages.

## 1. The idea

- **A person is an id, and the ledger knows which devices speak for it.** The id is the hash of their first key and stays the same for good. Money, objects and permissions belong to the id, never to a device.
- **Only the person changes their devices**, with the helpers they chose. Whoever runs the log has no say in it.
- **A transaction names persons, and each signature names a device.** So the same request from the phone and from the laptop is the same request.
- **One signature is enough for an ordinary payment.** Nobody signs a fact around it.
- **Whoever wants work done can be made to pay for it**, also when the work ends in a refusal.

**Words.** A *change device* is one with the right to change devices. A *slow change* waits; the waiting time is the person's own. The *payer* pays the fee and signs the whole transaction. *Now* is the time of the batch in an ordered domain, and the entry's own date where the order of the authors counts.

`H(tag, a, b …)` is SHA-256 over the UTF-8 bytes of the tag and then the parts, as they are. CBOR is the ledger's strict CBOR. An id has 32 bytes, an amount 32 bytes with the highest first. All lists that are called sorted are sorted by bytes or by number, and nothing is in them twice.

## 2. The tables

Four tables join the twelve. All four are empty at the genesis.

| Table | What it is | Key | Row, greatest size | Who can change a row | Can its keys be guessed? |
|---|---|---|---:|---|---|
| `people` | map | person id | CBOR, 1,367 | the person, their helpers, or whoever finishes a change that is due | yes, by whoever knows the person |
| `devices` | **list** | device number, from 0 | record, 64 | the device by paying, the person by changing it | yes, they are counted |
| `charges0`, `charges1` | map | hash of an entry, or the one byte `00` | CBOR, 78 and 9 | nobody once there, but they are dropped (§8.5) | only by whoever has the entry |

`devices` is the first list of the state. Its path has at most 32 levels, because nobody can crowd a place that is given out in order.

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

A device has a **card**, which seldom changes, and a **record**, which changes with every payment. The state holds the record. The card travels with each signature, 310 bytes at most.

```text
card = { key:    Id,                       the principal id of the device's ML-DSA-65 key
         daily:  null | bytes[32],         its daily key: 16 bytes p, then 16 bytes root (Spec 08)
         limits: null | [ { amount, resourceId } ],   null: no limit. Else 0 to 2, sorted, amount below 2^96
         person: Id,
         rights: 1..15 }                   sum of 1 pay, 2 grant, 4 act, 8 change
```

| Bytes of the record | What they hold, the highest byte first |
|---|---|
| 0–31 | `H("chronolog-ledger/device/v1", CBOR(card))` |
| 32–35 | the day that `used` counts for |
| 36–37 | next daily key number, 0 to 1,024 |
| 38–39 | which of the 16 numbers before it are used: the lowest bit is the one just before |
| 40–51 | used today of the first limit |
| 52–63 | used today of the second limit |

- A new device gets the next free number, which is the length of the list. **A number is never given out again.** The record of a device that was removed is 64 zero bytes, for good.
- At 2^32 − 1 numbers the list is full, and a new one is refused (`person:no_more_devices`). Everybody who has a device goes on.
- **The rules check that a card is well formed:** a device with limits may not `grant`, since a permission could be larger than its limit. `daily` needs `pay`. An asset that `limits` does not name cannot be spent by this device at all. `limits: []` is a device that spends nothing.
- A record that is not zero belongs to a device that counts now. So a payment reads one record and not the row in `people`.
- The person's own devices keep each other's cards (§10). A lost card of a removed device is no loss, since removing needs only the number.

### 2.3 The rights

| Right | Needed by a signer who |
|---|---|
| `pay` | withdraws from their account; consumes an object of their own; uses a permission they hold to spend or withdraw; pays a fee above 0 |
| `grant` | makes a capability in their name, revokes one, or hands on an object that carries one; defines, mints or burns as an issuer |
| `act` | signs a transaction in which any contract runs; signs a statement; uses a permission to act; publishes a program; signs as a helper or to `finish`; or signs without any of the other needs. `stop` and `renew` need no right |
| `change` | is a device making or proposing a change (§4) |

- **Why `act` wherever a contract runs:** a contract sees that a person signed and not what for. A phone that may only pay could otherwise add its signature to a payment and release somebody's deposit with it.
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
4. Taking over the state under a new program keeps all rows of `people` and `devices` (Spec 12 §5), empty records and the length of the list included.
5. A row is made in one way only: by the first key, while there is none. An object's account (`objectPrincipal`) has no key, so it can never have one.

**One gap no rule here can close: another ledger.** There the person has no row, so their first key still is that person. A device therefore uses a fresh first key for each ledger. If somebody uses one key in several, the client writes their row in each, and removes a lost device in each. It says so where a person looks at their devices.

## 4. Changing a person

### 4.1 The acts

A body has at most one act in the field `people` (§6.1):

```text
{ kind: "change",  person, change }       takes effect at once
{ kind: "propose", person, change }       starts to wait
{ kind: "stop",    person, digest }
{ kind: "finish",  person, change }
{ kind: "renew",   device: u32, card }

change = { add: [ card ], remove: [ u32 ], recovery: null | { helpers, threshold, waitMs }, secret: null | Id }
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
| `finish` | any person, with a device that may `act` | When `pending.readyAtMs` has come |
| `renew` | the device itself, with its main key | At once |

- **Within the signer's own rights:** a card's rights are among the signer's. If the signing device has limits, each card it adds has `limits: []`. Otherwise a stolen phone with a limit of 100 could add 15 more with 100 each.
- **Helpers** are persons. Each signs as themselves, in `requiredSigners`, with a device that may `act`. The weights of those who signed are added up.
- **Two devices that agree are not enough to act at once.** A person signs a transaction once, with one device. A thief with one change device would add a second and agree with themselves.
- **No administrator, issuer or voter of the log can change a person**, stop a change or speed it up. There is no act for it.

### 4.3 A slow change

1. `propose` puts the digest, the list `remove` and `readyAtMs = now + waitMs` in the row, with the `waitMs` that holds now. The change has to be possible at this moment, or it is refused.
2. **One change waits at a time.** A new proposal takes the place of the one that waits, with the whole waiting time again, also if it is the same change.
3. `finish` brings the change once more. Its digest must be the one in the row (`person:other_change`), and the time must have come (`person:too_soon`). Any person can send it, so a recovery does not depend on the lost device.
4. Something may have been changed at once in between. Then `finish` works on the person as they are now: a number in `remove` that is gone already is passed over. If the result breaks a rule of §2.1 the finish is refused, and the change goes on waiting until somebody stops or replaces it.
5. A change at once leaves the waiting one as it is.

**A client shows a waiting change on every device of the person, unasked**, with who gains and who loses, and offers `stop` there. The waiting time protects only somebody who hears of it.

### 4.4 Stopping

Every device can stop a slow change, also one that may only pay. `stop` names the digest, so it never hits another change that came in between.

**The one exception: a device without the right to change cannot stop a change that removes this very device** (`person:not_yours_to_stop`). Without it a thief with a stolen pay-only phone could stop every recovery for good, once the owner has lost their change devices. A change device can stop any change, also its own removal.

### 4.5 Renewing a device

`renew` replaces a device's own card: a new daily key after the old one's numbers are used up, or lower limits. Key, person and rights stay. Limits may only fall: each new one names an asset that the old card named, with no higher amount; from `null` any limits are allowed. The record keeps its number and its day, and what was used of each asset stays used. Only the key numbers start at 0. So nobody gets a second day's limit by renewing.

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
| `requiredSigners` | 1 to 16 **persons**, sorted |

`txId = H("chronolog-ledger/tx/v3", CBOR(body))`. `planId` and `requestKey` are made as today, with the new fields in the plan. None of the three says which device signed.

A `StatementCore` loses `authorityCutMs`, and its `signers` are persons. A capability loses `expiresAtAuthorityCutMs` and `minAuthorityCutMs`; its other time bounds stay.

### 6.2 A signature

```text
{ kind: "first", key: bytes[1952], signature: bytes[3309] }
{ kind: "main",  card, device: u32, key: bytes[1952], signature: bytes[3309] }
{ kind: "daily", card, device: u32, number: 0..1023, signature: bytes[3280] }
```

**The message** is 32 bytes. It names the person and the device, so a key that serves two people signs for one of them only. `device` is 4 bytes, and `ff ff ff ff` for the first key.

| Signature for | Message |
|---|---|
| the body | `H("chronolog-ledger/tx-sig/v2", person, device, txId)` |
| a statement | `H("chronolog-ledger/statement-sig/v1", person, device, digest)` |
| the whole transaction, by the payer | `H("chronolog-ledger/payer/v1", person, device, entry)` |

**A signature is right** if:

- `first`: §3 holds, and the ML-DSA-65 signature is right;
- `main`: `card.person` is the person, `card.key` is the hash of `key`, the record with this number starts with the card's hash, and the ML-DSA-65 signature is right;
- `daily`: the same for card and record; the signature opens to `card.daily`; and `number` is unused, so not below `next − 16`, and not marked. After it the number is marked. FORS is as in Spec 08: 15 trees of height 12, 1,024 numbers a key, the 15 values each with its path from below, then the path to the root. The rules check it themselves in about 215 compressions, and the host is not asked.

Numbers may arrive out of order within 16. If a number was shown in a transaction that never happened, the device takes the next one all the same. A statement is never signed with the daily key.

### 6.3 The whole

```text
Payload     = { evidence: [ bytes ], transaction: bytes }                       at most 16 pieces of evidence
Transaction = { body,
                payer:  { person: Id, maxFee: amount, evidence: Id, seen, signature },
                proofs: { imports: [ LedgerImport ], signatures: [ null | signature ], statements: [ SignedStatement ] } }
seen        = null | { recovery: u32, height: u64, digest: Id }
```

- **`entry = H("chronolog-ledger/entry/v1", CBOR(Transaction with payer.signature = null))`.** It is the entry's id in the log. The payer's own signature is not in it, so nobody gets a second id for the same entry by changing that.
- `payer.evidence` is `SHA-256(CBOR(evidence))`. So the payer signs the evidence as well, and `transaction` alone still is what a step commits to. Whoever judges a step takes the hash as it stands and needs no evidence. A checkable ledger takes no findings, so there the list is empty and the hash is that of the empty list (`finding:not_checkable`). Thus evidence that does not fit can never make a step mean two things.
- `seen` is the last batch the payer's device had seen (Spec 09 §2). `null` where there are no batches.
- The separate list of keys is gone: each signature brings its key.
- `signatures` has one place for each of `requiredSigners`, in that order.

**One signature where one is enough.** If the payer is one of `requiredSigners`, their place in `signatures` is `null`, and their signature on the whole counts for the body too. It must be `null` then, and in no other place, so there is one way to write it. This gives nothing away:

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

- `id` is `entry`, `by` the payer's id, `request` the hex text of `requestKey`. `run` and `judge` get them as `fact.id` and `fact.request`, and `fact.author` is left out. `fuel` is what `bound` says.
- `signatures` has at most one item, the payer's `{ key, message, signature }`. A daily signature is checked by the module, and the list is then empty.
- **An entry is valid if `admit` takes it and that one signature is right.** Every member comes to the same from the same bytes. Whether the key belongs to a device of the person depends on the state, so that is part of the outcome.
- `admit` refuses: a payload that does not decode or breaks a limit on its parts; another log or domain (`intent:wrong_domain`); evidence that does not fit its hash; `null` in the wrong place; an `atMs` that does not fit the domain's order.
- **The other signatures are judged in the second stage** (§7), at the payer's cost. If a wrong one made the entry invalid, somebody could have 16 signatures checked for nothing.

An accepted entry does not say who passed it on, and nobody can tell. That is right: carrying is a service and gives no power.

Private domains keep their sealed envelope, which has a carrier. The payload in it is the same, and the carrier's signature plays no part in the rules.

## 7. Two stages

Every transaction runs in two stages. **Stage one is `pay`. Stage two is today's transition, on the state that `pay` left.** A refusal in stage two undoes stage two and nothing else.

### 7.1 `pay`

In this order. Each of these refusals is **free**: nothing is written.

| | Check | Refused with |
|---|---|---|
| 1 | Size and form, as `admit` | as there |
| 2 | `rules` is the hash of this module and config | `intent:other_rules` |
| 3 | What it counts is within the ledger's `maxFuel` | `bounds:exceeded` |
| 4 | Time: from `validFromMs` to `validUntilMs`. With a price, also the window of §8.5 | `bounds:invalid_window`, `fee:window` |
| 5 | On a checkable ledger: the whole size of Spec 07 §7.2, and no import or finding that it does not take | `bounds:not_checkable`, `import:not_checkable`, `finding:not_checkable` |
| 6 | With a price: this entry was not charged before | `fee:already_charged` |
| 7 | The payer's device and signature (§6.2), and the right to pay if the fee is above 0 | `person:not_a_device`, `person:key_number`, `person:not_allowed`, `auth:invalid_signature` |
| 8 | The fee is at most `maxFee` | `fee:too_high` |
| 9 | The payer's account has it, and their device's limit allows it | `fee:not_paid`, `person:over_limit` |

With a price, `pay` then takes the fee from the payer's account, puts it into the account that the config names, counts it toward the device's limit, marks a daily key number, and writes the charge (§8.5).

**With a price of 0, `pay` writes nothing.** A refusal then leaves the root as it was and is no step. A daily key number is marked if the transaction is accepted.

### 7.2 The rest

Spec 03's stages as they are, but for this:

1. A receipt for the plan (`intent:duplicate_already_committed`), or one in `requests` under `commandId` **or any of `earlierIds`** (`intent:command_id_conflict`).
2. The other signatures of the body, in order, and then the statements'. For each its person, device and right.
3. An act on a person (§4), if there is one. Then the transaction ends here.
4. Everything else as today. Owners, holders, grantors and issuers are persons who signed.
5. After conservation: each limited device's `out` (§5), with the payer's fee already in `used`.
6. The commit also writes the devices' records, and a row in `requests` under `commandId` and under each of `earlierIds`.

**Predicates see the balances after the fee.** The fee is in no list that a contract sees: it is not a withdrawal of the transaction, and the account it goes to does not show it as money coming in. So no contract can mistake a fee for a payment.

An accepted transaction has its receipt under the plan, as today, and with a price also its charge.

## 8. The price

### 8.1 Why

Where anybody can make keys for nothing, a limit for each author limits nobody, and a flood crowds out everyone else. So an open ledger charges for the work a transaction asks for.

### 8.2 In the config

```text
price: null | { amount, asset, to, windowMs: 60,000..34,560,000,000 }
asset: Id   | ["resource", issuer, salt]
issuer, to: Id | ["creator"] | ["account", i]
```

- **`null` is a price of 0.** An `amount` of 0 is refused as a config, so there is one way to say it.
- `amount` is what 1,000,000 units cost, in the smallest part of the asset.
- `asset` is any interchangeable resource of this ledger: its own unit as a rule. The names are those of a genesis (Spec 05 §4), so that a binding can be the same in every log. A resource is named by issuer and salt and not by its place in the genesis, because its id follows from those two and the log, and `run` is not given the genesis. If no such resource is defined, nobody can pay and nothing gets in; `trial` shows that before anybody binds it.
- `to` is an account like any other. The money is not destroyed, and whoever may spend from there can hand it out. It can be the account of a treasury.
- **Who sets it:** whoever can change the config, with its waiting time (Spec 12 §4). Everybody sees a new price coming. It is in `rules`, so nothing signed for the old price runs under the new one.
- A price needs an agreed order. Where the order of the authors counts, everybody dates their own entries, and an old entry could be charged again after its charge is gone. The runtime refuses such a binding (`PRICE_NEEDS_ORDER`).

### 8.3 What is charged

`fee = ceil(amount × declared / 1,000,000)`. `declared` is the transaction's count by Spec 03 §2.2: everything that its bytes and form tell, and for its predicates the limits it names and not the steps they take. It is what `bound` says of a valid entry. So the fee is known before anything is judged, and the device shows it before the person signs. A product over 2^256 − 1 is refused (`fee:not_paid`).

### 8.4 Who pays, and what is free

| | Fee |
|---|---|
| Accepted | charged |
| Refused in stage two: a wrong signature of another person, a consumed object, a contract that says no, a repeated request | charged, since the work was done |
| Refused in `pay`: outside its time, other rules, too large to check, an import the rules don't take, too little money, a fee over `maxFee`, a payer's device that was removed | free |
| No room left in the batch | neither. The entry waits for the next one (Spec 11 §5) |
| `late`: kept out for longer than the domain's window | free. It never reaches the rules. The person signs again, with the same `commandId` |
| A wrong signature of the payer, or bytes that are no transaction | free. It is no entry |
| `program:work_limit` | free. It means that a price in the table is wrong, which is not the sender's fault |

**What limits the free ones?** They cost nobody money, so they have to be cheap, and they have to stop early:

1. **Each link has a limit**, before any signature is checked: bytes and entries a second from one connection, and a number of failures after which the connection is closed. The cost falls on the neighbour who passed it on, not on the payer it names.
2. **In this order**, the cheap things first: size, form, log and domain, `rules`, expiry, whether the id is known, `bound`. All of that takes no signature check and no look at the state.
3. **A look at the member's own settled state**: is the record there with this card, is the number unused, is the money there, was it charged? This is `pay` without the signature, as the query `ledger/admit/1`. An entry that fails is not passed on.
4. Only then the signature, once for each entry. The result is kept by `entry` and the hash of the signature.

Whoever orders does 3 again on the state before the batch and leaves out what fails. Forced inclusion (Spec 10) can demand an entry only if `pay` would take it on the state of the batch it is demanded from, which every member judges alike. So nobody is made to carry somebody's refusals.

What gets past all this comes from an account with money. A payer can still send many entries at once of which the account can pay only the first. So the orderer adds up a payer's fees within a batch and leaves out the rest.

### 8.5 The charge, and how long it stays

`pay` writes a row in one of two tables, under the key `entry`: `{ fee, txId }`. While it is there, the same entry is refused for nothing. So **an entry is charged once**. The row stays when stage two refuses, and also when it accepts.

**A charge is needed only while the entry could still run.** So with a price:

- `validUntilMs` may not be `null`, and `now ≤ validUntilMs ≤ now + windowMs`. Otherwise `fee:window`.
- The row goes into `charges0` or `charges1`: the one with the number `floor(validUntilMs / windowMs) mod 2`.
- The row under the key `00` in each table is a `u64`: the latest `validUntilMs` of any entry in it.
- **When `pay` writes into a table whose `00` row is before `now`, it empties the table first.** Everything in it has run out. Then it writes the charge, and in `00` the later of the two times.

So the ledger cleans up by itself, in the same step that adds a row, and nobody has to be asked or paid to do it. Emptying is one write: the table's digest becomes that of an empty one, whatever was in it. With an unchanged `windowMs` each table is emptied every second window, so the state never holds more charges than two windows brought. After a change of `windowMs` the time in `00` still keeps every charge that is needed.

*To be proved:* no entry is charged twice, in any run, also across changes of the config.

### 8.6 Private ledgers and vaults

- **A private ledger** knows its members, and its price is `null` as a rule. The carrier of the envelope is a member, and the bound for each author works.
- **A ledger that vaults check** can have a price or not. Without one, nothing changes in Spec 07.
- **With a price, a charged refusal is a step like any other.** It has an input, a root before and a root after, and a post has to list it. `Step` shows it as it shows an accepted one. The clock counts it.
- **`Refused` then means: refused for free.** That is, `pay` refuses the transaction on that state. If `pay` takes it and stage two refuses, the finding does not hold, for the ledger should have charged and listed it. **So nobody can answer a request with "we left it out because it would have been refused".** If it was carried out or charged already, the state shows that: `fee:already_charged`, which is a true `Refused`.
- **A request with a time limit.** `Carried` today takes only transactions without one, and with a price there has to be one. So `Carried` tells `untilMs`, and the request holds only if it is `null`, or at least `includeMs + closeMs` after the request (`closeMs` is how long a vault goes without a post before it can be closed). Otherwise the signers could wait until it runs out, and then truthfully show a refusal. A vault is opened only for a ledger whose `windowMs` is at least that long and a day for the asker.
- Money for the fee is the payer's business. An exit whose payer has too little is refused truthfully.

## 9. Size and count

### 9.1 The size of a step (Spec 07 §7.2)

| | Bytes |
|---|---:|
| `C`, the way to the tables: 16 instead of 12 | 2,647 (was 2,020) |
| A person's row, `9,030 + 1,367` | 10,397 |
| A device: `1,227` for a path in a list of 32 levels, `122` for the key of its place, `64` for the record | 1,413 |
| With a price: two accounts, the charge, and the time under `00` | 36,293 |

`C` is computed from the names, as in Spec 05: 1,273 for the witness, 830 for the keys, 544 for a second secret each. A test computes it.

**Which rows count follows from the form alone**, so it is known before anything is read:

- the payer and each signer of body and statements: with `main` or `daily` their device, with `first` their row in `people`. Each once;
- for an act: the person's row, and the rows and devices of those who sign; a device for each number in `remove` and each card in `add`; for `renew` that device;
- `requests` for `commandId` and each of `earlierIds`;
- with a price: the four rows above. An account that the transaction names anyway counts once.

| Step | Size, about |
|---|---:|
| A payment, signed with the daily key | 54,700 |
| The same with the main key | 56,700 |
| The same by a person with no row | 65,400 |
| Any of them with a price | 36,300 more, and 9,073 less where the asset is the same |
| The largest act: 16 cards added, 16 devices removed, new helpers, 16 signers with a first key each, four earlier ids, a price | 415,000 |
| Home's committee handed over by 58 (Spec 07: 400,142), with the new form and a price | 442,000 |
| **The bound** | **524,288** |

These are calculated, not measured, apart from the 400,142.

**The worst case is not an act but statements.** 16 statements can have 16 signers each. That would be 272 signatures and 1.5 MB, which does not fit into the bound, nor into the 1 MiB of a part. Each signature by a new person takes about 7,000 bytes with its device, or 15,700 with a first key. So a checkable ledger takes about 74 of the one, or 33 of the other, in one step. More is refused by its form (`bounds:not_checkable`), and only its author decides that.

### 9.2 The count (Spec 03 §2.2)

| New price | Units |
|---|---:|
| Each byte of `transaction`. It covers cards, keys and signatures, and checking a daily one | 1 |
| Each device or person whose row is read or written, and each of `earlierIds` | 1,000 |
| `pay` with a price: four rows | 4,000 |

A payment counts about 20,000. The largest act counts about 160,000, and 512 KiB full of signatures about 600,000. All of it is far below 4,000,000. The whole count is known from the bytes, so `bound` answers for `pay` as for the rest.

## 10. The person's secret, and doing things once

A request that is made twice must happen once: a click repeated, or the same bill paid from the phone and from the window. `requests` sees to that if both have the same `commandId`. In a public ledger it can be made from words, such as a bill's number. **In a private ledger that would tell everybody who can guess the words whether the bill was paid.** So there it is made with a secret:

```text
commandId = HMAC-SHA-256(secret, "chronolog-ledger/command/v1" ‖ log id ‖ framed(domain id) ‖ request id)
```

The request id is the app's: at most 1,024 bytes that name the thing wanted. For a request that never has to be repeated by another device, `commandId` is 32 random bytes.

**Where the secret comes from.** It is 32 random bytes, made by the device that makes the person's first row, or that first needs one. It is never derived from a device's key, or it would go with the device. `people.secret` holds `H("chronolog-ledger/secret/v1", secret)`, so a device can tell whether it has the current one. The rules never see the secret.

**How a device gets it.** Chronolog's group of the account seals content to all devices of a person. The person's secrets are kept there, all of them in order, and with them the cards of the devices and the content of proposed changes. A device that is added is taken into that group and gets everything in it. Nobody else does, no helper and no administrator. *The ledger needs of Chronolog that this group follows the list in `people`: it takes in who is added and puts out who is removed.*

**When a device is removed** the change names a new secret in `secret`. The device that signs it makes the secret and seals it to those that stay. The removed one keeps the old secret. With it, it can test guesses about what was requested before, which it could do anyway, and about nothing after. Helpers who recover a person cannot make a secret for them, and leave `null`; the first new change device then sets one.

**Nothing is paid twice across a change of secret.** A device that repeats a request puts the id under the current secret into `commandId`, and the ids under the secrets before it into `earlierIds`. The rules refuse it if any of them stands in `requests`, and otherwise write all of them:

| What happens | Outcome |
|---|---|
| The phone paid under secret 1. The laptop repeats under secret 2, with the id under 1 as an earlier one | refused: `requests` has the id under 1 |
| The laptop pays under secret 2 with the earlier id. The phone, which has not heard of secret 2, repeats under 1 | refused: the laptop's payment wrote the id under 1 too |
| Both at the same time | whichever is ordered first stands, and the other is refused |

- Four earlier ids are enough for the four secrets before the current one. If there have been more since the request was first made, the device looks up the older ids in the settled state before it signs (`request` in `ledger/read/1`). A transaction signed with a secret so old has run out by then, because of the next point.
- A client therefore gives every transaction of a private ledger a `validUntilMs`, a day ahead at most.
- `requestKey` contains the signers. A request that is repeated names the same signers.
- **If all devices are lost, the secrets are lost with them.** Then a new device cannot tell by an id whether an old request was carried out. It shows the person what was paid, from their account's history, and asks before it repeats anything from before.

## 11. What replaces roles, offices and the rest

| Today | Where it is used | Afterwards |
|---|---|---|
| `roles` in the config, `ctxHasCap`, `tx.hasRole`, `caps` in the context | the contract `office`; tests | Gone. Nothing about the log's authority stands in the ledger |
| `office`: "three of the current treasurers", whoever they are | the page's worker, tests, Namlu's plans for issuing | A `treasury`. Its members are persons, with weights and a threshold. It changes its members itself and keeps its address |
| An issuer who is a role | minting by several | `issuer` is the treasury's account |
| `checkable.holders` | Spec 07: home judges who held a role away | Gone. The rules of the other ledger name no roles, so home needs none |
| `revokedPrincipals` | the log's administrator takes a key out of use | `people`: the person removes the device |
| `authorityCutMs` in intent, config and statements | ties a transaction to a state of the log's authority | `rules` in the body, for module and config. For devices the row at the transaction's place |
| Capability bounds by the cut | a permission that ends when the authority changes | Its other time bounds, its period, or revoking it |
| `sources` | whose word counts in imports | Stays, once, in the config |
| Contract `person` | a shared account with devices and helpers | `people` |

**What nobody can do any more, on purpose:** the owner of a log can no longer keep somebody from their money. Whoever wants to be able to stop payments in an asset has to say so in that asset's own rules, where every holder sees it. This page adds no such rule.

**What a treasury does differently from an office:** leaving a role no longer ends somebody's say by itself. The members of the treasury have to put them out. A client that shows roles and treasuries side by side points out who is in one and no longer in the other.

## 12. Each ability of what is deleted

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
| **Helpers approve from elsewhere** (`approve`, a statement that a transaction adds later) | **Gone.** They sign the body instead, each wherever they are, in any order, and a device gathers the signatures. The names of those who sign must be known when the body is made. If one drops out it is made anew. Reason: one way to agree, and no contract in the way of a recovery |
| **Several persons as "devices" of one account** (a couple's account) | **Gone from `people`**: all devices of a person are that person's. A shared account is a treasury with a threshold of 1 |
| Look up a person's devices and what waits (`readPerson`) | `ledger/read/1`: `person`, `device` |
| An account at an address of its own, apart from any key (`accountOf`) | The person's id, which is a key's hash. An address that nobody's key made is an object's account, as before |
| **`office`: members follow the log's role** | **Gone**, see §11. A treasury names its members |
| Nobody counts twice; a threshold from 1 to 16 | The same in a treasury |
| An office pays, mints, gives permissions, holds objects | The same in a treasury |
| **`tx.hasRole` in contracts of one's own** | **Gone.** The contract names persons or a treasury in its data |
| **Taking a key out of use in the whole ledger** | **Gone for others, on purpose.** For one's own device: `remove` |
| A transaction that is void after a change of authority | `intent:other_rules` after a change of module or config, `person:not_a_device` after a change of the device |
| Statement made under an authority from the future (`statement:future_authority`) | Gone. No statement names an authority |
| **A statement counts though its signer's key was put out later** | It counts by the devices at the place where it is **used**. A removed device's statements are void from then on, also the honest ones, and are signed again |
| Home judging roles of the other ledger | Not needed |
| Read a page's session: which key is it, and for whom | `ledger/rows/1` files `devices` under the label `person` and, as long as the card is at hand, `key` |
| One signature by two or more kinds of envelope | One signature by the payer. The others sign the body |

**What `ledger/read/1` gains:** `person` (the row, by id), `device` (the record, by number), `charge` (by entry), and in `limits` the price. **`ledger/rows/1` gains** the rows of `people`, filed under `owner` and under `helper` for each helper, so that somebody finds the people they help. `devices` rows have a number and the record.

## 13. Refusals

Free means: in `pay`. A form error is refused by `admit` before that.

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
| `fee:window` | with a price: no `validUntilMs`, or one too far ahead | pay |
| `fee:already_charged` | this entry was charged before | pay |
| `fee:too_high` | the fee is over `maxFee` | pay |
| `fee:not_paid` | the payer has too little | pay |
| `auth:invalid_signature` | the payer's: no valid entry. Another's: stage two | |

**Gone:** `auth:revoked`, `auth:unknown_principal`, `auth:authority_cut_mismatch`, `statement:future_authority`, `capability:stale_authority`, and the kit's 1321–1323 and 1331–1335.

## 14. Before it ships

**Attacks.** Each is a test through the whole ledger, and a vector for Rust and Lean where one transaction decides it.

1. **A stolen device that may only pay.** It pays up to its limit and no more: over midnight, with two assets, by refused transactions with a price, by renewing, with a permission the person holds, through an own object. It tries to add a device, give a permission, sign beside a contract, sign a statement. One change device removes it at once. With no change device left, the helpers do, and it cannot stop that.
2. **A stolen change device.** It proposes to remove the others; any one of them stops it. It adds pay-only devices beyond its limit: refused. Owner and helpers remove it at once. Without helpers both can stop each other, and the test says so.
3. **A stolen helper**, alone and up to the threshold. A device stops the proposal. One helper tries to count twice, by a second device or by a place among the signers of their own: refused by the form, or counted once.
4. **A removed device sends what it signed before**: a payment, a statement, a stop, a change, as the payer and as another signer. All refused. The same entry ordered before the removal stands.
5. **A replay**: on another ledger, in another domain, after a change of config, under another payer, with another device's number, for another person with the same key, and the same entry twice.
6. **The first key**: after its removal it pays, changes and opens; all refused, also after `adopt` and with a witness that hides the row, which is `missing`.
7. **A carrier spoils an entry**: changes evidence, an import, another's signature, the order. Each gives another `entry`, which the payer has not signed.
8. **A carrier takes a body others signed** and pays for it with a broken proof. The carrier is charged, and the plan and its `commandId` stay free.
9. **Somebody else's money**: a payer who did not sign, one whose signature stands only in the body, one whose place in `signatures` was swapped with another's.
10. **A flood**: random bytes, right form with a wrong signature, right signature by a key that is no device, a payer without money, many entries of a payer who can pay for one. How much work each costs a member is measured, and that none gets past a neighbour.
11. **Two secrets**: the three cases of §10, and five changes of secret between the two tries.

**Runs.**

- Two devices propose, stop and finish in every order; changes at once in between; the person who results is the same in every implementation.
- A random run against a simple model of §4, with this checked after every step: every row has a way to change, no number comes back, no row is lost, and no change device came or went without the wait or the helpers.
- The charge tables over many windows, with a changed `windowMs` and prices that come and go: nothing is charged twice, and old rows are gone.
- With a price, any transition cut into `pay` and the rest gives the same root as the whole. With `null`, a refusal leaves the root.
- The greatest row of each new table and one a byte larger; `C`; the largest act; the size of each step in §9.1. No row is read that was not counted.
- The vaults of Spec 07 against a ledger with a price: a charged refusal left out of a post, a `Refused` for one that should have been charged, a request that runs out too early.

**In Lean:**

1. A device without the right to change never shuts its owner out, and if it only has `pay` it costs at most its limits a day until it is removed (`person_acts` and `person_stays` of today, carried over and added to).
2. A change device comes or goes only by the wait or by the helpers.
3. Once there is a row there always is one, and the first key does nothing beyond its card.
4. Money leaves an account only by a device of its owner, a permission, a contract that owns it, or a fee its owner signed. Conservation holds with fees.
5. An entry is charged at most once, only its payer pays, and at most `maxFee`.
6. A refusal in stage two leaves exactly what `pay` left; with a price of 0, the state as it was.
7. No request happens twice under any of its ids.

## 15. What has to change in the other pages

**Spec 03**
- §1: owners, holders, grantors and issuers are persons. The capability's bounds by the cut go. The use of a permission counts toward the device's limit.
- §2.1: `IntentBody`, `StatementCore`, `TransitionIntent` as in §6 here. The keys beside the intent go.
- §2.2: `pay` before the six stages; stage 2 of the kernel reads devices instead of keys; prices of §9.2; the codes of §13. The sentence that a refusal leaves the state as it was holds only without a price.
- T1 and the theorems on authorization: with fees, and with devices.

**Spec 04:** `ctxHasCap`, `ctxAuthorityCutMs` and their fields in the context go.

**Spec 05**
- §1: sixteen tables. `devices` is a list, and "a table is a map" holds for the others. The rows of §2 here in both lists. `requests` can have several rows for one transaction.
- §2: `C` is 2,647.
- §3: how a list lies in nodes, and how a table is emptied. Both exist in the tree's crate or have to be added there.
- §5: `price` in the config; the payload of §6.3; the new questions and labels of §12. "An intent names the hash of module and config" gets the formula.

**Spec 07**
- §3: `Refused` means "`pay` refuses it"; `Carried` tells `untilMs`. The rule for requests in §5 gets the time limit of §8.6.
- §3.1 and §4: `holders`, `cut` and `revoked` go from the rules. The row "Roles" goes, and "Fact id, author, command id" becomes: the entry's id and `requestKey`, both bound by the signatures.
- "A step is an accepted transaction" becomes: a transaction that was accepted or charged.
- §7.2: the kinds of rows and numbers of §9.1. A row in a list counts 1,413 in all. Attacks 2 and 22 fall away with the roles.

**Spec 09 and 10:** the entry without a carrier; what can be demanded (§8.4); turns go by `by`.

**Spec 11**
- §2: the message `admit`; `fact.author` only where there is a carrier; the interface `ledger/admit/1`.
- §4: a table can be emptied in one write.
- §5: "An open ledger needs a price" points here.

**Spec 12**
- §5: sixteen tables instead of twelve. `people`, `devices` and the length of its list belong to what must never be lost.
- §6: `rules` as named here. `earlierIds`.
- §4: the sentence on a device that may only pay is §4.2 here.

**NATIVE.md:** rows 7 and 8 point here.

**Code that goes:** `kit/src/person.ts`, `kit/src/office.ts` and their tests, `Person.lean`, `PersonProofs.lean`, `Office.lean`, `OfficeProofs.lean`, `Vault.lean`'s `hasRole`, the wallet's option `accounts`. Namlu's money commands take a `commandId` made as in §10 on private ledgers.

## 16. Decided here

1. **A payer who is not a required signer.** The notes say "one of the signers". If they had to be, a shop that pays a fee would count as a yes in every contract that asks for it. Anybody may pay, and only signers sign.
2. **A device without the right to change cannot stop its own removal.** Two decisions contradict each other without this (§4.4).
3. **The device's card outside the state.** The notes want 64 bytes with person, rights, daily key and limit. The daily key alone takes 32, since a FORS root needs its 16 bytes `p`, and the person 32 more. So the record has the card's hash, and the card comes with the signature. A payment then needs a small list path instead of a person's row.
4. **At most two limits, each below 2^96.** That is what the record has room for: the asset people pay with, and the one fees are paid in.
5. **The waiting change is a digest.** Kept in full it would be up to 6 KB, and every step that reads the person would have to count it.
6. **An act stands alone in its transaction.** No question of what comes first, and no payment hidden behind a change.
7. **A device with a limit may not `grant`, and adds only devices that spend nothing.** Otherwise it could get round its limit.
8. **`act` wherever a contract runs.** The rules cannot know what a contract makes of a signature.
9. **Two tables for charges that empty themselves,** so four rows with a price instead of two. Two rows would do only if charges stayed for ever.
10. **`earlierIds` instead of looking up first.** A look can miss what another device is sending at that moment. The rules cannot.
11. **The entry holds the evidence's hash,** so the payer signs the evidence and a step still commits to `transaction` alone.
12. **Only the payer's signature makes an entry valid.** The others are checked at the payer's cost.
13. **Daily key numbers may arrive out of order by 16.** Spec 09 speaks of 64. The rest of the record is needed for limits, and a device seldom has 16 payments under way.
14. **A day in UTC**, and helpers no longer approve by statements (§12).

## 17. Open

- `maxFee` protects nothing that `rules` does not: the price is in the config, and the body names the config's hash. It is written here as decided. It could go.
- Emptying a table in one write is easy for a tree, but the tree's crate has to offer it, for private states too, and the stores have to let go of the old rows.
- Whether Chronolog's account group can follow the list in `people` (§10) has to be settled with whoever builds it.
- Without helpers, two change devices that disagree stop each other for good. No rule can tell the owner from the thief.
